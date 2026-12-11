#!/usr/bin/env python3
"""Run a local model (through the Pi harness) on every problem, one at a time, and grade with Lean.

    python3 harness/run.py                      # all 100 problems, settings from config.json
    python3 harness/run.py --tier simple        # only one tier
    python3 harness/run.py --only 001,002       # only these problem numbers (or ids)
    python3 harness/run.py --run my-run-name    # override config run_name

Re-running with the same run name resumes: finished problems are skipped. The dashboard is served on
http://localhost:<dashboard_port>/ while the runner is running (or use harness/serve.py on its own).

For every attempt:
  * a fresh copy of the problem folder is made (no memory of earlier attempts), plus ./check and ./lean;
  * pi runs non-interactively in that folder (--mode json), and its event stream is logged;
  * the attempt stops when ./check reports ACCEPTED, when pi stops on its own, when the output-token budget
    is spent, or at the wall-clock limit;
  * the runner then grades Solution.lean itself with harness/check.py (that verdict is the one that counts).
"""
import argparse, json, os, queue, re, shutil, signal, stat, subprocess, sys, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import check as checker  # noqa: E402


PROCS = set()               # running pi processes, killed if the runner is interrupted
PROCS_LOCK = threading.Lock()
ABORT = threading.Event()   # set on Ctrl-C / SIGTERM / repeated infrastructure errors


def now():
    return time.strftime("%Y-%m-%dT%H:%M:%S")


class State:
    """Everything the dashboard shows; written atomically to runs/<run>/state.json."""

    def __init__(self, path, run_name, config, problems):
        self.path, self.lock, self.last_write = path, threading.RLock(), 0
        if os.path.exists(path):
            self.d = json.load(open(path, encoding="utf-8"))
            for p in self.d["problems"]:
                if p["status"] == "running":
                    p["status"] = "pending"
                p["attempts"] = [a for a in p["attempts"] if a.get("status") != "running"]
        else:
            self.d = dict(run=run_name, created=now(), problems=[
                dict(num=p["num"], id=p["id"], tier=p["tier"], title=p["title"], source=p["source"],
                     folder=p["folder"], status="pending", attempts=[]) for p in problems])
        self.d.pop("current", None)
        self.d.update(config=config, running={}, runner="running", updated=now())
        self.save(force=True)

    def problem(self, pid):
        return next(p for p in self.d["problems"] if p["id"] == pid)

    def save(self, force=False):
        with self.lock:
            if not force and time.time() - self.last_write < 1.0:
                return
            self.d["updated"] = now()
            text = json.dumps(self.d, ensure_ascii=False, indent=1)
            tmp = self.path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                f.write(text)
            os.replace(tmp, self.path)
            self.last_write = time.time()


def load_env_file():
    """KEY=VALUE lines from <project>/.env (API keys), passed to pi; never written into run records."""
    env, path = {}, os.path.join(ROOT, ".env")
    if os.path.exists(path):
        for line in open(path, encoding="utf-8"):
            line = line.strip()
            if line and not line.startswith("#") and "=" in line:
                k, v = line.split("=", 1)
                env[k.strip()] = v.strip().strip('"').strip("'")
    return env


ENV_FILE = load_env_file()


def make_exec(path, text):
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def prepare_workdir(prob, work, cfg):
    shutil.copytree(os.path.join(ROOT, "problems", prob["tier"], prob["folder"]), work)
    os.remove(os.path.join(work, "problem.json"))
    make_exec(os.path.join(work, "check"), f"""#!/bin/bash
# Official grader for Solution.lean in this folder.
cd "$(dirname "$0")"
MATH_LOCAL_CHECK_TIMEOUT={cfg['check_timeout_seconds']} python3 "{HERE}/check.py" --problem '{prob['id']}' --file Solution.lean --out .last_verdict.json
rc=$?
echo "{{\\"time\\": $(date +%s), \\"rc\\": $rc}}" >> .checks.jsonl
exit $rc
""")
    make_exec(os.path.join(work, "lean"), f"""#!/bin/bash
# Compile a scratch Lean file in the project environment: ./lean scratch.lean
MATH_LOCAL_LEAN_TIMEOUT={cfg['scratch_lean_timeout_seconds']} exec python3 "{HERE}/lean_scratch.py" "$@"
""")


def read_checks(work):
    try:
        return [json.loads(l) for l in open(os.path.join(work, ".checks.jsonl")) if l.strip()]
    except (OSError, ValueError):
        return []


def kill_tree(proc):
    if proc.poll() is not None:
        return
    try:
        os.killpg(proc.pid, signal.SIGTERM)
    except ProcessLookupError:
        return
    for _ in range(50):
        if proc.poll() is not None:
            return
        time.sleep(0.1)
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def run_attempt(prob, k, cfg, state, run_dir, prompt):
    adir = os.path.join(run_dir, "attempts", f"{prob['num']:03d}-{prob['tier']}", f"attempt-{k}")
    shutil.rmtree(adir, ignore_errors=True)
    os.makedirs(adir)
    work = os.path.join(adir, "work")
    prepare_workdir(prob, work, cfg)
    pic = cfg["pi"]
    cmd = [pic.get("command") or "pi", "-p", "--mode", "json", "--session-dir", os.path.join(adir, "session")]
    if pic.get("provider"):
        cmd += ["--provider", pic["provider"]]
    if pic.get("model"):
        cmd += ["--model", pic["model"]]
    if pic.get("thinking"):
        cmd += ["--thinking", pic["thinking"]]
    cmd += list(pic.get("extra_args") or []) + ["--", prompt]
    json.dump(dict(cmd=cmd, started=now(), config=cfg), open(os.path.join(adir, "attempt.json"), "w"), indent=1)

    budget_out = cfg["max_output_tokens_per_attempt"]
    budget_tot = cfg.get("max_total_tokens_per_attempt")
    timeout = cfg["attempt_timeout_minutes"] * 60
    rec = dict(n=k, status="running", started=now(), out_tokens=0, in_tokens=0, total_tokens=0, context_tokens=0,
               turns=0, tool_calls=0, checks=0, seconds=0, dir=os.path.relpath(adir, ROOT))
    sp = state.problem(prob["id"])
    cur = dict(id=prob["id"], num=prob["num"], tier=prob["tier"], title=prob["title"], attempt=k,
               max_attempts=cfg["max_attempts_per_problem"], budget=budget_out, timeout_seconds=timeout,
               last_check=None)
    with state.lock:
        sp["attempts"].append(rec)
        sp["status"] = "running"
        state.d["running"][prob["id"]] = cur
    state.save(force=True)
    tmpdir = os.path.join(adir, "tmp")  # private TMPDIR: parallel attempts must not share scratch files
    os.makedirs(tmpdir)

    t0 = time.time()
    acc = dict(done_out=0, done_in=0, done_tot=0, cur_rep=0, cur_est=0.0, turns=0, tools=0, last_text="")
    events = open(os.path.join(adir, "events.jsonl"), "w", encoding="utf-8")
    errf = open(os.path.join(adir, "pi.stderr"), "w", encoding="utf-8")
    proc = subprocess.Popen(cmd, cwd=work, stdout=subprocess.PIPE, stderr=errf, stdin=subprocess.DEVNULL,
                            text=True, bufsize=1, start_new_session=True,
                            env=dict(os.environ, **ENV_FILE, PI_OFFLINE="1", TMPDIR=tmpdir + "/"))
    with PROCS_LOCK:
        PROCS.add(proc)

    def reader():
        for line in proc.stdout:
            events.write(line)
            try:
                ev = json.loads(line)
            except ValueError:
                continue
            t = ev.get("type")
            if t == "message_update":
                u = ev.get("usage") or {}
                acc["cur_rep"] = max(acc["cur_rep"], u.get("output") or 0)
                ae = ev.get("assistantMessageEvent") or {}
                if isinstance(ae.get("delta"), str):
                    acc["cur_est"] += len(ae["delta"]) / 4.0  # fallback when usage arrives only at the end
            elif t == "message_end":
                m = ev.get("message") or {}
                if m.get("role") == "assistant":
                    u = m.get("usage") or {}
                    out = u.get("output") or 0
                    acc["done_out"] += out if out else int(max(acc["cur_rep"], acc["cur_est"]))
                    acc["done_in"] += u.get("input") or 0
                    acc["done_tot"] += u.get("totalTokens") or 0
                    acc["context"] = (u.get("input") or 0) + (u.get("cacheRead") or 0) + out
                    acc["turns"] += 1
                    for c in m.get("content") or []:
                        if c.get("type") == "text" and c.get("text"):
                            acc["last_text"] = c["text"][-500:]
                    if m.get("stopReason") == "error" or m.get("errorMessage"):
                        acc["error"] = m.get("errorMessage") or "provider error"
                acc["cur_rep"], acc["cur_est"] = 0, 0.0
            elif t == "tool_execution_start":
                acc["tools"] += 1
        events.flush()

    th = threading.Thread(target=reader, daemon=True)
    th.start()
    stop = None
    while True:
        time.sleep(0.5)
        used_out = acc["done_out"] + int(max(acc["cur_rep"], acc["cur_est"]))
        checks = read_checks(work)
        with state.lock:
            rec.update(out_tokens=used_out, in_tokens=acc["done_in"], total_tokens=acc["done_tot"],
                       context_tokens=acc.get("context", 0), turns=acc["turns"], tool_calls=acc["tools"],
                       checks=len(checks), seconds=round(time.time() - t0))
        if checks:
            try:
                lv = json.load(open(os.path.join(work, ".last_verdict.json"), encoding="utf-8"))
                with state.lock:
                    cur["last_check"] = dict(verdict=lv.get("verdict"), reason=lv.get("reason", "")[:300])
            except (OSError, ValueError):
                pass
        state.save()
        if ABORT.is_set():
            stop = "interrupted"
            break
        if proc.poll() is not None:
            stop = "model_stopped"
            break
        if any(c.get("rc") == 0 for c in checks):
            stop = "check_accepted"
            break
        if used_out >= budget_out:
            stop = "token_budget"
            break
        if budget_tot and acc["done_tot"] >= budget_tot:
            stop = "token_budget"
            break
        if time.time() - t0 >= timeout:
            stop = "timeout"
            break
    kill_tree(proc)
    with PROCS_LOCK:
        PROCS.discard(proc)
    th.join(timeout=10)
    events.close()
    errf.close()
    rc = proc.returncode
    if stop == "interrupted":  # runner stopped: this attempt is discarded and redone on resume
        with state.lock:
            sp["attempts"].remove(rec)
            sp["status"] = "pending"
            state.d["running"].pop(prob["id"], None)
        state.save(force=True)
        return None

    # The runner's own verdict is the one that counts (the model could have written any file).
    v = checker.run_check(prob["id"], os.path.join(work, "Solution.lean"), cfg["check_timeout_seconds"])
    json.dump(v, open(os.path.join(adir, "final_verdict.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    shutil.copy(os.path.join(work, "Solution.lean"), os.path.join(adir, "Solution.final.lean"))
    if v["verdict"] == "accepted":
        status = "solved"
    elif stop in ("token_budget", "timeout"):
        status = stop
    elif acc.get("error") or (rc not in (0, None) and acc["turns"] == 0) or (acc["turns"] == 0 and used_out == 0):
        status = "infra_error"
    else:
        status = "gave_up"  # the model stopped without an accepted proof
    with state.lock:
        rec.update(status=status, stop=stop, pi_exit=rc, ended=now(), seconds=round(time.time() - t0),
                   verdict=v["verdict"], reason=v["reason"][:300], polarity=v.get("polarity"),
                   error=acc.get("error"), last_text=acc["last_text"])
        state.d["running"].pop(prob["id"], None)
    state.save(force=True)
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--config", default=os.path.join(ROOT, "config.json"))
    ap.add_argument("--run")
    ap.add_argument("--tier", choices=["simple", "medium", "hard"])
    ap.add_argument("--only", help="comma-separated problem numbers or ids")
    ap.add_argument("--no-dashboard", action="store_true")
    a = ap.parse_args()
    cfg = json.load(open(a.config, encoding="utf-8"))
    if not shutil.which(cfg["pi"].get("command") or "pi"):
        sys.exit(f"pi command not found: {cfg['pi'].get('command') or 'pi'} (set pi.command in config.json)")
    run_name = re.sub(r"[^A-Za-z0-9._-]", "_", a.run or cfg["run_name"])
    run_dir = os.path.join(ROOT, "runs", run_name)
    os.makedirs(run_dir, exist_ok=True)
    prompt = open(os.path.join(HERE, "prompt.md"), encoding="utf-8").read().strip()
    open(os.path.join(run_dir, "prompt.md"), "w", encoding="utf-8").write(prompt + "\n")

    import make_problems
    problems = json.load(open(os.path.join(ROOT, "data", "problems.json"), encoding="utf-8"))["problems"]
    for p in problems:
        p["folder"] = make_problems.folder_name(p)
    state = State(os.path.join(run_dir, "state.json"), run_name, cfg, problems)

    order = {t: i for i, t in enumerate(cfg.get("order") or ["simple", "medium", "hard"])}
    todo = sorted(problems, key=lambda p: (order.get(p["tier"], 9), p["num"]))
    if a.tier:
        todo = [p for p in todo if p["tier"] == a.tier]
    if a.only:
        want = {x.strip() for x in a.only.split(",")}
        todo = [p for p in todo if p["id"] in want or f"{p['num']:03d}" in want or str(p["num"]) in want]

    if not a.no_dashboard:
        import serve
        port = cfg.get("dashboard_port", 8765)
        serve.start_background(run_dir, port)
        print(f"dashboard: http://localhost:{port}/")

    max_att = cfg["max_attempts_per_problem"]
    workers = max(1, int(cfg.get("concurrency", 1)))
    jobs = queue.Queue()
    for prob in todo:
        if state.problem(prob["id"])["status"] not in ("solved", "failed"):
            jobs.put(prob)

    def solve(prob):
        sp = state.problem(prob["id"])
        tag = f"#{prob['num']:03d} {prob['tier']:6s} {prob['id']}"
        infra_fails = 0
        while not ABORT.is_set():
            real = [x for x in sp["attempts"] if x["status"] != "infra_error"]
            if len(real) >= max_att:
                with state.lock:
                    sp["status"] = "failed"
                break
            k = len(sp["attempts"]) + 1
            print(f"[{now()}] {tag}  attempt {len(real) + 1}/{max_att} started", flush=True)
            r = run_attempt(prob, k, cfg, state, run_dir, prompt)
            if r is None:
                return
            print(f"[{now()}] {tag}  attempt {len(real) + 1}/{max_att} -> {r['status']}  out_tokens={r['out_tokens']}  "
                  f"checks={r['checks']}  {r['seconds']}s  {r['reason'][:90]}", flush=True)
            if r["status"] == "solved":
                with state.lock:
                    sp["status"] = "solved"
                break
            if r["status"] == "infra_error":
                infra_fails += 1
                if infra_fails > cfg.get("infra_error_retries", 5):
                    with state.lock:
                        sp["status"] = "pending"
                        state.d["runner"] = "aborted: model/harness keeps failing (see pi.stderr in " + r["dir"] + ")"
                    print(f"aborting: repeated infrastructure errors; see {r['dir']}/pi.stderr", flush=True)
                    ABORT.set()
                    return
                print(f"    {tag}: infrastructure error ({r.get('error') or 'pi exited without output'}); "
                      f"not counted, retrying in {cfg.get('infra_error_wait_seconds', 30)}s", flush=True)
                ABORT.wait(cfg.get("infra_error_wait_seconds", 30))
        state.save(force=True)

    def worker():
        while not ABORT.is_set():
            try:
                prob = jobs.get_nowait()
            except queue.Empty:
                return
            try:
                solve(prob)
            except Exception as e:  # keep the other workers going
                print(f"worker error on {prob['id']}: {e!r}", flush=True)

    def on_sigterm(*_):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, on_sigterm)
    signal.signal(signal.SIGHUP, on_sigterm)  # closing the terminal: stop cleanly, kill pi children
    print(f"{jobs.qsize()} problems to run, {workers} at a time", flush=True)
    threads = [threading.Thread(target=worker, daemon=True) for _ in range(workers)]
    for i, t in enumerate(threads):
        t.start()
        if i < len(threads) - 1:
            time.sleep(2)  # stagger start-up a little
    try:
        while any(t.is_alive() for t in threads):
            time.sleep(0.5)
        if not state.d["runner"].startswith("aborted"):
            state.d["runner"] = "finished"
    except KeyboardInterrupt:
        print("stopping: killing running attempts (they will be redone on resume)...", flush=True)
        ABORT.set()
        with PROCS_LOCK:
            procs = list(PROCS)
        for pr in procs:
            kill_tree(pr)
        for t in threads:
            t.join(timeout=15)
        state.d["runner"] = "stopped"
        print("stopped; re-run the same command to resume")
    finally:
        with state.lock:
            state.d["running"] = {}
            for p in state.d["problems"]:
                if p["status"] == "running":
                    p["status"] = "pending"
                p["attempts"] = [x for x in p["attempts"] if x.get("status") != "running"]
        state.save(force=True)
    ps = state.d["problems"]
    print(f"solved {sum(p['status'] == 'solved' for p in ps)} / attempted "
          f"{sum(p['status'] in ('solved', 'failed') for p in ps)} / total {len(ps)}")


if __name__ == "__main__":
    main()
