#!/usr/bin/env python3
"""Strict Lean checker for one candidate proof.

Mirrors the rules lefttosolve.com applies (tools/check.sh + tools/lint.py in lefttosolve2/open-math-agents):
  * the file starts with `import <problem module>` (further imports: Mathlib only)
  * it declares exactly one `theorem OMA.solution : type_of% @DECL` (proof)
    or `theorem OMA.disproof : ¬ (type_of% @DECL)` (refutation)
  * no sorry / admit / axiom / native_decide / metaprogramming / string literals / #commands
  * it compiles with `lake env lean` inside the pinned formal-conjectures checkout
  * a guard re-states the target from the root namespace, so the proof must be of exactly that statement
  * `#print axioms` (behind a random nonce) shows nothing beyond propext, Classical.choice, Quot.sound

Usage: check.py --problem <id> --file Solution.lean [--out verdict.json] [--timeout 600]
Exit code 0 = accepted, 1 = rejected, 2 = fault (checker could not run).
"""
import argparse, json, os, re, secrets, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FC = os.environ.get("MATH_LOCAL_FC", os.path.join(ROOT, "lean", "formal-conjectures"))
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BANNED = [
    r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\baxioms\b", r"\bnative_decide\b", r"\bunsafe\b", r"\bpartial\b",
    r"\bopaque\b", r"\bimplemented_by\b", r"\bextern\b", r"\bmacro\w*", r"\bsyntax\w*", r"\belab\w*", r"\bnotation\w*",
    r"\binfix[lr]?\b", r"\bprefix\b", r"\bpostfix\b", r"\binitialize\b", r"\bbuiltin_initialize\b", r"\brun_cmd\b",
    r"\brun_tac\b", r"\brun_elab\b", r"\bby_elab\b", r"\battribute\b", r"\bdeclare_\w+", r"\bmeta\b", r"\bIO\b",
    r"\bLean\.(Elab|Meta|Compiler|Environment|IR|ofReduceBool|trustCompiler)", r"\bdecide\s*:=\s*true",
    r"\bimport\s+Lean\b", r"#\w+",
]


def load_problem(pid):
    data = json.load(open(os.path.join(ROOT, "data", "problems.json"), encoding="utf-8"))
    for p in data["problems"]:
        if p["id"] == pid:
            return p
    raise SystemExit(f"unknown problem id {pid}")


def strip_comments(s, errors):
    """Remove comments, keeping «identifiers» and "strings" verbatim (Lean reads those before comment markers)."""
    res, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s[i] == "«":
            j = s.find("»", i + 1)
            if j < 0:
                errors.append("unterminated «...» identifier"); break
            res.append(s[i:j + 1]); i = j + 1; continue
        if depth == 0 and s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            if j >= n:
                errors.append("unterminated string literal"); break
            res.append(s[i:j + 1]); i = j + 1; continue
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i); i = n if j < 0 else j; continue
        if s.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and s.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth == 0:
            res.append(s[i])
        i += 1
    if depth:
        errors.append("unterminated block comment")
    return "".join(res)


def lint(src, prob):
    errors = []
    code = strip_comments(src, errors)
    decl, module = prob["decl"], prob["module"]
    if '"' in code:
        errors.append("no double-quote characters (string literals) allowed")
    for pat in BANNED:
        m = re.search(pat, code)
        if m:
            errors.append(f"forbidden: {m.group(0)!r}")
    for m in re.finditer(r"@\[([^\]]*)\]", code):
        if m.group(1).strip() not in ("simp", "local simp"):
            errors.append(f"attribute @[{m.group(1)}] not allowed (only @[simp], @[local simp])")
    for m in re.finditer(r"\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?", code):
        name, val, has_in = m.groups()
        if name not in ("maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize") \
                or not val.isdigit() or not has_in:
            errors.append(f"set_option {name} {val} not allowed (only numeric maxHeartbeats/maxRecDepth/"
                          f"synthInstance.* followed by `in`)")
    lines = [l for l in code.splitlines() if l.strip()]
    imports = [l.strip() for l in lines if re.match(r"\s*import\b", l)]
    if not imports or imports[0] != f"import {module}":
        errors.append(f"first line must be: import {module}")
    for l in imports[1:]:
        if not re.fullmatch(r"import Mathlib(\.[A-Za-z0-9_]+)*", l):
            errors.append(f"only Mathlib imports may follow the first import: {l!r}")
    started = False
    for l in lines:
        if re.match(r"\s*import\b", l):
            if started:
                errors.append("imports must come first"); break
        else:
            started = True
    d = re.escape(decl)
    if re.search(r"(?<![\w.])" + d + r"(?![\w.])", re.sub(r"type_of%\s*@" + d, "", code)):
        errors.append(f"the file must not use the upstream declaration {decl} itself (only via type_of% @{decl})")
    sol = re.findall(r"\btheorem\s+OMA\.solution\s*:\s*type_of%\s*@" + d + r"(?![\w.])", code)
    dis = re.findall(r"\btheorem\s+OMA\.disproof\s*:\s*¬\s*\(\s*type_of%\s*@" + d + r"\s*\)", code)
    any_sol = len(re.findall(r"\bOMA\.solution\b", code)) + len(re.findall(r"\bOMA\.disproof\b", code))
    if len(sol) + len(dis) != 1 or any_sol != 1:
        errors.append(f"must contain exactly one `theorem OMA.solution : type_of% @{decl} := ...` "
                      f"or exactly one `theorem OMA.disproof : ¬ (type_of% @{decl}) := ...`")
    thm = "OMA.solution" if sol else "OMA.disproof"
    return errors, thm


def run_check(pid, path, timeout=600):
    prob = load_problem(pid)
    t0 = time.time()
    v = dict(problem=pid, file=os.path.abspath(path), checked_at=time.strftime("%Y-%m-%dT%H:%M:%S"))
    try:
        src = open(path, encoding="utf-8").read()
    except FileNotFoundError:
        return dict(v, verdict="rejected", reason="file not found", log="")
    except UnicodeDecodeError:
        return dict(v, verdict="rejected", reason="file is not UTF-8", log="")
    if len(src.encode()) > 1024 * 1024:
        return dict(v, verdict="rejected", reason="file larger than 1 MiB", log="")
    errors, thm = lint(src, prob)
    v["theorem"] = thm
    v["polarity"] = "disproof" if thm == "OMA.disproof" else "proof"
    if errors:
        return dict(v, verdict="rejected", reason="lint: " + "; ".join(errors), log="")
    root = f"type_of% @_root_.{prob['decl']}"
    guard = (f"example : ¬ ({root}) := _root_.{thm}" if thm == "OMA.disproof"
             else f"example : {root} := _root_.{thm}")
    nonce = "AUDIT_" + secrets.token_hex(12)
    sub_path = os.path.join(os.path.dirname(os.path.abspath(path)), f".check_{os.getpid()}_{nonce[-6:]}.lean")
    with open(sub_path, "w", encoding="utf-8") as f:
        f.write(src + f"\n\n{guard}\n#print \"{nonce}\"\n#print axioms {thm}\n")
    try:
        p = subprocess.run(["lake", "env", "lean", sub_path], cwd=FC, capture_output=True, text=True,
                           timeout=timeout)
        log, rc = (p.stdout or "") + (p.stderr or ""), p.returncode
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        return dict(v, verdict="rejected", reason=f"timeout: compilation took over {timeout}s",
                    log=out[-6000:], seconds=round(time.time() - t0, 1))
    except FileNotFoundError:
        return dict(v, verdict="fault", reason="lake not found on PATH", log="")
    finally:
        try:
            os.remove(sub_path)
        except OSError:
            pass
    v["seconds"] = round(time.time() - t0, 1)
    shown = log.replace(sub_path, os.path.basename(path))
    if rc != 0 or re.search(r"(^|:)\d+:\d+: error", log, re.M):
        return dict(v, verdict="rejected", reason="does not compile", log=shown[-6000:])
    cut = log.rfind(nonce)
    tail = log[cut + len(nonce):] if cut >= 0 else ""
    qt = re.escape(f"'{thm}'")
    if re.search(qt + r" does not depend on any axioms", tail):
        bad = set()
    else:
        m = re.search(qt + r" depends on axioms: \[(.*?)\]", tail, re.S)
        if cut < 0 or not m:
            return dict(v, verdict="rejected", reason=f"no axiom report for {thm}", log=shown[-6000:])
        bad = {a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip()} - ALLOWED_AXIOMS
    if bad:
        return dict(v, verdict="rejected", reason="uses forbidden axioms: " + ", ".join(sorted(bad)),
                    log=shown[-6000:])
    return dict(v, verdict="accepted", reason="kernel accepted; axioms within propext, Classical.choice, Quot.sound",
                log=shown[-2000:])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--problem", required=True)
    ap.add_argument("--file", required=True)
    ap.add_argument("--out")
    ap.add_argument("--timeout", type=int, default=int(os.environ.get("MATH_LOCAL_CHECK_TIMEOUT", "600")))
    ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args()
    v = run_check(a.problem, a.file, a.timeout)
    if a.out:
        with open(a.out, "w", encoding="utf-8") as f:
            json.dump(v, f, ensure_ascii=False, indent=1)
    if not a.quiet:
        print(f"{v['verdict'].upper()}: {v['reason']}")
        if v["verdict"] != "accepted" and v.get("log"):
            print("---- Lean output (tail) ----")
            print(v["log"][-4000:])
    sys.exit({"accepted": 0, "rejected": 1}.get(v["verdict"], 2))


if __name__ == "__main__":
    main()
