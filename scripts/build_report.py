#!/usr/bin/env python3
"""Build the results of this report from the raw run directories.

    python3 scripts/build_report.py --src /path/to/working/project --run-simple-medium NAME --run-hard NAME

<src> is the working project the runs were made in (harness/, data/, problems/, runs/). Each tier was evaluated with
its own configuration (see runs/*/config.json): simple and medium with 200k output tokens / 60 min per attempt,
hard with 500k output tokens / 150 min per attempt.

Reported problems: reference proof of at least MIN_REF_LINES lines, and evaluation completed (solved, or 3 counted
attempts without a solve).
The script writes, inside this publication folder:

  data/problems.json            the evaluated problems (metadata from lefttosolve.com)
  problems/<tier>/<folder>/     exactly what the model saw for each evaluated problem
  results/attempts.csv          one row per attempt
  results/problems.csv          one row per problem: outcome and summed stats
  results/summary.json          totals per tier
  results/solved_by_tier.svg    the bar chart in README.md
  solutions/<tier>/<folder>/    README.md (statement, outcome, stats, proof) + Solution.lean + verdict.json

Agent transcripts (events.jsonl, sessions) are deliberately not copied. Absolute paths are stripped.
"""
import argparse, csv, json, os, re, shutil, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "harness"))
from check import strip_comments  # noqa: E402


def proof_lines(text):
    """Non-blank, non-comment lines: the same measure as the reference-proof length."""
    return sum(1 for l in strip_comments(text, []).splitlines() if l.strip())

PUB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TIERS = ["simple", "medium", "hard"]
MIN_REF_LINES = 6  # problems whose reference proof on the site is 5 lines or shorter are excluded
MODEL = "Qwen3.8-Flash-Next"


def fmt_int(n):
    return f"{n:,}"


def folder_name(p):
    return f"{p['num']:03d}-{re.sub(r'[^A-Za-z0-9._-]', '_', p['id'])}"


def sums(attempts):
    return dict(
        attempts=sum(a["status"] != "infra_error" for a in attempts),
        infra_errors=sum(a["status"] == "infra_error" for a in attempts),
        out_tokens=sum(a.get("out_tokens") or 0 for a in attempts),
        in_tokens=sum(a.get("in_tokens") or 0 for a in attempts),
        total_tokens=sum(a.get("total_tokens") or 0 for a in attempts),
        turns=sum(a.get("turns") or 0 for a in attempts),
        tool_calls=sum(a.get("tool_calls") or 0 for a in attempts),
        checks=sum(a.get("checks") or 0 for a in attempts),
    )


def public_config(cfg, run_name=None):
    """The run's settings, with the model endpoint set to the local server entry (see README)."""
    c = json.loads(json.dumps(cfg))
    c["pi"].update(provider="local", model=MODEL)
    if run_name:
        c["run_name"] = run_name
    return c


def svg_chart(counts, path):
    """Horizontal stacked bars per tier: solved / not solved."""
    W, left, right, top, bar_h, gap = 720, 92, 64, 76, 34, 18
    H = top + len(TIERS) * (bar_h + gap) + 58
    plot_w = W - left - right
    tot = counts["all"]
    segs = [("solved", "Solved (kernel-checked proof)", "s1"), ("not_solved", "Not solved in 3 attempts", "s3")]
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
         f'font-family="-apple-system,BlinkMacSystemFont,Segoe UI,Helvetica,Arial,sans-serif" role="img" '
         f'aria-label="Problems solved by {MODEL}, per difficulty tier">',
         "<style>",
         ".t1{fill:#191919}.t2{fill:#666666}.s1{fill:#257de0}.s3{fill:#d9d9d9}.bg{fill:#ffffff}.lab-in{fill:#ffffff}",
         "@media (prefers-color-scheme: dark){.t1{fill:#efefef}.t2{fill:#9c9c9c}.s1{fill:#338ced}.s3{fill:#3a3a3a}"
         ".bg{fill:#191919}}",
         "</style>",
         f'<rect x="0" y="0" width="{W}" height="{H}" rx="8" class="bg"/>',
         f'<text x="20" y="30" class="t1" font-size="17" font-weight="600">Open problems solved by {MODEL}: '
         f'{tot["solved"]} of {tot["total"]}</text>',
         f'<text x="20" y="52" class="t2" font-size="12.5">Kernel-checked Lean 4 proofs, up to 3 independent '
         f'attempts per problem, by difficulty tier.</text>']
    lx, ly = 20, H - 24
    for _, name, cls in segs:
        o.append(f'<rect x="{lx}" y="{ly - 10}" width="12" height="12" rx="3" class="{cls}"/>')
        o.append(f'<text x="{lx + 18}" y="{ly}" class="t2" font-size="12">{name}</text>')
        lx += 34 + len(name) * 5.9
    scale = (plot_w - 50) / max(counts[t]["total"] for t in TIERS)  # one shared scale for every bar
    for i, tier in enumerate(TIERS):
        c = counts[tier]
        y = top + i * (bar_h + gap)
        label = tier.capitalize()
        o.append(f'<text x="{left - 12}" y="{y + bar_h / 2 + 5}" class="t1" font-size="14" text-anchor="end">'
                 f'{label}</text>')
        x = left
        for key, name, cls in segs:
            v = c[key]
            if v == 0:
                continue
            w = v * scale
            o.append(f'<rect x="{x:.1f}" y="{y}" width="{max(w - 2, 1):.1f}" height="{bar_h}" rx="4" class="{cls}">'
                     f'<title>{label}: {v} {name.lower()}</title></rect>')
            if w >= 26:
                tc = "lab-in" if key == "solved" else "t1"
                o.append(f'<text x="{x + w / 2 - 1:.1f}" y="{y + bar_h / 2 + 5}" class="{tc}" font-size="13" '
                         f'font-weight="600" text-anchor="middle">{v}</text>')
            x += w
        o.append(f'<text x="{x + 8:.1f}" y="{y + bar_h / 2 + 5}" class="t2" font-size="13">'
                 f'{c["solved"]}/{c["total"]}</text>')
    o.append("</svg>")
    open(path, "w", encoding="utf-8").write("\n".join(o) + "\n")


def attempts_table(attempts):
    lines = ["| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | "
             "Tool calls | `./check` runs |",
             "|---|---|---:|---:|---:|---:|---:|---:|"]
    k = 0
    for a in attempts:
        if a["status"] != "infra_error":
            k += 1
        tag = str(k) if a["status"] != "infra_error" else "–"
        lines.append(f"| {tag} | {a['status']} | {fmt_int(a.get('out_tokens') or 0)} | "
                     f"{fmt_int(a.get('in_tokens') or 0)} | {fmt_int(a.get('total_tokens') or 0)} | "
                     f"{a.get('turns') or 0} | {a.get('tool_calls') or 0} | {a.get('checks') or 0} |")
    return "\n".join(lines) + "\n"


def solution_md(p, folder, solved, winner, attempts, cfg, proof):
    src = p["source"].replace(" (not formalized)", "")
    stmt = p["statement"].strip() or "_(No separate prose statement upstream; the Lean statement is the statement.)_"
    if solved:
        outcome = (f"**Solved** on attempt {winner['counted_n']} of 3 ({fmt_int(winner['out_tokens'])} output tokens, "
                   f"{winner['polarity']}).")
    else:
        outcome = "**Not solved** in 3 attempts."
    s = sums(attempts)
    out = [f"# {p['num']:03d} · {p['title']}", "",
           f"- **Problem id:** `{p['id']}` · **Tier:** {p['tier']} · **Source:** {src} — {p['ref'] or 'n/a'}",
           f"- **lefttosolve.com:** {p['site_url']} (open at launch; first solved there {p['site_solved_at'][:10]}; "
           f"reference proof {p['reference_proof_lines']} lines)",
           f"- **Exactly what the model saw:** [`problems/{p['tier']}/{folder}/`](../../../problems/{p['tier']}/{folder}/)",
           f"- **Budget per attempt:** {fmt_int(cfg['max_output_tokens_per_attempt'])} output tokens, "
           f"{cfg['attempt_timeout_minutes']} min",
           "", "## Statement", "", stmt, "", "## Lean target", "",
           f"`{p['decl']}` in `{p['module']}`:", "", "```lean", p["lean"], "```", "",
           "## Outcome", "", outcome, "",
           f"Totals over all attempts: {s['attempts']} attempt(s), {fmt_int(s['out_tokens'])} output tokens, "
           f"{fmt_int(s['total_tokens'])} total tokens"
           + (f", plus {s['infra_errors']} model-server error(s) that were retried and not counted "
              f"as attempts" if s["infra_errors"] else "") + ".", "",
           "## Attempts", "", "`infra_error` rows are model-server errors: retried, not counted as attempts.", "",
           attempts_table(attempts)]
    if proof is not None:
        out += ["## Accepted proof", "",
                "[`Solution.lean`](Solution.lean), accepted by `harness/check.py` "
                "(see [`verdict.json`](verdict.json)):", "", "```lean", proof.rstrip(), "```", ""]
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--run-simple-medium", required=True)
    ap.add_argument("--run-hard", required=True)
    a = ap.parse_args()
    RUN_FOR_TIER = {"simple": a.run_simple_medium, "medium": a.run_simple_medium, "hard": a.run_hard}
    src = os.path.abspath(a.src)
    meta = json.load(open(os.path.join(src, "data", "problems.json"), encoding="utf-8"))
    states = {n: json.load(open(os.path.join(src, "runs", n, "state.json"), encoding="utf-8"))
              for n in set(RUN_FOR_TIER.values())}
    by_id = {n: {p["id"]: p for p in st["problems"]} for n, st in states.items()}

    res_dir = os.path.join(PUB, "results")
    os.makedirs(res_dir, exist_ok=True)
    for d in ("solutions", "problems"):
        shutil.rmtree(os.path.join(PUB, d), ignore_errors=True)

    att_rows, prob_rows, kept = [], [], []
    counts = {t: dict(solved=0, not_solved=0, total=0) for t in TIERS + ["all"]}
    for p in meta["problems"]:
        run = RUN_FOR_TIER[p["tier"]]
        rp = by_id[run][p["id"]]
        if p["reference_proof_lines"] < MIN_REF_LINES:
            continue  # too short a reference proof: excluded
        if rp["status"] not in ("solved", "failed"):
            continue  # evaluation of this problem did not complete: not reported
        kept.append(p)
        cfg = public_config(states[run]["config"])
        folder = folder_name(p)
        attempts = rp["attempts"]
        solved = rp["status"] == "solved"
        winner = next((x for x in attempts if x["status"] == "solved"), None)
        if winner:  # number the solving attempt among counted attempts (retried provider errors don't count)
            winner = dict(winner, counted_n=sum(x["status"] != "infra_error" for x in attempts[:attempts.index(winner) + 1]))
        for t in (p["tier"], "all"):
            counts[t]["total"] += 1
            counts[t]["solved" if solved else "not_solved"] += 1
        for at in attempts:
            att_rows.append(dict(
                num=p["num"], id=p["id"], tier=p["tier"], attempt=at["n"], status=at["status"],
                counted=at["status"] != "infra_error", stop=at.get("stop") or "", verdict=at.get("verdict") or "",
                polarity=at.get("polarity") or "", out_tokens=at.get("out_tokens") or 0,
                in_tokens=at.get("in_tokens") or 0, total_tokens=at.get("total_tokens") or 0,
                turns=at.get("turns") or 0, tool_calls=at.get("tool_calls") or 0, checks=at.get("checks") or 0,
                reason=(at.get("reason") or "").replace("\n", " ")[:200]))
        s = sums(attempts)
        row = dict(num=p["num"], id=p["id"], tier=p["tier"], source=p["source"].replace(" (not formalized)", ""),
                   title=p["title"], reference_proof_lines=p["reference_proof_lines"],
                   outcome="solved" if solved else "not_solved", solved_on_attempt=winner["counted_n"] if winner else "",
                   budget_out_tokens=cfg["max_output_tokens_per_attempt"],
                   budget_minutes=cfg["attempt_timeout_minutes"], **s,
                   winning_out_tokens=winner["out_tokens"] if winner else "")
        row["model_proof_lines"] = ""
        prob_rows.append(row)
        if winner:
            row["model_proof_lines"] = proof_lines(open(os.path.join(src, winner["dir"], "Solution.final.lean"),
                                                        encoding="utf-8").read())

        # problem folder exactly as the model saw it
        shutil.copytree(os.path.join(src, "problems", p["tier"], folder),
                        os.path.join(PUB, "problems", p["tier"], folder),
                        ignore=shutil.ignore_patterns(".DS_Store"))
        # solution folder
        sdir = os.path.join(PUB, "solutions", p["tier"], folder)
        os.makedirs(sdir)
        proof = None
        if winner:
            adir = os.path.join(src, winner["dir"])
            proof = open(os.path.join(adir, "Solution.final.lean"), encoding="utf-8").read()
            assert "/Users/" not in proof
            open(os.path.join(sdir, "Solution.lean"), "w", encoding="utf-8").write(proof)
            v = json.load(open(os.path.join(adir, "final_verdict.json"), encoding="utf-8"))
            assert v["verdict"] == "accepted", (p["id"], v)
            v.pop("file", None)
            v.pop("seconds", None)          # grader run time; no timings are published
            v["attempt"] = winner["counted_n"]
            json.dump(v, open(os.path.join(sdir, "verdict.json"), "w", encoding="utf-8"), ensure_ascii=False,
                      indent=1)
        open(os.path.join(sdir, "README.md"), "w", encoding="utf-8").write(
            solution_md(p, folder, solved, winner, attempts, cfg, proof))

    meta_out = dict(meta=dict(meta["meta"], set="open-at-launch, evaluated subset"), problems=kept)
    os.makedirs(os.path.join(PUB, "data"), exist_ok=True)
    json.dump(meta_out, open(os.path.join(PUB, "data", "problems.json"), "w", encoding="utf-8"),
              ensure_ascii=False, indent=1)

    with open(os.path.join(res_dir, "attempts.csv"), "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(att_rows[0]))
        w.writeheader()
        w.writerows(att_rows)
    with open(os.path.join(res_dir, "problems.csv"), "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(prob_rows[0]))
        w.writeheader()
        w.writerows(prob_rows)

    tiers = {}
    for t in TIERS + ["all"]:
        R = [r for r in prob_rows if t == "all" or r["tier"] == t]
        A = [x for x in att_rows if t == "all" or x["tier"] == t]
        ml = sorted(r["model_proof_lines"] for r in R if r["outcome"] == "solved")
        rl = sorted(r["reference_proof_lines"] for r in R if r["outcome"] == "solved")
        win = sorted(r["winning_out_tokens"] for r in R if r["outcome"] == "solved")
        tiers[t] = dict(
            **counts[t], solved_first_attempt=sum(r["solved_on_attempt"] == 1 for r in R),
            attempts=sum(x["counted"] for x in A), infra_errors=sum(not x["counted"] for x in A),
            out_tokens=sum(x["out_tokens"] for x in A), in_tokens=sum(x["in_tokens"] for x in A),
            total_tokens=sum(x["total_tokens"] for x in A),
            median_model_proof_lines=ml[len(ml) // 2] if ml else None,
            median_reference_proof_lines_solved=rl[len(rl) // 2] if rl else None,
            median_out_tokens_solving_attempt=win[len(win) // 2] if win else None,
            outcomes={s: sum(x["status"] == s for x in A) for s in
                      ("solved", "token_budget", "timeout", "gave_up", "infra_error")})
    summary = dict(model=MODEL, min_reference_proof_lines=MIN_REF_LINES,
                   configs={t: public_config(states[RUN_FOR_TIER[t]]["config"], "hard" if t == "hard" else "simple-medium") for t in TIERS}, tiers=tiers)
    for name, tier in (("simple-medium", "medium"), ("hard", "hard")):
        d = os.path.join(PUB, "runs", name)
        os.makedirs(d, exist_ok=True)
        json.dump(public_config(states[RUN_FOR_TIER[tier]]["config"], name), open(os.path.join(d, "config.json"), "w"),
                  indent=2)
    json.dump(summary, open(os.path.join(res_dir, "summary.json"), "w", encoding="utf-8"), indent=1)
    svg_chart(counts, os.path.join(res_dir, "solved_by_tier.svg"))
    print(json.dumps(tiers, indent=1))


if __name__ == "__main__":
    main()
