#!/usr/bin/env python3
"""Build problems/<tier>/<NNN>-<id>/ from data/problems.json and the pinned formal-conjectures checkout.

Each folder holds only what the model is allowed to see: the original statement, the exact Lean target,
the upstream Lean file (definitions), and a Solution.lean skeleton. No proofs from lefttosolve.com.
"""
import json, os, re, shutil

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FC = os.path.join(ROOT, "lean", "formal-conjectures")


def folder_name(p):
    return f"{p['num']:03d}-{re.sub(r'[^A-Za-z0-9._-]', '_', p['id'])}"


def problem_md(p):
    stmt = p["statement"].strip() or "(The upstream source gives no separate prose statement for this item; " \
                                     "the Lean statement and the docstrings in Upstream.lean are the statement.)"
    source = re.sub(r"\s*\(not formalized\)", "", p["source"])
    category = p["category"].replace(" (formalized here)", "")
    origin = ("written on lefttosolve.com and reviewed by a person" if "formalized here" in p["category"]
              else "from google-deepmind/formal-conjectures")
    return f"""# {p['title']}

- **Difficulty tier:** {p['tier'].upper()}
- **Problem id:** `{p['id']}`
- **Source:** {source} ({category}) — {p['ref'] or 'n/a'}
- **Lean statement:** {origin}
- **Fields:** {', '.join(p['fields']) or 'n/a'}

## Statement

{stmt}

## Exact Lean target

Declared as `{p['decl']}` in module `{p['module']}`
(file `Upstream.lean` in this folder is a copy of `{p['file']}`; the target is at line {p['line']}):

```lean
{p['lean']}
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import {p['module']}

theorem OMA.solution : type_of% @{p['decl']} := by
  ...
```

or, if the statement is false:

```lean
import {p['module']}

theorem OMA.disproof : ¬ (type_of% @{p['decl']}) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import {p['module']}` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `{p['decl']}` except through `type_of% @{p['decl']}`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
"""


def main():
    data = json.load(open(os.path.join(ROOT, "data", "problems.json"), encoding="utf-8"))
    out = os.path.join(ROOT, "problems")
    shutil.rmtree(out, ignore_errors=True)
    for p in data["problems"]:
        d = os.path.join(out, p["tier"], folder_name(p))
        os.makedirs(d)
        open(os.path.join(d, "PROBLEM.md"), "w", encoding="utf-8").write(problem_md(p))
        open(os.path.join(d, "Solution.lean"), "w", encoding="utf-8").write(
            f"import {p['module']}\n\ntheorem OMA.solution : type_of% @{p['decl']} := by\n  sorry\n")
        shutil.copy(os.path.join(FC, p["file"]), os.path.join(d, "Upstream.lean"))
        json.dump(dict(id=p["id"], num=p["num"], tier=p["tier"], title=p["title"],
                       source=re.sub(r"\s*\(not formalized\)", "", p["source"]),
                       module=p["module"], decl=p["decl"]),
                  open(os.path.join(d, "problem.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(f"wrote {len(data['problems'])} problem folders under {out}")


if __name__ == "__main__":
    main()
