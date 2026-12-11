# A354478: a(n) is the numerator of Sum_{k=1..n} 1 / Stirling1(n,k).

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a354478`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A354478
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture: a(n)/A354479(n) tends to 1 as n tends to infinity. For comparison: A112290(n)/A112291(n) tends to 2 as n tends to infinity.

## Exact Lean target

Declared as `OMA.S_oeis_a354478.main` in module `OMAStatements.S_oeis_a354478`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a354478.lean`; the target is at line 0):

```lean
theorem main :
    Filter.Tendsto (fun n : ℕ => ((rowSum n).num : ℝ) / ((rowSum n).den : ℝ))
      Filter.atTop (nhds 1)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a354478

theorem OMA.solution : type_of% @OMA.S_oeis_a354478.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a354478

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354478.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a354478` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a354478.main` except through `type_of% @OMA.S_oeis_a354478.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
