# A345651: Fourth column of A008296.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a345651`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A345651
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture: D-finite with recurrence a(n) +2*(2*n-13)*a(n-1) +(6*n^2-84*n+295)*a(n-2) +(2*n-15)*(2*n^2-30*n+113)*a(n-3) +(n-8)^4*a(n-4)=0.

## Exact Lean target

Declared as `OMA.S_oeis_a345651.main` in module `OMAStatements.S_oeis_a345651`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a345651.lean`; the target is at line 0):

```lean
theorem main : ∀ n : ℕ, 9 ≤ n →
    a n + 2 * (2 * n - 13 : ℚ) * a (n - 1) + (6 * n ^ 2 - 84 * n + 295 : ℚ) * a (n - 2) +
      (2 * n - 15 : ℚ) * (2 * n ^ 2 - 30 * n + 113 : ℚ) * a (n - 3) +
      ((n : ℚ) - 8) ^ 4 * a (n - 4) = 0
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a345651

theorem OMA.solution : type_of% @OMA.S_oeis_a345651.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a345651

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a345651.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a345651` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a345651.main` except through `type_of% @OMA.S_oeis_a345651.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
