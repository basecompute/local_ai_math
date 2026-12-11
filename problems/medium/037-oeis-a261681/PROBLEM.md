# A261681: a(n) = 2^n + binomial(n, floor(n/2)) - 1.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a261681`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A261681
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Combinatorics

## Statement

Conjecture: -(n+1)*(n-4)*a(n) +(3*n^2-9*n-8)*a(n-1) +2*(n^2-9*n+16)*a(n-2) +4*(-3*n^2+18*n-25)*a(n-3) +8*(n-3)^2*a(n-4)=0.

## Exact Lean target

Declared as `OMA.S_oeis_a261681.main` in module `OMAStatements.S_oeis_a261681`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a261681.lean`; the target is at line 0):

```lean
theorem main : ∀ n : ℕ, 4 ≤ n →
    -((n : ℤ) + 1) * ((n : ℤ) - 4) * a n + (3 * (n : ℤ) ^ 2 - 9 * n - 8) * a (n - 1) +
      2 * ((n : ℤ) ^ 2 - 9 * n + 16) * a (n - 2) + 4 * (-3 * (n : ℤ) ^ 2 + 18 * n - 25) * a (n - 3) +
      8 * ((n : ℤ) - 3) ^ 2 * a (n - 4) = 0
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a261681

theorem OMA.solution : type_of% @OMA.S_oeis_a261681.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a261681

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261681.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a261681` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a261681.main` except through `type_of% @OMA.S_oeis_a261681.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
