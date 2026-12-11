# A026021: a(n) = T(n, [n/2]), where T is the array defined in A026009.

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a026021`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A026021
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture: -(n+7)*(5*n-34)*a(n) + 8*(-n-14)*a(n-1) + (27*n^2-83*n-428)*a(n-2) + 8*(4*n+5)*a(n-3) 44*(n-3)*(7*n-27)*a(n-4) = 0.

## Exact Lean target

Declared as `OMA.S_oeis_a026021.main` in module `OMAStatements.S_oeis_a026021`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a026021.lean`; the target is at line 0):

```lean
theorem main : ∀ n : ℕ, 4 ≤ n →
    -((n : ℚ) + 7) * (5 * (n : ℚ) - 34) * a n + 8 * (-(n : ℚ) - 14) * a (n - 1)
      + (27 * (n : ℚ) ^ 2 - 83 * (n : ℚ) - 428) * a (n - 2)
      + 8 * (4 * (n : ℚ) + 5) * a (n - 3)
      - 4 * ((n : ℚ) - 3) * (7 * (n : ℚ) - 27) * a (n - 4) = 0
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a026021

theorem OMA.solution : type_of% @OMA.S_oeis_a026021.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a026021

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a026021.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a026021` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a026021.main` except through `type_of% @OMA.S_oeis_a026021.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
