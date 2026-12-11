# A210374: Number of 2 X 2 matrices with all terms in {0,1,...,n} and (sum of terms) = n+2.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a210374`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A210374
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjectures from Colin Barker, Dec 07 2017: G.f.: x*(4 + 3*x - 12*x^2 + 6*x^3) / (1 - x )^4. a(n) = (-36 + 47*n + 12*n^2 + n^3) / 6 for n>0. a(n) = 4*a(n-1) - 6*a(n-2) + 4*a(n-3) - a(n-4) for n>4.

## Exact Lean target

Declared as `OMA.S_oeis_a210374.main` in module `OMAStatements.S_oeis_a210374`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a210374.lean`; the target is at line 0):

```lean
theorem main : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 4 =
      PowerSeries.X * (4 + 3 * PowerSeries.X - 12 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3) ∧
    (∀ n : ℕ, 0 < n → (a n : ℚ) = (-36 + 47 * (n : ℚ) + 12 * (n : ℚ) ^ 2 + (n : ℚ) ^ 3) / 6) ∧
    (∀ n : ℕ, 4 < n →
      (a n : ℤ) = 4 * (a (n - 1) : ℤ) - 6 * (a (n - 2) : ℤ) + 4 * (a (n - 3) : ℤ)
        - (a (n - 4) : ℤ))
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a210374

theorem OMA.solution : type_of% @OMA.S_oeis_a210374.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a210374

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210374.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a210374` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a210374.main` except through `type_of% @OMA.S_oeis_a210374.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
