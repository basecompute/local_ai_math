# A227513: Round(-1/n + 1/log((2n+1)/(2n-1))).

- **Difficulty tier:** HARD
- **Problem id:** `oeis-a227513`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A227513
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

a(n) = 12*n^3 - round(9*n/5) (conjectured, based on computations by Peter J. C. Moses, Jul 14 2013). · a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) + a(n-5) - 3*a(n-6) + 3*a(n-7) - a(n-8) (conjectured; verified up to n = 100000 ). · G.f.: x*(10 + 62*x + 73*x^2 + 70*x^3 + 73*x^4 + 62*x^5 + 10*x^6)/((-1 + x)^4*(1 + x + x^2 + x^3 + x^4)) (conjectured).

## Exact Lean target

Declared as `OMA.S_oeis_a227513.main` in module `OMAStatements.S_oeis_a227513`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a227513.lean`; the target is at line 0):

```lean
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 12 * n ^ 3 - round (9 * n / 5 : ℚ)) ∧
      (∀ n : ℕ, 9 ≤ n → a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 5)
        - 3 * a (n - 6) + 3 * a (n - 7) - a (n - 8)) ∧
      PowerSeries.mk (fun n => if n = 0 then 0 else a n) *
          ((-1 + X) ^ 4 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : ℤ⟦X⟧) =
        X * (10 + 62 * X + 73 * X ^ 2 + 70 * X ^ 3 + 73 * X ^ 4 + 62 * X ^ 5 + 10 * X ^ 6)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a227513

theorem OMA.solution : type_of% @OMA.S_oeis_a227513.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a227513

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227513.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a227513` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a227513.main` except through `type_of% @OMA.S_oeis_a227513.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
