# A162475: Expansion of c(x/(1-x)^4), c(x) the g.f. of A000108.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a162475`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A162475
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture: (n+1)*a(n) +3*(2-3n)*a(n-1) +2*(7n-20)*a(n-2) +2*(22-5n)*a(n-3) +(5n-31)*a(n-4) +(8-n)*a(n-5)=0.

## Exact Lean target

Declared as `OMA.S_oeis_a162475.main` in module `OMAStatements.S_oeis_a162475`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a162475.lean`; the target is at line 0):

```lean
theorem main : ∀ T G : ℚ⟦X⟧, T ^ 2 * (1 - X) ^ 4 = (1 - X) ^ 4 - 4 * X →
    coeff 0 T = 1 →
    2 * X * G = (1 - X) ^ 4 * (1 - T) →
    ∀ n : ℕ, 6 ≤ n →
      (1 + (n : ℚ)) * coeff n G + (6 - 9 * (n : ℚ)) * coeff (n - 1) G +
        (-40 + 14 * (n : ℚ)) * coeff (n - 2) G + (44 - 10 * (n : ℚ)) * coeff (n - 3) G +
        (-31 + 5 * (n : ℚ)) * coeff (n - 4) G + (8 - (n : ℚ)) * coeff (n - 5) G = 0
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a162475

theorem OMA.solution : type_of% @OMA.S_oeis_a162475.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a162475

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a162475.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a162475` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a162475.main` except through `type_of% @OMA.S_oeis_a162475.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
