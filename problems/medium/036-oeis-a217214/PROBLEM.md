# A217214: G.f.: (P-Q*(sqrt(1-4*x)))/(x*(1-4*x)^3) where P=(1-4*x)^3*(1-x-x^2), Q=1-11*x+39*x^2-40*x^3-22*x^4.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a217214`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A217214
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture D-finite with recurrence: -(n+1)*(423*n-1718)*a(n) +(-423*n^2+4779*n+1718)*a(n-1) +(17801*n^2-84527*n+75390)*a(n-2) -2*(9341*n-20828)*(2*n-7)*a(n-3)=0.

## Exact Lean target

Declared as `OMA.S_oeis_a217214.main` in module `OMAStatements.S_oeis_a217214`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a217214.lean`; the target is at line 0):

```lean
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X →
    coeff 0 S = 1 →
    X * (1 - 4 * X) ^ 3 * G =
      (1 - 4 * X) ^ 3 * (1 - X - X ^ 2) - (1 - 11 * X + 39 * X ^ 2 - 40 * X ^ 3 - 22 * X ^ 4) * S →
    ∀ n : ℕ, 5 ≤ n →
      (1718 + 1295 * (n : ℚ) - 423 * (n : ℚ) ^ 2) * coeff n G + (1718 + 4779 * (n : ℚ) - 423 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (75390 - 84527 * (n : ℚ) + 17801 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-291592 + 214086 * (n : ℚ) - 37364 * (n : ℚ) ^ 2) * coeff (n - 3) G = 0
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a217214

theorem OMA.solution : type_of% @OMA.S_oeis_a217214.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a217214

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a217214.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a217214` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a217214.main` except through `type_of% @OMA.S_oeis_a217214.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
