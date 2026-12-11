# A184679: Number of (n+1) X 3 binary arrays with every 2 X 2 subblock singular.

- **Difficulty tier:** HARD
- **Problem id:** `oeis-a184679`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A184679
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjectures from Colin Barker, Apr 14 2018: G.f.: 4*x*(7 - 3*x - 24*x^2) / ((1 - 2*x)*(1 - 3*x - 6*x^2)). a(n) = 2^(-2-n)*(11*2^(1+2*n) - 3*(3-sqrt(33))^n*(-55+7*sqrt(33)) + 3*(3+sqrt(33))^n*(55+7*sqrt(33))) / 11.

## Exact Lean target

Declared as `OMA.S_oeis_a184679.main` in module `OMAStatements.S_oeis_a184679`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a184679.lean`; the target is at line 0):

```lean
theorem main :
    (∀ n > 3, (a n : ℤ) = 5 * a (n - 1) - 12 * a (n - 3)) ∧
    (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * ((1 - 2 * X) * (1 - 3 * X - 6 * X ^ 2)) =
      4 * (7 - 3 * X - 24 * X ^ 2)) ∧
    (∀ n ≥ 1, (a n : ℝ) = (2 : ℝ) ^ (-2 - (n : ℤ)) * (11 * 2 ^ (1 + 2 * n) -
      3 * (3 - √33) ^ n * (-55 + 7 * √33) + 3 * (3 + √33) ^ n * (55 + 7 * √33)) / 11)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a184679

theorem OMA.solution : type_of% @OMA.S_oeis_a184679.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a184679

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a184679.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a184679` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a184679.main` except through `type_of% @OMA.S_oeis_a184679.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
