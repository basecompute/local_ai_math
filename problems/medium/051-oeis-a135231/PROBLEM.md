# A135231: Row sums of triangle A135230.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a135231`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A135231
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Geometry

## Statement

Conjectures from Chai Wah Wu, Aug 31 2023: a(n) = 2*a(n-1) + a(n-2) - 2*a(n-3) for n > 3. G.f.: (-2*x^3 - x^2 + 1)/((x - 1)*(x + 1)*(2*x - 1)). · Equivalent conjecture: a(n) = A128209(n+1) for n>0.

## Exact Lean target

Declared as `OMA.S_oeis_a135231.main` in module `OMAStatements.S_oeis_a135231`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a135231.lean`; the target is at line 0):

```lean
theorem main :
    PowerSeries.mk a * ((X - 1) * (X + 1) * (2 * X - 1) : PowerSeries ℤ) =
      -2 * X ^ 3 - X ^ 2 + 1 ∧
    (∀ n : ℕ, 3 < n → a n = 2 * a (n - 1) + a (n - 2) - 2 * a (n - 3)) ∧
    (∀ n : ℕ, 0 < n → a n = A001045 (n + 1) + 1)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a135231

theorem OMA.solution : type_of% @OMA.S_oeis_a135231.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a135231

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a135231.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a135231` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a135231.main` except through `type_of% @OMA.S_oeis_a135231.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
