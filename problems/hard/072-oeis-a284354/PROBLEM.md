# A284354: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellul

- **Difficulty tier:** HARD
- **Problem id:** `oeis-a284354`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A284354
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjectures from Colin Barker, Mar 26 2017: G.f.: (1 + x + x^2) / ((1 - x)*(1 - 2*x)*(1 + 2*x)). a(n) = (2^(n+3) - 4)/4 for n even. a(n) = (3*2^(n+1) - 4)/4 for n odd. a(n) = a(n-1) + 4*a(n-2) - 4*a(n-3) for n>2.

## Exact Lean target

Declared as `OMA.S_oeis_a284354.main` in module `OMAStatements.S_oeis_a284354`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a284354.lean`; the target is at line 0):

```lean
theorem main :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) =
      (1 + X + X ^ 2 : PowerSeries ℤ) ∧
    (∀ n : ℕ, n % 2 = 0 → 4 * (a n : ℤ) = 2 ^ (n + 3) - 4) ∧
    (∀ n : ℕ, n % 2 = 1 → 4 * (a n : ℤ) = 3 * 2 ^ (n + 1) - 4) ∧
    (∀ n : ℕ, 2 < n → (a n : ℤ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3))
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a284354

theorem OMA.solution : type_of% @OMA.S_oeis_a284354.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a284354

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284354.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a284354` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a284354.main` except through `type_of% @OMA.S_oeis_a284354.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
