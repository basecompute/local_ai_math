# A221525: Number of 0..n arrays of length 5 with each element differing from at least one neighbor by 2 or more.

- **Difficulty tier:** HARD
- **Problem id:** `oeis-a221525`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A221525
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** General Algebra

## Statement

Conjectures from Colin Barker, Aug 06 2018: G.f.: 2*x^2*(3 + 29*x + 31*x^2 + 7*x^3 - 11*x^4 + 2*x^5 - x^6) / (1 - x)^6. a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6) for n>8.

## Exact Lean target

Declared as `OMA.S_oeis_a221525.main` in module `OMAStatements.S_oeis_a221525`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a221525.lean`; the target is at line 0):

```lean
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 6 =
      2 * X ^ 2 * (3 + 29 * X + 31 * X ^ 2 + 7 * X ^ 3 - 11 * X ^ 4 + 2 * X ^ 5 - X ^ 6) ∧
    ∀ n : ℕ, 8 < n → (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) +
      6 * a (n - 5) - a (n - 6)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a221525

theorem OMA.solution : type_of% @OMA.S_oeis_a221525.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a221525

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221525.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a221525` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a221525.main` except through `type_of% @OMA.S_oeis_a221525.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
