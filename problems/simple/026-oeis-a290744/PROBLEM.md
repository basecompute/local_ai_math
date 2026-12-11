# A290744: Maximum number of distinct Lyndon factors that can appear in words of length n over an alphabet of size 5.

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a290744`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A290744
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Combinatorics

## Statement

Conjectures from Colin Barker, Oct 03 2017: G.f.: x*(5 - 4*x + x^2 + x^3 + x^4 - 5*x^5 + 5*x^6) / ((1 - x)^3*(1 + x + x^2 + x^3 + x^4)). a(n) = 2*a(n-1) - a(n-2) + a(n-5) - 2*a(n-6) + a(n-7) for n>6.

## Exact Lean target

Declared as `OMA.S_oeis_a290744.main` in module `OMAStatements.S_oeis_a290744`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a290744.lean`; the target is at line 0):

```lean
theorem main :
    (PowerSeries.mk (fun n => (b n : ℚ)) * ((1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
      X * (5 - 4 * X + X ^ 2 + X ^ 3 + X ^ 4 - 5 * X ^ 5 + 5 * X ^ 6)) ∧
    (∀ n : ℕ, 7 ≤ n → a n = 2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7))
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a290744

theorem OMA.solution : type_of% @OMA.S_oeis_a290744.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a290744

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290744.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a290744` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a290744.main` except through `type_of% @OMA.S_oeis_a290744.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
