# A059140: A hierarchical sequence (S(W2{2}*c) - see A059126).

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a059140`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A059140
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjectures from Colin Barker, Oct 07 2015: a(n) = 2*(-5 + 7*2^n) - 3*n. a(n) = 4*a(n-1) - 5*a(n-2) + 2*a(n-3) for n > 2. G.f.: (x-4) / ((x-1)^2*(2*x-1)).

## Exact Lean target

Declared as `OMA.S_oeis_a059140.main` in module `OMAStatements.S_oeis_a059140`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a059140.lean`; the target is at line 0):

```lean
theorem main :
    (∀ n : ℕ, (a n : ℤ) = 2 * (-5 + 7 * 2 ^ n) - 3 * n) ∧
    (∀ n : ℕ, 3 ≤ n → (a n : ℤ) = 4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (2 * X - 1)) = X - 4
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a059140

theorem OMA.solution : type_of% @OMA.S_oeis_a059140.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a059140

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a059140.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a059140` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a059140.main` except through `type_of% @OMA.S_oeis_a059140.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
