# A127711: Inverse of the triangle A(n,k) = 1/F(n+1) if k <= n <= 2k, 0 otherwise.

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a127711`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A127711
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

It is conjectured that all elements of this triangle are integers. Row sums are A127712.

## Exact Lean target

Declared as `OMA.S_oeis_a127711.main` in module `OMAStatements.S_oeis_a127711`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a127711.lean`; the target is at line 0):

```lean
theorem main : ∀ (N : ℕ) (i j : Fin (N + 1)),
    ∃ z : ℤ, (triangle N)⁻¹ i j = (z : ℚ)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a127711

theorem OMA.solution : type_of% @OMA.S_oeis_a127711.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a127711

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a127711.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a127711` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a127711.main` except through `type_of% @OMA.S_oeis_a127711.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
