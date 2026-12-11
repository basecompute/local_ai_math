# A037301: Numbers whose base-2 and base-3 expansions have the same digit sum.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a037301`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A037301
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

a(5) = 10, a(6) = 11, a(7) = 12 and a(8) = 13 is the first time that four consecutive terms appear in this sequence. Conjecture: There is no occurrence of five or more consecutive terms of a(n). Tested by exhaustive search up to a(n) = 3^29.

## Exact Lean target

Declared as `OMA.S_oeis_a037301.main` in module `OMAStatements.S_oeis_a037301`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a037301.lean`; the target is at line 0):

```lean
theorem main :
    (∀ n : ℕ, ¬ (∀ i : ℕ, i < 5 → equalDigitSums (n + i))) ∧
    (∀ i : ℕ, i < 4 → equalDigitSums (10 + i))
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a037301

theorem OMA.solution : type_of% @OMA.S_oeis_a037301.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a037301

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a037301.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a037301` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a037301.main` except through `type_of% @OMA.S_oeis_a037301.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
