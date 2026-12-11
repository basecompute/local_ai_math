# A112992: Numbers k such that ceiling(2^(2^k mod k)/3) is odd.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a112992`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A112992
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture: the odd values of ceiling(2^(2^k mod k)/3) are Jacobsthal numbers (and the even values are 1 plus a Jacobsthal number).

## Exact Lean target

Declared as `OMA.S_oeis_a112992.main` in module `OMAStatements.S_oeis_a112992`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a112992.lean`; the target is at line 0):

```lean
theorem main :
    ∀ k : ℕ, 1 ≤ k →
      (Odd (c k) → ∃ j : ℕ, c k = (J j : ℤ)) ∧
      (Even (c k) → ∃ j : ℕ, c k = (J j : ℤ) + 1)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a112992

theorem OMA.solution : type_of% @OMA.S_oeis_a112992.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a112992

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a112992.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a112992` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a112992.main` except through `type_of% @OMA.S_oeis_a112992.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
