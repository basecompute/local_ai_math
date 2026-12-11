# A262965: Least number k such that k mod s = prime(n) where s is the sum of the distinct primes dividing k.

- **Difficulty tier:** SIMPLE
- **Problem id:** `oeis-a262965`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A262965
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture: a(n) exists for all n > 0.

## Exact Lean target

Declared as `OMA.S_oeis_a262965.main` in module `OMAStatements.S_oeis_a262965`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a262965.lean`; the target is at line 0):

```lean
theorem main :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ k % sopf k = Nat.nth Nat.Prime (n - 1)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a262965

theorem OMA.solution : type_of% @OMA.S_oeis_a262965.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a262965

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262965.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a262965` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a262965.main` except through `type_of% @OMA.S_oeis_a262965.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
