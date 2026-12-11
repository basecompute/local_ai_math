# A057663: Primes p such that p + 2^p is also a prime.

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a057663`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A057663
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

These terms satisfy phi(k + 2^k) = phi(k) + 2^k, where phi is A000010, the Euler totient function. Conjecture: this sequence gives all numbers k that satisfy the condition phi(k + 2^k) = phi(k) + 2^k.

## Exact Lean target

Declared as `OMA.S_oeis_a057663.main` in module `OMAStatements.S_oeis_a057663`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a057663.lean`; the target is at line 0):

```lean
theorem main : ∀ k : ℕ, 1 ≤ k →
    (Nat.totient (k + 2 ^ k) = Nat.totient k + 2 ^ k ↔ k.Prime ∧ (k + 2 ^ k).Prime)
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a057663

theorem OMA.solution : type_of% @OMA.S_oeis_a057663.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a057663

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a057663.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a057663` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a057663.main` except through `type_of% @OMA.S_oeis_a057663.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
