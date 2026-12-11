# A273871: Primes p such that (4^(p-1)-1) == 0 mod ((p-1)^2+1).

- **Difficulty tier:** MEDIUM
- **Problem id:** `oeis-a273871`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A273871
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

Conjecture 1: also primes p such that ((4^k)^(p-1)-1) == 0 mod ((p-1)^2+1) for all k >= 0. · Conjecture 2: supersequence of Fermat primes (A019434).

## Exact Lean target

Declared as `OMA.S_oeis_a273871.main` in module `OMAStatements.S_oeis_a273871`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a273871.lean`; the target is at line 0):

```lean
theorem main :
    (∀ p : ℕ, InSeq p ↔ (p.Prime ∧ ∀ k : ℕ, (p - 1) ^ 2 + 1 ∣ (4 ^ k) ^ (p - 1) - 1)) ∧
    (∀ m : ℕ, (Nat.fermatNumber m).Prime → InSeq (Nat.fermatNumber m))
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a273871

theorem OMA.solution : type_of% @OMA.S_oeis_a273871.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a273871

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a273871.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a273871` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a273871.main` except through `type_of% @OMA.S_oeis_a273871.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
