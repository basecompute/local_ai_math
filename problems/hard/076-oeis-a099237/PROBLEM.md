# A099237: a(n) = Sum_{k=0..n} binomial(n*(n-k), k).

- **Difficulty tier:** HARD
- **Problem id:** `oeis-a099237`
- **Source:** OEIS conjectures (research open) — https://oeis.org/A099237
- **Lean statement:** written on lefttosolve.com and reviewed by a person
- **Fields:** Number Theory

## Statement

From Peter Bala, Jan 19 2023: Conjectures: a(2^k) == 1 (mod 2^k) and a(3^k) == 1 (mod 3^(k+1)); a(p^k) == 1 (mod p^(k+1)) for all primes p >= 5. Let m be a positive integer. Similar recurrences may hold for the sequence whose n-th term is given by Sum_{k = 0..n} binomial(m*n*k, n-k). Cf. A359842.

## Exact Lean target

Declared as `OMA.S_oeis_a099237.main` in module `OMAStatements.S_oeis_a099237`
(file `Upstream.lean` in this folder is a copy of `OMAStatements/S_oeis_a099237.lean`; the target is at line 0):

```lean
theorem main :
    (∀ k : ℕ, 1 ≤ k → a (2 ^ k) ≡ 1 [MOD 2 ^ k]) ∧
    (∀ k : ℕ, 1 ≤ k → a (3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)]) ∧
    (∀ p k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k → a (p ^ k) ≡ 1 [MOD p ^ (k + 1)])
```

## Your task

Decide whether the statement is true or false and prove it in Lean 4 (Mathlib is available).
Write the proof in `Solution.lean`. Exactly one of these two shapes is accepted:

```lean
import OMAStatements.S_oeis_a099237

theorem OMA.solution : type_of% @OMA.S_oeis_a099237.main := by
  ...
```

or, if the statement is false:

```lean
import OMAStatements.S_oeis_a099237

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a099237.main) := by
  ...
```

Rules (enforced by `./check`): first line exactly `import OMAStatements.S_oeis_a099237` (further imports: Mathlib only);
no `sorry`, `admit`, `axiom`, `native_decide`, string literals, `#`-commands, metaprogramming or attributes
other than `@[simp]`; `set_option maxHeartbeats N in` / `maxRecDepth N in` are allowed. Helper lemmas and
definitions (e.g. in `namespace OMA.Aux`) are fine. Do not refer to `OMA.S_oeis_a099237.main` except through `type_of% @OMA.S_oeis_a099237.main`.
The kernel must accept the proof with no axioms beyond propext, Classical.choice, Quot.sound.

## Tools in this folder

- `./lean <file.lean>` — compile any scratch file in the project environment (use `#check`, `example`,
  `exact?`, `#eval` freely in scratch files; they are only forbidden in Solution.lean).
- `./check` — the official grader for `Solution.lean`. Prints ACCEPTED or the reason for rejection.
  Run it when you believe you have a solution. The problem counts as solved only when it prints ACCEPTED.
