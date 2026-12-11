# 016 · A327836: Least k > 0 such that n^k == 1 (mod (n+1)^(n+1)).

- **Problem id:** `oeis-a327836` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A327836
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a327836 (open at launch; first solved there 2026-11-27; reference proof 9 lines)
- **Exactly what the model saw:** [`problems/simple/016-oeis-a327836/`](../../../problems/simple/016-oeis-a327836/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: a(n) <= 2*(n+1)^n.

## Lean target

`OMA.S_oeis_a327836.main` in `OMAStatements.S_oeis_a327836`:

```lean
theorem main : ∀ n : ℕ, 1 ≤ n → a n ≤ 2 * (n + 1) ^ n
```

## Outcome

**Solved** on attempt 1 of 3 (40,485 output tokens, proof).

Totals over all attempts: 1 attempt(s), 40,485 output tokens, 693,507 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 40,485 | 58,334 | 693,507 | 22 | 25 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a327836

namespace OMA.Aux

open Nat OMA.S_oeis_a327836

/-- `1 + n*c ≡ 1 [MOD n]`. -/
lemma modEq_one_mul (n c : ℕ) : 1 + n * c ≡ 1 [MOD n] := by
  show (1 + n * c) % n = 1 % n
  rw [add_mul_mod_self_left]

/-- Binomial control: `(1+X)^q = 1 + q*X + X^2*C` for some `C`. -/
lemma exists_pow_add (X : ℕ) : ∀ q : ℕ, ∃ C, (1 + X) ^ q = 1 + q * X + X ^ 2 * C := by
  intro q
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨C, hC⟩ := ih
    use q + C + X * C
    rw [pow_succ (1 + X) q, hC]
    ring

/-- Lifting step: `(1 + q^(r+1)*t)^q ≡ 1 [MOD q^(r+2)]`. -/
lemma pow_one_plus (q r t : ℕ) :
    ∃ u, (1 + q ^ (r + 1) * t) ^ q = 1 + q ^ (r + 2) * u := by
  obtain ⟨C, hC⟩ := exists_pow_add (q ^ (r + 1) * t) q
  use t + q ^ r * t ^ 2 * C
  rw [hC]
  rw [show q ^ (r + 2) = q ^ (r + 1) * q from pow_succ q (r + 1)]
  rw [show q ^ (r + 1) = q ^ r * q from pow_succ q r]
  ring

/-- Iterating the lifting step: if `n^2 = 1 + q*c` then `(n^2)^(q^r) = 1 + q^(r+1)*t`. -/
lemma pow_form (n q : ℕ) (h1 : ∃ c, n ^ 2 = 1 + q * c) :
    ∀ r : ℕ, ∃ t, (n ^ 2) ^ (q ^ r) = 1 + q ^ (r + 1) * t := by
  intro r
  induction r with
  | zero => obtain ⟨c, hc⟩ := h1; exact ⟨c, by simpa using hc⟩
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := pow_one_plus q r t
    exact ⟨u, by
      calc (n ^ 2) ^ (q ^ (r + 1))
          = ((n ^ 2) ^ (q ^ r)) ^ q := by rw [pow_succ q r, pow_mul]
        _ = (1 + q ^ (r + 1) * t) ^ q := by rw [ht]
        _ = 1 + q ^ (r + 2) * u := hu
        _ = 1 + q ^ (r + 1 + 1) * u := by
            rw [show q ^ (r + 1 + 1) = q ^ (r + 2) by
              rw [show r + 1 + 1 = r + 2 by omega]]⟩

/-- The key congruence: `(n+1)^(n+1) ∣ n^(2*(n+1)^n) - 1`, stated for `n = m+1`. -/
theorem cong_of_pos (m : ℕ) :
    (m + 1) ^ (2 * (m + 2) ^ (m + 1)) ≡ 1 [MOD (m + 2) ^ (m + 2)] := by
  have h1 : ∃ c, (m + 1) ^ 2 = 1 + (m + 2) * c := ⟨m, by ring⟩
  obtain ⟨t, ht⟩ := pow_form (m + 1) (m + 2) h1 (m + 1)
  show (m + 1) ^ (2 * (m + 2) ^ (m + 1)) ≡ 1 [MOD (m + 2) ^ (m + 1 + 1)]
  rw [show (m + 1) ^ (2 * (m + 2) ^ (m + 1)) = ((m + 1) ^ 2) ^ ((m + 2) ^ (m + 1)) from by
    rw [pow_mul]]
  rw [ht]
  exact modEq_one_mul _ t

/-- `2*(n+1)^n` is an admissible exponent in the definition of `a n`. -/
theorem good_two_pow (n : ℕ) (hn : 1 ≤ n) : Good n (2 * (n + 1) ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : 0 < (m + 1 + 1) ^ (m + 1) := pow_pos (by omega : 0 < m + 1 + 1) (m + 1)
  exact And.intro (mul_pos (by norm_num : 0 < 2) hp) (cong_of_pos m)

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a327836.main := by
  intro n hn
  have hmem : 2 * (n + 1) ^ n ∈ {k | OMA.S_oeis_a327836.Good n k} :=
    OMA.Aux.good_two_pow n hn
  exact csInf_le ⟨0, fun k _ => Nat.zero_le k⟩ hmem
```
