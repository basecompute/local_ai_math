# 018 · A262965: Least number k such that k mod s = prime(n) where s is the sum of the distinct primes dividing k.

- **Problem id:** `oeis-a262965` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A262965
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a262965 (open at launch; first solved there 2026-11-28; reference proof 10 lines)
- **Exactly what the model saw:** [`problems/simple/018-oeis-a262965/`](../../../problems/simple/018-oeis-a262965/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: a(n) exists for all n > 0.

## Lean target

`OMA.S_oeis_a262965.main` in `OMAStatements.S_oeis_a262965`:

```lean
theorem main :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ k % sopf k = Nat.nth Nat.Prime (n - 1)
```

## Outcome

**Solved** on attempt 2 of 3 (39,325 output tokens, proof).

Totals over all attempts: 2 attempt(s), 119,739 output tokens, 2,679,813 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | timeout | 80,414 | 109,309 | 1,511,963 | 34 | 34 | 0 |
| 2 | solved | 39,325 | 74,573 | 1,167,850 | 36 | 39 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a262965

namespace OMA.Aux

open Finset

/-- The distinct prime factors of `p * q ^ a` for distinct primes `p, q` and `0 < a`. -/
theorem primeFactors_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {a : ℕ} (ha : 0 < a) :
    (p * q ^ a).primeFactors = {p, q} := by
  have hk : p * q ^ a ≠ 0 := Nat.ne_of_gt (mul_pos hp.pos (pow_pos hq.pos a))
  apply Finset.ext
  intro r
  rw [Nat.mem_primeFactors_of_ne_zero hk, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hrp, hdvd⟩
    rw [Nat.Prime.dvd_mul hrp] at hdvd
    rcases hdvd with h | h
    · rcases hp.eq_one_or_self_of_dvd r h with h1 | h1
      · exact absurd h1 hrp.ne_one
      · exact Or.inl h1
    · have h2 : r ∣ q := hrp.dvd_of_dvd_pow h
      rcases hq.eq_one_or_self_of_dvd r h2 with h1 | h1
      · exact absurd h1 hrp.ne_one
      · exact Or.inr h1
  · rintro (h | h)
    · rw [h]
      exact ⟨hp, dvd_mul_of_dvd_left (dvd_refl p) (q ^ a)⟩
    · rw [h]
      exact ⟨hq, dvd_mul_of_dvd_right (dvd_pow (dvd_refl q) (Nat.pos_iff_ne_zero.mp ha)) p⟩

/-- For every prime `p` there is a positive `k` with `k % sopf k = p`. -/
theorem exists_k (p : ℕ) (hp : p.Prime) : ∃ k : ℕ, 0 < k ∧ k % OMA.S_oeis_a262965.sopf k = p := by
  obtain ⟨q, _hqle, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hne : p ≠ q := by omega
  have hq0 : 0 < q := hq.pos
  have hd1 : 1 < p + q := by
    have h1 := hp.two_le
    have h2 := hq.two_le
    omega
  have hc : q.Coprime (p + q) := by
    rw [Nat.coprime_add_self_right]
    rw [Nat.coprime_primes hq hp]
    exact hne.symm
  have ha : 0 < Nat.totient (p + q) := Nat.totient_pos.mpr (by omega)
  refine ⟨p * q ^ Nat.totient (p + q), mul_pos hp.pos (pow_pos hq0 _), ?_⟩
  have hs : OMA.S_oeis_a262965.sopf (p * q ^ Nat.totient (p + q)) = p + q := by
    unfold OMA.S_oeis_a262965.sopf
    rw [primeFactors_pow hp hq ha, Finset.sum_pair hne]
  have h2 : (p * q ^ Nat.totient (p + q)) % (p + q) = p := by
    rw [Nat.mul_mod, Nat.pow_totient_mod_eq_one hd1 hc, Nat.mul_one, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.lt_add_of_pos_right hq0)]
  rw [hs]
  exact h2

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a262965.main := by
  intro n hn
  exact OMA.Aux.exists_k (Nat.nth Nat.Prime (n - 1)) (Nat.prime_nth_prime (n - 1))
```
