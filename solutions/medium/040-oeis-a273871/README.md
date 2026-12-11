# 040 · A273871: Primes p such that (4^(p-1)-1) == 0 mod ((p-1)^2+1).

- **Problem id:** `oeis-a273871` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A273871
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a273871 (open at launch; first solved there 2026-11-28; reference proof 26 lines)
- **Exactly what the model saw:** [`problems/medium/040-oeis-a273871/`](../../../problems/medium/040-oeis-a273871/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture 1: also primes p such that ((4^k)^(p-1)-1) == 0 mod ((p-1)^2+1) for all k >= 0. · Conjecture 2: supersequence of Fermat primes (A019434).

## Lean target

`OMA.S_oeis_a273871.main` in `OMAStatements.S_oeis_a273871`:

```lean
theorem main :
    (∀ p : ℕ, InSeq p ↔ (p.Prime ∧ ∀ k : ℕ, (p - 1) ^ 2 + 1 ∣ (4 ^ k) ^ (p - 1) - 1)) ∧
    (∀ m : ℕ, (Nat.fermatNumber m).Prime → InSeq (Nat.fermatNumber m))
```

## Outcome

**Solved** on attempt 1 of 3 (32,363 output tokens, proof).

Totals over all attempts: 1 attempt(s), 32,363 output tokens, 730,986 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 32,363 | 57,087 | 730,986 | 26 | 28 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a273871

namespace OMA.Aux

lemma even_two_pow {n : ℕ} (hn : 0 < n) : Even (2 ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.pow_succ]
  exact ⟨2 ^ m, Nat.mul_two _⟩

lemma add_one_dvd_pow_sub_one {x n : ℕ} (h : Even n) : x + 1 ∣ x ^ n - 1 := by
  obtain ⟨k, rfl⟩ := h
  have h2 : x + 1 ∣ x ^ 2 - 1 := by
    rcases x with _|y
    · simp
    · refine ⟨y, ?_⟩
      have h3 : (y + 1) ^ 2 = y ^ 2 + 2 * y + 1 := by ring
      rw [h3, Nat.add_sub_cancel]
      ring
  have h3 : x ^ 2 - 1 ∣ (x ^ 2) ^ k - 1 := Nat.sub_one_dvd_pow_sub_one _ _
  have h5 : x + 1 ∣ (x ^ 2) ^ k - 1 := Dvd.dvd.trans h2 h3
  have h4 : (x ^ 2) ^ k = x ^ (k + k) := by
    rw [← Nat.pow_mul, Nat.two_mul]
  rw [h4] at h5
  exact h5

lemma pow_two_pow_add_one_dvd : ∀ m : ℕ, 2 ^ 2 ^ (m + 1) + 1 ∣ 4 ^ 2 ^ 2 ^ m - 1 := by
  intro m
  have hge : m < 2 ^ m := Nat.lt_two_pow_self
  have h1 : 2 * 2 ^ 2 ^ m = 2 ^ (m + 1) * 2 ^ (2 ^ m - m) := by
    rw [show 2 * 2 ^ 2 ^ m = 2 ^ (2 ^ m + 1) from by rw [Nat.pow_succ, Nat.mul_comm]]
    have h2 : 2 ^ m + 1 = (m + 1) + (2 ^ m - m) := by omega
    rw [h2, Nat.pow_add]
  have hev : Even (2 ^ (2 ^ m - m)) := even_two_pow (by omega)
  have hEq : 4 ^ 2 ^ 2 ^ m = (2 ^ 2 ^ (m + 1)) ^ 2 ^ (2 ^ m - m) := by
    show (2 ^ 2) ^ 2 ^ 2 ^ m = (2 ^ 2 ^ (m + 1)) ^ 2 ^ (2 ^ m - m)
    rw [← Nat.pow_mul, h1, ← Nat.pow_mul]
  have hd := add_one_dvd_pow_sub_one (x := 2 ^ 2 ^ (m + 1)) hev
  rw [← hEq] at hd
  exact hd

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a273871.main := by
  refine ⟨?_, ?_⟩
  · intro p
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨hp, fun k ↦ h.trans ?_⟩
      have h1 : (4 ^ k) ^ (p - 1) = (4 ^ (p - 1)) ^ k := by
        rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      rw [h1]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      have h1 : (4 ^ 1) ^ (p - 1) - 1 = 4 ^ (p - 1) - 1 := by rw [Nat.pow_one]
      rw [← h1]
      exact h 1
  · intro m hm
    refine ⟨hm, ?_⟩
    have h1 : (Nat.fermatNumber m - 1) ^ 2 + 1 = Nat.fermatNumber (m + 1) :=
      (Nat.fermatNumber_succ m).symm
    have h2 : Nat.fermatNumber m - 1 = 2 ^ 2 ^ m := by
      show 2 ^ 2 ^ m + 1 - 1 = 2 ^ 2 ^ m
      exact Nat.add_sub_cancel _ 1
    have h3 : Nat.fermatNumber (m + 1) = 2 ^ 2 ^ (m + 1) + 1 := rfl
    rw [h1, h2, h3]
    exact OMA.Aux.pow_two_pow_add_one_dvd m
```
