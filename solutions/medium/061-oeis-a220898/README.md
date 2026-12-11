# 061 · A220898: Number of primitive maps on n edges.

- **Problem id:** `oeis-a220898` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A220898
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a220898 (open at launch; first solved there 2026-11-28; reference proof 65 lines)
- **Exactly what the model saw:** [`problems/medium/061-oeis-a220898/`](../../../problems/medium/061-oeis-a220898/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: 2*(n+1)*(2*n+1)*a(n) +(-15*n^2+19*n-8)*a(n-1) -2*(21*n-22)*(n-2)*a(n-2) -23*(n-2)*(n-3)*a(n-3)=0.

## Lean target

`OMA.S_oeis_a220898.main` in `OMAStatements.S_oeis_a220898`:

```lean
theorem main : ∀ T G : ℚ⟦X⟧, (1 + X) * T = (1 + X) + X * T ^ 3 →
    G = T * (3 - T) →
    coeff 0 G = 2 →
    ∀ n : ℕ, 3 ≤ n →
      (2 + 6 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * coeff n G + (-8 + 19 * (n : ℚ) - 15 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (-88 + 128 * (n : ℚ) - 42 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-138 + 115 * (n : ℚ) - 23 * (n : ℚ) ^ 2) * coeff (n - 3) G = 0
```

## Outcome

**Solved** on attempt 2 of 3 (192,200 output tokens, proof).

Totals over all attempts: 2 attempt(s), 375,397 output tokens, 21,084,056 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | gave_up | 183,197 | 245,117 | 8,611,098 | 83 | 84 | 0 |
| 2 | solved | 192,200 | 283,574 | 12,472,958 | 85 | 90 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a220898
import Mathlib

open PowerSeries

namespace OMA.Aux

private lemma coeff_Xpow_mul (k n : ℕ) (f : ℚ⟦X⟧) (h : k ≤ n) :
    coeff n (X ^ k * f) = coeff (n - k) f := by
  rw [mul_comm, ← Nat.sub_add_cancel h, PowerSeries.coeff_mul_X_pow, Nat.sub_add_cancel h]

private lemma coeff_der2 (f : ℚ⟦X⟧) (m : ℕ) :
    coeff m (derivative ℚ (derivative ℚ f)) = ((m : ℚ) + 1) * ((m : ℚ) + 2) * coeff (m + 2) f := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  simp only [Nat.cast_add, Nat.cast_one, add_mul, mul_add]
  ring

private lemma coeff_der1 (f : ℚ⟦X⟧) (m : ℕ) :
    coeff m (derivative ℚ f) = ((m : ℚ) + 1) * coeff (m + 1) f := by
  rw [PowerSeries.coeff_derivative]; ring

private noncomputable def bigS (T : ℚ⟦X⟧) : ℚ⟦X⟧ := 0 - 4 + 6 * T + 14 * X - 2 * T ^ 2 - 44 * X * T - 74 * X ^ 2 + 54 * X * T ^ 2 + 68 * X ^ 2 * T - 300 * X ^ 3 - 24 * X * T ^ 3 - 30 * X ^ 2 * T ^ 2 + 508 * X ^ 3 * T - 256 * X ^ 4 - 2 * X * T ^ 4 + 122 * X ^ 2 * T ^ 3 - 70 * X ^ 3 * T ^ 2 + 100 * X ^ 4 * T - 2 * X ^ 5 - 136 * X ^ 2 * T ^ 4 - 250 * X ^ 3 * T ^ 3 + 1188 * X ^ 4 * T ^ 2 - 796 * X ^ 5 * T + 46 * X ^ 6 + 54 * X ^ 2 * T ^ 5 + 172 * X ^ 3 * T ^ 4 - 1560 * X ^ 4 * T ^ 3 + 2184 * X ^ 5 * T ^ 2 - 506 * X ^ 6 * T + 10 * X ^ 2 * T ^ 6 - 282 * X ^ 3 * T ^ 5 - 38 * X ^ 4 * T ^ 4 - 1762 * X ^ 5 * T ^ 3 + 1012 * X ^ 6 * T ^ 2 + 160 * X ^ 3 * T ^ 6 + 864 * X ^ 4 * T ^ 5 - 1126 * X ^ 5 * T ^ 4 - 598 * X ^ 6 * T ^ 3 - 36 * X ^ 3 * T ^ 7 - 210 * X ^ 4 * T ^ 6 + 2304 * X ^ 5 * T ^ 5 - 782 * X ^ 6 * T ^ 4 - 6 * X ^ 3 * T ^ 8 + 162 * X ^ 4 * T ^ 7 - 590 * X ^ 5 * T ^ 6 + 1104 * X ^ 6 * T ^ 5 - 90 * X ^ 4 * T ^ 8 - 702 * X ^ 5 * T ^ 7 - 230 * X ^ 6 * T ^ 6 + 216 * X ^ 5 * T ^ 8 - 414 * X ^ 6 * T ^ 7 + 138 * X ^ 6 * T ^ 8

private noncomputable def bigQ (T : ℚ⟦X⟧) : ℚ⟦X⟧ := 0 - 4 + 2 * T + 18 * X - 32 * X * T - 92 * X ^ 2 + 24 * X * T ^ 2 + 26 * X ^ 2 * T - 208 * X ^ 3 + 4 * X * T ^ 3 - 60 * X ^ 2 * T ^ 2 + 182 * X ^ 3 * T - 48 * X ^ 4 + 64 * X ^ 2 * T ^ 3 + 198 * X ^ 3 * T ^ 2 - 338 * X ^ 4 * T + 46 * X ^ 5 - 36 * X ^ 2 * T ^ 4 - 84 * X ^ 3 * T ^ 3 + 834 * X ^ 4 * T ^ 2 - 460 * X ^ 5 * T - 6 * X ^ 2 * T ^ 5 + 162 * X ^ 3 * T ^ 4 - 236 * X ^ 4 * T ^ 3 + 552 * X ^ 5 * T ^ 2 - 90 * X ^ 3 * T ^ 5 - 702 * X ^ 4 * T ^ 4 - 92 * X ^ 5 * T ^ 3 + 216 * X ^ 4 * T ^ 5 - 414 * X ^ 5 * T ^ 4 + 138 * X ^ 5 * T ^ 5

set_option maxHeartbeats 1000000 in
private theorem bigS_eq {T : ℚ⟦X⟧} :
    bigS T = bigQ T * (X * T ^ 3 - (1 + X) * (T - 1)) := by
  unfold bigS bigQ
  ring

set_option maxHeartbeats 1000000 in
theorem ode {T G : ℚ⟦X⟧} (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) :
    (4 * X ^ 2 - 15 * X ^ 3 - 42 * X ^ 4 - 23 * X ^ 5) * derivative ℚ (derivative ℚ G) + (10 * X - 26 * X ^ 2 - 82 * X ^ 3 - 46 * X ^ 4) * derivative ℚ G + (2 - 4 * X) * G = (4 + 4 * X) := by
  have hGe : G = 3 * T - T ^ 2 := by
    rw [hG]
    ring
  have hFc : X * T ^ 3 - (1 + X) * (T - 1) = 0 := by
    have hz : X * T ^ 3 = (1 + X) * T - (1 + X) := by
      rw [hT]
      ring
    rw [hz]
    ring
  have hSigma : bigS T = 0 := by
    rw [bigS_eq, hFc]
    exact mul_zero _
  have d3 : derivative ℚ (3 : ℚ⟦X⟧) = 0 := by
    show (derivative ℚ) ((3 : ℕ) : ℚ⟦X⟧) = 0
    exact (derivative ℚ).map_natCast 3
  have d2 : derivative ℚ (2 : ℚ⟦X⟧) = 0 := by
    show (derivative ℚ) ((2 : ℕ) : ℚ⟦X⟧) = 0
    exact (derivative ℚ).map_natCast 2
  have hd0 : T + (1 + X) * derivative ℚ T = 1 + T ^ 3 + 3 * X * T ^ 2 * derivative ℚ T := by
    have h := congrArg (derivative ℚ) hT
    simp only [Derivation.map_add, Derivation.map_sub, Derivation.leibniz, Derivation.map_one_eq_zero,
      Derivation.map_natCast, derivative_X, derivative_pow, add_mul, mul_add, one_mul, mul_one,
      smul_eq_mul, pow_succ, sub_mul, mul_sub, mul_assoc, d2, d3] at h
    simp at h
    ring_nf at h ⊢
    exact h
  have h1s : (1 + X - 3 * X * T ^ 2) * derivative ℚ T - (1 + T ^ 3 - T) = 0 := by
    have key : (1 + X - 3 * X * T ^ 2) * derivative ℚ T - (1 + T ^ 3 - T) = T + (1 + X) * derivative ℚ T - (1 + T ^ 3 + 3 * X * T ^ 2 * derivative ℚ T) := by ring
    rw [key, hd0]
    exact sub_self _
  have h1eq : (1 + X - 3 * X * T ^ 2) * derivative ℚ T = (1 + T ^ 3 - T) := sub_eq_zero.mp h1s
  have hd2 : (1 - 3 * T ^ 2 - 6 * X * T * derivative ℚ T) * derivative ℚ T + (1 + X - 3 * X * T ^ 2) * derivative ℚ (derivative ℚ T) = (3 * T ^ 2 - 1) * derivative ℚ T := by
    have h := congrArg (derivative ℚ) h1eq
    simp only [Derivation.map_add, Derivation.map_sub, Derivation.leibniz, Derivation.map_one_eq_zero,
      Derivation.map_natCast, derivative_X, derivative_pow, add_mul, mul_add, one_mul, mul_one,
      smul_eq_mul, pow_succ, sub_mul, mul_sub, mul_assoc, d2, d3] at h
    simp at h
    ring_nf at h ⊢
    exact h
  have s2 : (1 + X - 3 * X * T ^ 2) * derivative ℚ (derivative ℚ T) - ((6 * T ^ 2 - 2) * derivative ℚ T + 6 * X * T * derivative ℚ T ^ 2) = 0 := by
    have key : (1 + X - 3 * X * T ^ 2) * derivative ℚ (derivative ℚ T) - ((6 * T ^ 2 - 2) * derivative ℚ T + 6 * X * T * derivative ℚ T ^ 2) =
        (1 - 3 * T ^ 2 - 6 * X * T * derivative ℚ T) * derivative ℚ T + (1 + X - 3 * X * T ^ 2) * derivative ℚ (derivative ℚ T) - (3 * T ^ 2 - 1) * derivative ℚ T := by ring
    rw [key, hd2]
    exact sub_self _
  have hG1e : derivative ℚ G = (3 - 2 * T) * derivative ℚ T := by
    have h := congrArg (derivative ℚ) hGe
    simp only [Derivation.map_add, Derivation.map_sub, Derivation.leibniz, Derivation.map_one_eq_zero,
      Derivation.map_natCast, derivative_X, derivative_pow, add_mul, mul_add, one_mul, mul_one,
      smul_eq_mul, pow_succ, sub_mul, mul_sub, mul_assoc, d2, d3] at h
    simp at h
    ring_nf at h ⊢
    exact h
  have hG1s : derivative ℚ G - (3 - 2 * T) * derivative ℚ T = 0 := sub_eq_zero.mpr hG1e
  have hG2e : derivative ℚ (derivative ℚ G) = (3 - 2 * T) * derivative ℚ (derivative ℚ T) - 2 * derivative ℚ T ^ 2 := by
    have h := congrArg (derivative ℚ) hG1e
    simp only [Derivation.map_add, Derivation.map_sub, Derivation.leibniz, Derivation.map_one_eq_zero,
      Derivation.map_natCast, derivative_X, derivative_pow, add_mul, mul_add, one_mul, mul_one,
      smul_eq_mul, pow_succ, sub_mul, mul_sub, mul_assoc, d2, d3] at h
    simp at h
    ring_nf at h ⊢
    exact h
  have hG2s : derivative ℚ (derivative ℚ G) - ((3 - 2 * T) * derivative ℚ (derivative ℚ T) - 2 * derivative ℚ T ^ 2) = 0 := sub_eq_zero.mpr hG2e
  have h3e : (1 + X - 3 * X * T ^ 2) ^ 3 * derivative ℚ (derivative ℚ T) = ((6 * T ^ 2 - 2) * (1 + T ^ 3 - T) * (1 + X - 3 * X * T ^ 2) + 6 * X * T * (1 + T ^ 3 - T) ^ 2) := by
    apply sub_eq_zero.mp
    have key : (1 + X - 3 * X * T ^ 2) ^ 3 * derivative ℚ (derivative ℚ T) - ((6 * T ^ 2 - 2) * (1 + T ^ 3 - T) * (1 + X - 3 * X * T ^ 2) + 6 * X * T * (1 + T ^ 3 - T) ^ 2) =
        ((6 * T ^ 2 - 2) * (1 + X - 3 * X * T ^ 2) + 6 * X * T * ((1 + X - 3 * X * T ^ 2) * derivative ℚ T + (1 + T ^ 3 - T))) * ((1 + X - 3 * X * T ^ 2) * derivative ℚ T - (1 + T ^ 3 - T)) +
          (1 + X - 3 * X * T ^ 2) ^ 2 * ((1 + X - 3 * X * T ^ 2) * derivative ℚ (derivative ℚ T) - ((6 * T ^ 2 - 2) * derivative ℚ T + 6 * X * T * derivative ℚ T ^ 2)) := by ring
    rw [key, h1s, s2]
    simp
  have s3 : (1 + X - 3 * X * T ^ 2) ^ 3 * derivative ℚ (derivative ℚ T) - ((6 * T ^ 2 - 2) * (1 + T ^ 3 - T) * (1 + X - 3 * X * T ^ 2) + 6 * X * T * (1 + T ^ 3 - T) ^ 2) = 0 := sub_eq_zero.mpr h3e
  have h4e : (1 + X - 3 * X * T ^ 2) ^ 3 * derivative ℚ (derivative ℚ G) = ((3 - 2 * T) * ((6 * T ^ 2 - 2) * (1 + T ^ 3 - T) * (1 + X - 3 * X * T ^ 2) + 6 * X * T * (1 + T ^ 3 - T) ^ 2) - 2 * (1 + X - 3 * X * T ^ 2) * (1 + T ^ 3 - T) ^ 2) := by
    apply sub_eq_zero.mp
    have key : (1 + X - 3 * X * T ^ 2) ^ 3 * derivative ℚ (derivative ℚ G) - ((3 - 2 * T) * ((6 * T ^ 2 - 2) * (1 + T ^ 3 - T) * (1 + X - 3 * X * T ^ 2) + 6 * X * T * (1 + T ^ 3 - T) ^ 2) - 2 * (1 + X - 3 * X * T ^ 2) * (1 + T ^ 3 - T) ^ 2) =
        (1 + X - 3 * X * T ^ 2) ^ 3 * (derivative ℚ (derivative ℚ G) - ((3 - 2 * T) * derivative ℚ (derivative ℚ T) - 2 * derivative ℚ T ^ 2)) +
          (3 - 2 * T) * ((1 + X - 3 * X * T ^ 2) ^ 3 * derivative ℚ (derivative ℚ T) - ((6 * T ^ 2 - 2) * (1 + T ^ 3 - T) * (1 + X - 3 * X * T ^ 2) + 6 * X * T * (1 + T ^ 3 - T) ^ 2)) -
          2 * (1 + X - 3 * X * T ^ 2) * ((1 + X - 3 * X * T ^ 2) * derivative ℚ T - (1 + T ^ 3 - T)) * ((1 + X - 3 * X * T ^ 2) * derivative ℚ T + (1 + T ^ 3 - T)) := by ring
    rw [key, hG2s, s3, h1s]
    simp
  have h5e : (1 + X - 3 * X * T ^ 2) ^ 3 * derivative ℚ G = (3 - 2 * T) * (1 + T ^ 3 - T) * (1 + X - 3 * X * T ^ 2) ^ 2 := by
    apply sub_eq_zero.mp
    have key : (1 + X - 3 * X * T ^ 2) ^ 3 * derivative ℚ G - (3 - 2 * T) * (1 + T ^ 3 - T) * (1 + X - 3 * X * T ^ 2) ^ 2 =
        (1 + X - 3 * X * T ^ 2) ^ 3 * (derivative ℚ G - (3 - 2 * T) * derivative ℚ T) + (3 - 2 * T) * (1 + X - 3 * X * T ^ 2) ^ 2 * ((1 + X - 3 * X * T ^ 2) * derivative ℚ T - (1 + T ^ 3 - T)) := by ring
    rw [key, hG1s, h1s]
    simp
  have hres : (1 + X - 3 * X * T ^ 2) ^ 3 * ((4 * X ^ 2 - 15 * X ^ 3 - 42 * X ^ 4 - 23 * X ^ 5) * derivative ℚ (derivative ℚ G) + (10 * X - 26 * X ^ 2 - 82 * X ^ 3 - 46 * X ^ 4) * derivative ℚ G + (2 - 4 * X) * G - (4 + 4 * X)) = bigS T := by
    have key : (1 + X - 3 * X * T ^ 2) ^ 3 * ((4 * X ^ 2 - 15 * X ^ 3 - 42 * X ^ 4 - 23 * X ^ 5) * derivative ℚ (derivative ℚ G) + (10 * X - 26 * X ^ 2 - 82 * X ^ 3 - 46 * X ^ 4) * derivative ℚ G + (2 - 4 * X) * G - (4 + 4 * X)) =
        (4 * X ^ 2 - 15 * X ^ 3 - 42 * X ^ 4 - 23 * X ^ 5) * ((1 + X - 3 * X * T ^ 2) ^ 3 * derivative ℚ (derivative ℚ G)) + (10 * X - 26 * X ^ 2 - 82 * X ^ 3 - 46 * X ^ 4) * ((1 + X - 3 * X * T ^ 2) ^ 3 * derivative ℚ G) + ((2 - 4 * X) * G - (4 + 4 * X)) * (1 + X - 3 * X * T ^ 2) ^ 3 := by ring
    rw [key, h4e, h5e, hGe]
    unfold bigS
    ring
  have hDne : (1 + X - 3 * X * T ^ 2) ≠ 0 := by
    intro hc
    have h := congrArg (coeff 0) hc
    simp at h
  have hz : (4 * X ^ 2 - 15 * X ^ 3 - 42 * X ^ 4 - 23 * X ^ 5) * derivative ℚ (derivative ℚ G) + (10 * X - 26 * X ^ 2 - 82 * X ^ 3 - 46 * X ^ 4) * derivative ℚ G + (2 - 4 * X) * G - (4 + 4 * X) = 0 := by
    have h0 : (1 + X - 3 * X * T ^ 2) ^ 3 * ((4 * X ^ 2 - 15 * X ^ 3 - 42 * X ^ 4 - 23 * X ^ 5) * derivative ℚ (derivative ℚ G) + (10 * X - 26 * X ^ 2 - 82 * X ^ 3 - 46 * X ^ 4) * derivative ℚ G + (2 - 4 * X) * G - (4 + 4 * X)) = 0 := by
      rw [hres, hSigma]
    rcases mul_eq_zero.mp h0 with hh | hh
    · exact absurd hh (pow_ne_zero 3 hDne)
    · exact hh
  exact sub_eq_zero.mp hz


private lemma coeff_Xpow_gt (k n : ℕ) (f : ℚ⟦X⟧) (h : n < k) : coeff n (X ^ k * f) = 0 := by
  have hd : X ^ k ∣ X ^ k * f := ⟨f, rfl⟩
  rw [PowerSeries.X_pow_dvd_iff] at hd
  exact hd n h

private lemma ee1 (f : ℚ⟦X⟧) (n : ℕ) (hn : 3 ≤ n) :
    coeff n (X ^ 2 * derivative ℚ (derivative ℚ f)) = ((n : ℚ) - 1) * (n : ℚ) * coeff n f := by
  rw [coeff_Xpow_mul 2 n _ (by omega : (2 : ℕ) ≤ n), coeff_der2]
  rw [show n - 2 + 2 = n from Nat.sub_add_cancel (by omega : (2 : ℕ) ≤ n)]
  simp only [Nat.cast_sub (show (2 : ℕ) ≤ n by omega)]
  ring

private lemma ee2 (f : ℚ⟦X⟧) (n : ℕ) (hn : 3 ≤ n) :
    coeff n (X ^ 3 * derivative ℚ (derivative ℚ f)) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * coeff (n - 1) f := by
  rw [coeff_Xpow_mul 3 n _ (by omega : (3 : ℕ) ≤ n), coeff_der2]
  rw [show n - 3 + 2 = n - 1 by omega]
  simp only [Nat.cast_sub (show (3 : ℕ) ≤ n by omega)]
  ring

private lemma ee3 (f : ℚ⟦X⟧) (n : ℕ) (hn : 3 ≤ n) :
    coeff n (X ^ 4 * derivative ℚ (derivative ℚ f)) = ((n : ℚ) - 3) * ((n : ℚ) - 2) * coeff (n - 2) f := by
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [coeff_Xpow_gt 4 n _ h]
    have : n = 3 := by omega
    subst this
    norm_num
  · rw [coeff_Xpow_mul 4 n _ h, coeff_der2]
    rw [show n - 4 + 2 = n - 2 by omega]
    simp only [Nat.cast_sub h]
    ring

private lemma ee4 (f : ℚ⟦X⟧) (n : ℕ) (hn : 3 ≤ n) :
    coeff n (X ^ 5 * derivative ℚ (derivative ℚ f)) = ((n : ℚ) - 4) * ((n : ℚ) - 3) * coeff (n - 3) f := by
  rcases Nat.lt_or_ge n 5 with h | h
  · rw [coeff_Xpow_gt 5 n _ h]
    have : n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl
    · norm_num
    · norm_num
  · rw [coeff_Xpow_mul 5 n _ h, coeff_der2]
    rw [show n - 5 + 2 = n - 3 by omega]
    simp only [Nat.cast_sub h]
    ring

private lemma ee5 (f : ℚ⟦X⟧) (n : ℕ) (hn : 3 ≤ n) :
    coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  rw [← pow_one (X : ℚ⟦X⟧), coeff_Xpow_mul 1 n _ (by omega : (1 : ℕ) ≤ n), coeff_der1]
  rw [show n - 1 + 1 = n by omega]
  simp only [Nat.cast_sub (show (1 : ℕ) ≤ n by omega)]
  ring

private lemma ee6 (f : ℚ⟦X⟧) (n : ℕ) (hn : 3 ≤ n) :
    coeff n (X ^ 2 * derivative ℚ f) = ((n : ℚ) - 1) * coeff (n - 1) f := by
  rw [coeff_Xpow_mul 2 n _ (by omega : (2 : ℕ) ≤ n), coeff_der1]
  rw [show n - 2 + 1 = n - 1 by omega]
  simp only [Nat.cast_sub (show (2 : ℕ) ≤ n by omega)]
  ring

private lemma ee7 (f : ℚ⟦X⟧) (n : ℕ) (hn : 3 ≤ n) :
    coeff n (X ^ 3 * derivative ℚ f) = ((n : ℚ) - 2) * coeff (n - 2) f := by
  rw [coeff_Xpow_mul 3 n _ (by omega : (3 : ℕ) ≤ n), coeff_der1]
  rw [show n - 3 + 1 = n - 2 by omega]
  simp only [Nat.cast_sub (show (3 : ℕ) ≤ n by omega)]
  ring

private lemma ee8 (f : ℚ⟦X⟧) (n : ℕ) (hn : 3 ≤ n) :
    coeff n (X ^ 4 * derivative ℚ f) = ((n : ℚ) - 3) * coeff (n - 3) f := by
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [coeff_Xpow_gt 4 n _ h]
    have : n = 3 := by omega
    subst this
    norm_num
  · rw [coeff_Xpow_mul 4 n _ h, coeff_der1]
    rw [show n - 4 + 1 = n - 3 by omega]
    simp only [Nat.cast_sub h]
    ring

private lemma ee10 (f : ℚ⟦X⟧) (n : ℕ) (hn : 3 ≤ n) : coeff n (X * f) = coeff (n - 1) f := by
  rw [← pow_one (X : ℚ⟦X⟧)]
  exact coeff_Xpow_mul 1 n f (by omega : (1 : ℕ) ≤ n)

theorem recurrence {T G : ℚ⟦X⟧} (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T))
    (n : ℕ) (hn : 3 ≤ n) : (2 + 6 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * coeff n G + (-8 + 19 * (n : ℚ) - 15 * (n : ℚ) ^ 2) * coeff (n - 1) G + (-88 + 128 * (n : ℚ) - 42 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-138 + 115 * (n : ℚ) - 23 * (n : ℚ) ^ 2) * coeff (n - 3) G = 0 := by
  have hode := ode hT hG
  have hexp : coeff n ((4 * X ^ 2 - 15 * X ^ 3 - 42 * X ^ 4 - 23 * X ^ 5) * derivative ℚ (derivative ℚ G) + (10 * X - 26 * X ^ 2 - 82 * X ^ 3 - 46 * X ^ 4) * derivative ℚ G + (2 - 4 * X) * G) = (2 + 6 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * coeff n G + (-8 + 19 * (n : ℚ) - 15 * (n : ℚ) ^ 2) * coeff (n - 1) G + (-88 + 128 * (n : ℚ) - 42 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-138 + 115 * (n : ℚ) - 23 * (n : ℚ) ^ 2) * coeff (n - 3) G := by
    simp only [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from rfl, show (15 : ℚ⟦X⟧) = C (15 : ℚ) from rfl,
      show (42 : ℚ⟦X⟧) = C (42 : ℚ) from rfl, show (23 : ℚ⟦X⟧) = C (23 : ℚ) from rfl,
      show (10 : ℚ⟦X⟧) = C (10 : ℚ) from rfl, show (26 : ℚ⟦X⟧) = C (26 : ℚ) from rfl,
      show (82 : ℚ⟦X⟧) = C (82 : ℚ) from rfl, show (46 : ℚ⟦X⟧) = C (46 : ℚ) from rfl,
      show (2 : ℚ⟦X⟧) = C (2 : ℚ) from rfl]
    simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, one_mul, mul_one,
      ee1 G n hn, ee2 G n hn, ee3 G n hn, ee4 G n hn, ee5 G n hn, ee6 G n hn, ee7 G n hn,
      ee8 G n hn, ee10 G n hn]
    ring
  have hp : coeff n ((4 : ℚ⟦X⟧) + 4 * X) = 0 := by
    show coeff n (C (4 : ℚ) + C (4 : ℚ) * X) = 0
    rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rw [if_neg (show ¬ (n = 0) by omega), if_neg (show ¬ (n = 1) by omega)]
    norm_num
  have h := congrArg (coeff n) hode
  rw [hexp, hp] at h
  exact h

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a220898.main := by
  intro T G hT hG hG0 n hn
  exact OMA.Aux.recurrence hT hG n hn
```
