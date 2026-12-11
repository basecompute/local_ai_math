# 036 · A217214: G.f.: (P-Q*(sqrt(1-4*x)))/(x*(1-4*x)^3) where P=(1-4*x)^3*(1-x-x^2), Q=1-11*x+39*x^2-40*x^3-22*x^4.

- **Problem id:** `oeis-a217214` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A217214
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a217214 (open at launch; first solved there 2026-11-28; reference proof 21 lines)
- **Exactly what the model saw:** [`problems/medium/036-oeis-a217214/`](../../../problems/medium/036-oeis-a217214/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture D-finite with recurrence: -(n+1)*(423*n-1718)*a(n) +(-423*n^2+4779*n+1718)*a(n-1) +(17801*n^2-84527*n+75390)*a(n-2) -2*(9341*n-20828)*(2*n-7)*a(n-3)=0.

## Lean target

`OMA.S_oeis_a217214.main` in `OMAStatements.S_oeis_a217214`:

```lean
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X →
    coeff 0 S = 1 →
    X * (1 - 4 * X) ^ 3 * G =
      (1 - 4 * X) ^ 3 * (1 - X - X ^ 2) - (1 - 11 * X + 39 * X ^ 2 - 40 * X ^ 3 - 22 * X ^ 4) * S →
    ∀ n : ℕ, 5 ≤ n →
      (1718 + 1295 * (n : ℚ) - 423 * (n : ℚ) ^ 2) * coeff n G + (1718 + 4779 * (n : ℚ) - 423 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (75390 - 84527 * (n : ℚ) + 17801 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-291592 + 214086 * (n : ℚ) - 37364 * (n : ℚ) ^ 2) * coeff (n - 3) G = 0
```

## Outcome

**Solved** on attempt 1 of 3 (171,491 output tokens, proof).

Totals over all attempts: 1 attempt(s), 171,491 output tokens, 8,738,249 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 171,491 | 253,158 | 8,738,249 | 75 | 83 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a217214
import Mathlib

open PowerSeries

namespace OMA.Aux

theorem deriv_T : d⁄dX ℚ (1 - 4 * X : ℚ⟦X⟧) = -4 := by
  rw [(d⁄dX ℚ).map_sub, (d⁄dX ℚ).leibniz]
  rw [show d⁄dX ℚ (1 : ℚ⟦X⟧) = (0 : ℚ⟦X⟧) from derivative_one,
    show d⁄dX ℚ (4 : ℚ⟦X⟧) = d⁄dX ℚ (C (4 : ℚ)) from rfl, derivative_C,
    show d⁄dX ℚ (X : ℚ⟦X⟧) = (1 : ℚ⟦X⟧) from derivative_X]
  show (0 : ℚ⟦X⟧) - (4 • 1 + X • 0) = -4
  rw [smul_zero, add_zero, smul_eq_mul, mul_one, zero_sub]

lemma coeff_X_mul' (f : ℚ⟦X⟧) (d : ℕ) : coeff d (X * f) = ite (1 ≤ d) (coeff (d - 1) f) 0 := by
  convert coeff_X_pow_mul' f 1 d using 1
  rw [pow_one]

theorem poly_coeff (m : ℕ) (hm : 3 ≤ m) : coeff m (1 - X - X ^ 2 : ℚ⟦X⟧) = 0 := by
  rw [map_sub, map_sub, coeff_one, coeff_X_pow, coeff_X]
  have h1 : m ≠ 0 := by omega
  have h2 : ¬(m = 1) := by omega
  have h3 : ¬(m = 2) := by omega
  rw [if_neg h1, if_neg h2, if_neg h3]
  simp

theorem hg3 (G W : ℚ⟦X⟧) (Qs : ℚ⟦X⟧)
    (hQW : Qs * W = W - 11 * (X * W) + 39 * (X ^ 2 * W) - 40 * (X ^ 3 * W) - 22 * (X ^ 4 * W))
    (hXG : X * G = (1 - X - X ^ 2) - Qs * W) (k : ℕ) (hk : 3 ≤ k) :
    coeff k G = -(coeff (k + 1) W - 11 * coeff k W + 39 * coeff (k - 1) W - 40 * coeff (k - 2) W - 22 * coeff (k - 3) W) := by
  have hQWc : Qs * W = W - C (11 : ℚ) * (X * W) + C (39 : ℚ) * (X ^ 2 * W) - C (40 : ℚ) * (X ^ 3 * W) - C (22 : ℚ) * (X ^ 4 * W) := by
    rw [hQW]
    simp only [show (11 : ℚ⟦X⟧) = C (11 : ℚ) from rfl, show (39 : ℚ⟦X⟧) = C (39 : ℚ) from rfl,
      show (40 : ℚ⟦X⟧) = C (40 : ℚ) from rfl, show (22 : ℚ⟦X⟧) = C (22 : ℚ) from rfl]
  have h1 : coeff k G = coeff (k + 1) (X * G) := by
    rw [coeff_X_mul', if_pos (by omega : 1 ≤ k + 1)]
    rfl
  rw [h1, hXG, map_sub, poly_coeff (k + 1) (by omega : 3 ≤ k + 1), hQWc]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_mul', coeff_X_pow_mul']
  rw [if_pos (by omega : (1 : ℕ) ≤ k + 1), if_pos (by omega : (2 : ℕ) ≤ k + 1),
    if_pos (by omega : (3 : ℕ) ≤ k + 1), if_pos (by omega : (4 : ℕ) ≤ k + 1)]
  have hc1 : (k + 1) - 1 = k := by omega
  have hc2 : (k + 1) - 2 = k - 1 := by omega
  have hc3 : (k + 1) - 3 = k - 2 := by omega
  have hc4 : (k + 1) - 4 = k - 3 := by omega
  rw [hc1, hc2, hc3, hc4]
  ring

theorem hg2 (G W : ℚ⟦X⟧) (Qs : ℚ⟦X⟧)
    (hQW : Qs * W = W - 11 * (X * W) + 39 * (X ^ 2 * W) - 40 * (X ^ 3 * W) - 22 * (X ^ 4 * W))
    (hXG : X * G = (1 - X - X ^ 2) - Qs * W) :
    coeff 2 G = -(coeff 3 W - 11 * coeff 2 W + 39 * coeff 1 W - 40 * coeff 0 W) := by
  have hQWc : Qs * W = W - C (11 : ℚ) * (X * W) + C (39 : ℚ) * (X ^ 2 * W) - C (40 : ℚ) * (X ^ 3 * W) - C (22 : ℚ) * (X ^ 4 * W) := by
    rw [hQW]
    simp only [show (11 : ℚ⟦X⟧) = C (11 : ℚ) from rfl, show (39 : ℚ⟦X⟧) = C (39 : ℚ) from rfl,
      show (40 : ℚ⟦X⟧) = C (40 : ℚ) from rfl, show (22 : ℚ⟦X⟧) = C (22 : ℚ) from rfl]
  have h1 : coeff 2 G = coeff 3 (X * G) := by
    rw [coeff_X_mul', if_pos (by omega : 1 ≤ (3 : ℕ))]
  rw [h1, hXG, map_sub, poly_coeff 3 (by omega : 3 ≤ (3 : ℕ)), hQWc]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_mul', coeff_X_pow_mul']
  rw [if_pos (show (1 : ℕ) ≤ 3 by norm_num), if_pos (show (2 : ℕ) ≤ 3 by norm_num),
    if_pos (show (3 : ℕ) ≤ 3 by norm_num), if_neg (show ¬((4 : ℕ) ≤ 3) by norm_num)]
  norm_num

theorem aux (S G : ℚ⟦X⟧) (hS2 : S ^ 2 = 1 - 4 * X)
    (hG : X * (1 - 4 * X) ^ 3 * G =
      (1 - 4 * X) ^ 3 * (1 - X - X ^ 2) - (1 - 11 * X + 39 * X ^ 2 - 40 * X ^ 3 - 22 * X ^ 4) * S)
    (n : ℕ) (hn : 5 ≤ n) :
    (1718 + 1295 * (n : ℚ) - 423 * (n : ℚ) ^ 2) * coeff n G + (1718 + 4779 * (n : ℚ) - 423 * (n : ℚ) ^ 2) * coeff (n - 1) G +
      (75390 - 84527 * (n : ℚ) + 17801 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-291592 + 214086 * (n : ℚ) - 37364 * (n : ℚ) ^ 2) * coeff (n - 3) G = 0 := by
  set T : ℚ⟦X⟧ := 1 - 4 * X
  set U : ℚ⟦X⟧ := T ^ 3
  set Qs : ℚ⟦X⟧ := 1 - 11 * X + 39 * X ^ 2 - 40 * X ^ 3 - 22 * X ^ 4
  have hcT : constantCoeff T = (1 : ℚ) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [T]
  have hcU : constantCoeff U = (1 : ℚ) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [U, hcT]
  have hUU : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U (by rw [hcU]; norm_num)
  have hUi : U⁻¹ * U = 1 := PowerSeries.inv_mul_cancel U (by rw [hcU]; norm_num)
  have hU0 : U ≠ 0 := by
    intro hh
    have := congrArg (coeff 0) hh
    rw [coeff_zero_eq_constantCoeff_apply, hcU] at this
    norm_num at this
  set W := S * U⁻¹
  have hWU : W * U = S := by
    show S * U⁻¹ * U = S
    rw [mul_assoc, hUi, mul_one]
  have hdT : d⁄dX ℚ T = -4 := deriv_T
  have hdU : d⁄dX ℚ U = -12 * T ^ 2 := by
    show d⁄dX ℚ (T ^ 3) = -12 * T ^ 2
    rw [derivative_pow, hdT]
    norm_num
    ring
  have h2 : (2 : ℚ⟦X⟧) * S * d⁄dX ℚ S = -4 := by
    have hcongr : d⁄dX ℚ (S ^ 2) = d⁄dX ℚ T := congrArg (d⁄dX ℚ) hS2
    rw [derivative_pow, hdT] at hcongr
    norm_num at hcongr
    exact hcongr
  have hSD : S * d⁄dX ℚ S = -2 := by
    have h2' : (2 : ℚ⟦X⟧) * (S * d⁄dX ℚ S) = (2 : ℚ⟦X⟧) * (-2) := by
      rw [← mul_assoc, h2]
      norm_num
    have h20 : (2 : ℚ⟦X⟧) ≠ 0 := by
      intro hh
      have := congrArg (coeff 0) hh
      rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from rfl, coeff_C] at this
      norm_num at this
    exact mul_left_cancel₀ h20 h2'
  have hTSD : T * d⁄dX ℚ S = -2 * S := by
    calc T * d⁄dX ℚ S = S ^ 2 * d⁄dX ℚ S := by rw [hS2]
      _ = S * (S * d⁄dX ℚ S) := by ring
      _ = S * (-2) := by rw [hSD]
      _ = -2 * S := by ring
  have hA : U * d⁄dX ℚ W = d⁄dX ℚ S + 12 * W * T ^ 2 := by
    have h0 : d⁄dX ℚ (W * U) = d⁄dX ℚ S := congrArg (d⁄dX ℚ) hWU
    rw [(d⁄dX ℚ).leibniz, hdU] at h0
    simp only [smul_eq_mul] at h0
    linear_combination (norm := ring) h0
  have hB : U * T * d⁄dX ℚ W = 10 * S := by
    calc U * T * d⁄dX ℚ W = T * (U * d⁄dX ℚ W) := by ring
      _ = T * (d⁄dX ℚ S + 12 * W * T ^ 2) := by rw [hA]
      _ = T * d⁄dX ℚ S + 12 * W * T ^ 3 := by ring
      _ = -2 * S + 12 * (W * T ^ 3) := by rw [hTSD]; ring
      _ = -2 * S + 12 * S := by rw [show W * T ^ 3 = S from hWU]
      _ = 10 * S := by ring
  have hWODE : T * d⁄dX ℚ W = 10 * W := by
    apply mul_left_cancel₀ hU0
    calc U * (T * d⁄dX ℚ W) = U * T * d⁄dX ℚ W := by ring
      _ = 10 * S := hB
      _ = 10 * (W * U) := by rw [hWU]
      _ = U * (10 * W) := by ring
  have hwrec (m : ℕ) : ((m : ℚ) + 1) * coeff (m + 1) W = (4 * (m : ℚ) + 10) * coeff m W := by
    have hm : coeff m (T * d⁄dX ℚ W) = coeff m (10 * W) := congrArg (coeff m) hWODE
    have hexp : T * d⁄dX ℚ W = d⁄dX ℚ W - 4 * (X * d⁄dX ℚ W) := by
      rw [show T = 1 - 4 * X from rfl]
      ring
    rw [hexp, map_sub] at hm
    rw [show coeff m (4 * (X * d⁄dX ℚ W)) = (4 : ℚ) * coeff m (X * d⁄dX ℚ W) from by
          rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from rfl, coeff_C_mul],
        show coeff m (10 * W) = (10 : ℚ) * coeff m W from by
          rw [show (10 : ℚ⟦X⟧) = C (10 : ℚ) from rfl, coeff_C_mul],
        coeff_derivative, coeff_X_mul', coeff_derivative] at hm
    rcases m with _|m
    · norm_num at hm ⊢
      simpa using hm
    · have h1 : (1 : ℕ) ≤ m + 1 := by omega
      rw [if_pos h1, Nat.add_sub_cancel] at hm
      simp only [Nat.cast_add, Nat.cast_one] at hm ⊢
      linear_combination (norm := ring) hm
  -- express X * G in terms of W
  have hXG : X * G = (1 - X - X ^ 2) - Qs * W := by
    have h1 := hG
    apply_fun (· * U⁻¹) at h1
    have hl : X * U * G * U⁻¹ = X * G := by
      calc X * U * G * U⁻¹ = X * G * (U * U⁻¹) := by ring
        _ = X * G := by rw [hUU, mul_one]
    have hr : (U * (1 - X - X ^ 2) - Qs * S) * U⁻¹ = (1 - X - X ^ 2) - Qs * W := by
      calc (U * (1 - X - X ^ 2) - Qs * S) * U⁻¹ = U * (1 - X - X ^ 2) * U⁻¹ - Qs * S * U⁻¹ := by ring
        _ = (1 - X - X ^ 2) - Qs * W := by
          rw [show U * (1 - X - X ^ 2) * U⁻¹ = (1 - X - X ^ 2) * (U * U⁻¹) by ring, hUU, mul_one,
            show W = S * U⁻¹ from rfl]
          ring
    rw [hl, hr] at h1
    exact h1
  have hQW : Qs * W = W - 11 * (X * W) + 39 * (X ^ 2 * W) - 40 * (X ^ 3 * W) - 22 * (X ^ 4 * W) := by
    show (1 - 11 * X + 39 * X ^ 2 - 40 * X ^ 3 - 22 * X ^ 4) * W = _
    ring
  by_cases hn5 : n = 5
  · subst hn5
    have e1 := hg3 G W Qs hQW hXG 5 (by norm_num)
    have e2 := hg3 G W Qs hQW hXG 4 (by norm_num)
    have e3 := hg3 G W Qs hQW hXG 3 (by norm_num)
    have e4 := hg2 G W Qs hQW hXG
    norm_num at e1 e2 e3
    rw [← coeff_zero_eq_constantCoeff_apply] at e3
    have hw1 : coeff 1 W = 10 * coeff 0 W := by
      have h := hwrec 0
      norm_num at h ⊢
      exact h
    have hw2 : coeff 2 W = 70 * coeff 0 W := by
      have h := hwrec 1
      rw [hw1] at h
      norm_num at h ⊢
      linarith
    have hw3 : coeff 3 W = 420 * coeff 0 W := by
      have h := hwrec 2
      rw [hw2] at h
      norm_num at h ⊢
      linarith
    have hw4 : coeff 4 W = 2310 * coeff 0 W := by
      have h := hwrec 3
      rw [hw3] at h
      norm_num at h ⊢
      linarith
    have hw5 : coeff 5 W = 12012 * coeff 0 W := by
      have h := hwrec 4
      rw [hw4] at h
      norm_num at h ⊢
      linarith
    have hw6 : coeff 6 W = 60060 * coeff 0 W := by
      have h := hwrec 5
      rw [hw5] at h
      norm_num at h ⊢
      linarith
    norm_num
    rw [e1, e2, e3, e4, hw6, hw5, hw4, hw3, hw2, hw1]
    ring
  · have hn6 : 6 ≤ n := by omega
    have e1 := hg3 G W Qs hQW hXG n (by omega)
    have e2 := hg3 G W Qs hQW hXG (n - 1) (by omega)
    rw [show (n - 1) + 1 = n from by omega, show n - 1 - 1 = n - 2 from by omega,
      show n - 1 - 2 = n - 3 from by omega, show n - 1 - 3 = n - 4 from by omega] at e2
    have e3 := hg3 G W Qs hQW hXG (n - 2) (by omega)
    rw [show (n - 2) + 1 = n - 1 from by omega, show n - 2 - 1 = n - 3 from by omega,
      show n - 2 - 2 = n - 4 from by omega, show n - 2 - 3 = n - 5 from by omega] at e3
    have e4 := hg3 G W Qs hQW hXG (n - 3) (by omega)
    rw [show (n - 3) + 1 = n - 2 from by omega, show n - 3 - 1 = n - 4 from by omega,
      show n - 3 - 2 = n - 5 from by omega, show n - 3 - 3 = n - 6 from by omega] at e4
    have hwstep (m : ℕ) : coeff (m + 1) W = ((4 * (m : ℚ) + 10) / ((m : ℚ) + 1)) * coeff m W := by
      have h := hwrec m
      have h0 : ((m : ℚ) + 1) ≠ 0 := by positivity
      apply_fun (fun x : ℚ => ((m : ℚ) + 1)⁻¹ * x) at h
      rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul] at h
      refine Eq.trans h ?_
      rw [div_eq_mul_inv]
      ring
    have hr1 : coeff (n - 5) W = ((4 * ((n : ℚ) - 6) + 10) / ((n : ℚ) - 6 + 1)) * coeff (n - 6) W := by
      have h := hwstep (n - 6)
      rw [show (n - 6) + 1 = n - 5 from by omega,
        Nat.cast_sub (show (6 : ℕ) ≤ n from hn6)] at h
      exact h
    have hr2 : coeff (n - 4) W = ((4 * ((n : ℚ) - 5) + 10) / ((n : ℚ) - 5 + 1)) * coeff (n - 5) W := by
      have h := hwstep (n - 5)
      rw [show (n - 5) + 1 = n - 4 from by omega,
        Nat.cast_sub (show (5 : ℕ) ≤ n from by omega)] at h
      exact h
    have hr3 : coeff (n - 3) W = ((4 * ((n : ℚ) - 4) + 10) / ((n : ℚ) - 4 + 1)) * coeff (n - 4) W := by
      have h := hwstep (n - 4)
      rw [show (n - 4) + 1 = n - 3 from by omega,
        Nat.cast_sub (show (4 : ℕ) ≤ n from by omega)] at h
      exact h
    have hr4 : coeff (n - 2) W = ((4 * ((n : ℚ) - 3) + 10) / ((n : ℚ) - 3 + 1)) * coeff (n - 3) W := by
      have h := hwstep (n - 3)
      rw [show (n - 3) + 1 = n - 2 from by omega,
        Nat.cast_sub (show (3 : ℕ) ≤ n from by omega)] at h
      exact h
    have hr5 : coeff (n - 1) W = ((4 * ((n : ℚ) - 2) + 10) / ((n : ℚ) - 2 + 1)) * coeff (n - 2) W := by
      have h := hwstep (n - 2)
      rw [show (n - 2) + 1 = n - 1 from by omega,
        Nat.cast_sub (show (2 : ℕ) ≤ n from by omega)] at h
      exact h
    have hr6 : coeff n W = ((4 * ((n : ℚ) - 1) + 10) / ((n : ℚ) - 1 + 1)) * coeff (n - 1) W := by
      have h := hwstep (n - 1)
      rw [show (n - 1) + 1 = n from by omega,
        Nat.cast_sub (show (1 : ℕ) ≤ n from by omega)] at h
      exact h
    have hr7 : coeff (n + 1) W = ((4 * (n : ℚ) + 10) / ((n : ℚ) + 1)) * coeff n W := hwstep n
    rw [e1, e2, e3, e4, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
    have hq6 : (6 : ℚ) ≤ n := by exact_mod_cast hn6
    have hd1 : (n : ℚ) - 6 + 1 ≠ 0 := by linarith
    have hd2 : (n : ℚ) - 5 + 1 ≠ 0 := by linarith
    have hd3 : (n : ℚ) - 4 + 1 ≠ 0 := by linarith
    have hd4 : (n : ℚ) - 3 + 1 ≠ 0 := by linarith
    have hd5 : (n : ℚ) - 2 + 1 ≠ 0 := by linarith
    have hd6 : (n : ℚ) - 1 + 1 ≠ 0 := by linarith
    have hd7 : (n : ℚ) + 1 ≠ 0 := by linarith
    field_simp
    ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a217214.main := by
  intro S G hS2 hS0 hG n hn
  exact OMA.Aux.aux S G hS2 hG n hn
```
