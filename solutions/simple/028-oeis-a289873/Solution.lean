import OMAStatements.S_oeis_a289873
import Mathlib

open BigOperators PowerSeries

namespace OMA

lemma ca (φ ψ : PowerSeries ℚ) (n : ℕ) : coeff n (φ + ψ) = coeff n φ + coeff n ψ := rfl
lemma cs (φ ψ : PowerSeries ℚ) (n : ℕ) : coeff n (φ - ψ) = coeff n φ - coeff n ψ := rfl
lemma c2 (φ : PowerSeries ℚ) (n : ℕ) :
    coeff n ((2 : PowerSeries ℚ) * φ) = (2 : ℚ) * coeff n φ := by
  show coeff n (C (2 : ℚ) * φ) = (2 : ℚ) * coeff n φ
  rw [coeff_C_mul]
lemma c4 (φ : PowerSeries ℚ) (n : ℕ) :
    coeff n ((4 : PowerSeries ℚ) * φ) = (4 : ℚ) * coeff n φ := by
  show coeff n (C (4 : ℚ) * φ) = (4 : ℚ) * coeff n φ
  rw [coeff_C_mul]
lemma haa (n : ℕ) :
    S_oeis_a289873.a n = ((n : ℚ) ^ 2 - (((n % 6 : ℕ) : ℚ) - 3) ^ 2) / 3 := rfl

lemma haux (m : ℕ) (h : 6 ≤ m) :
    S_oeis_a289873.a m - S_oeis_a289873.a (m - 6) = 4 * (m : ℚ) - 12 := by
  have hmod : (m - 6) % 6 = m % 6 := by omega
  rw [haa, haa, Nat.cast_sub h]
  rw [show (((m - 6 : ℕ) % 6 : ℕ) : ℚ) = ((m % 6 : ℕ) : ℚ) by rw [hmod]]
  field_simp
  ring

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a289873.main := by
  set A : PowerSeries ℚ :=
    mk (fun n => if n < 2 then (0 : ℚ) else OMA.S_oeis_a289873.a n) with hAdef
  set D : PowerSeries ℚ :=
    (1 - X) ^ 3 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2) with hDdef
  set N : PowerSeries ℚ :=
    X ^ 2 * (1 + X - X ^ 2) * (1 + X ^ 2 - X ^ 3 + 2 * X ^ 4 + X ^ 5) with hNdef
  show A * D = N
  have hD2 : D = 1 - 2 * X ^ 1 + X ^ 2 - X ^ 6 + 2 * X ^ 7 - X ^ 8 := by
    rw [hDdef]
    ring
  have hN2 : N = X ^ 2 + X ^ 3 + 4 * X ^ 7 - X ^ 8 - X ^ 9 := by
    rw [hNdef]
    ring
  have hprod : A * D = A - 2 * (A * X ^ 1) + A * X ^ 2 - A * X ^ 6 + 2 * (A * X ^ 7) - A * X ^ 8 := by
    rw [hD2]
    ring
  have hcA (m : ℕ) : coeff m A = if m < 2 then (0 : ℚ) else OMA.S_oeis_a289873.a m :=
    coeff_mk m _

  -- coefficients of N
  have hNc (m : ℕ) : coeff m N = if m = 2 then (1 : ℚ) else if m = 3 then 1 else if m = 7 then 4
      else if m = 8 then -1 else if m = 9 then -1 else 0 := by
    rcases Nat.lt_or_ge m 10 with hm | hm
    · interval_cases m <;>
        simp only [hN2, OMA.ca, OMA.cs, OMA.c4, coeff_X_pow] <;> norm_num
    · simp only [hN2, OMA.ca, OMA.cs, OMA.c4, coeff_X_pow, show ¬(m = 2) by omega,
        show ¬(m = 3) by omega, show ¬(m = 7) by omega, show ¬(m = 8) by omega,
        show ¬(m = 9) by omega, if_false, mul_zero, sub_zero, add_zero]

  apply PowerSeries.ext
  intro n
  rcases Nat.lt_or_ge n 10 with hn | hn
  · interval_cases n <;>
      simp only [hprod, hNc, OMA.ca, OMA.cs, OMA.c2, hcA, coeff_mul_X_pow', OMA.haa] <;>
        norm_num
  · have hz : coeff n N = (0 : ℚ) := by
      rw [hNc]
      simp only [show ¬(n = 2) by omega, show ¬(n = 3) by omega, show ¬(n = 7) by omega,
        show ¬(n = 8) by omega, show ¬(n = 9) by omega, if_false]
    have h1 : OMA.S_oeis_a289873.a n - OMA.S_oeis_a289873.a (n - 6) = 4 * (n : ℚ) - 12 :=
      OMA.haux n (by omega)
    have h2 : OMA.S_oeis_a289873.a (n - 1) - OMA.S_oeis_a289873.a (n - 7)
        = 4 * ((n : ℚ) - 1) - 12 := by
      have h := OMA.haux (n - 1) (by omega)
      rw [show ((n - 1 : ℕ) - 6 : ℕ) = n - 7 by omega, Nat.cast_sub (by omega : 1 ≤ n)] at h
      exact h
    have h3 : OMA.S_oeis_a289873.a (n - 2) - OMA.S_oeis_a289873.a (n - 8)
        = 4 * ((n : ℚ) - 2) - 12 := by
      have h := OMA.haux (n - 2) (by omega)
      rw [show ((n - 2 : ℕ) - 6 : ℕ) = n - 8 by omega, Nat.cast_sub (by omega : 2 ≤ n)] at h
      exact h
    have hgroup : OMA.S_oeis_a289873.a n - 2 * OMA.S_oeis_a289873.a (n - 1)
        + OMA.S_oeis_a289873.a (n - 2) - OMA.S_oeis_a289873.a (n - 6)
        + 2 * OMA.S_oeis_a289873.a (n - 7) - OMA.S_oeis_a289873.a (n - 8)
        = (OMA.S_oeis_a289873.a n - OMA.S_oeis_a289873.a (n - 6))
          - 2 * (OMA.S_oeis_a289873.a (n - 1) - OMA.S_oeis_a289873.a (n - 7))
          + (OMA.S_oeis_a289873.a (n - 2) - OMA.S_oeis_a289873.a (n - 8)) := by ring
    simp only [hprod, hz, OMA.ca, OMA.cs, OMA.c2, hcA, coeff_mul_X_pow',
      show (1 : ℕ) ≤ n by omega, show (2 : ℕ) ≤ n by omega, show (6 : ℕ) ≤ n by omega,
      show (7 : ℕ) ≤ n by omega, show (8 : ℕ) ≤ n by omega, ite_true,
      show ¬(n - 1 < 2) by omega, show ¬(n - 2 < 2) by omega, show ¬(n - 6 < 2) by omega,
      show ¬(n - 7 < 2) by omega, show ¬(n - 8 < 2) by omega, show ¬(n < 2) by omega,
      if_false]
    rw [hgroup, h1, h2, h3]
    ring
