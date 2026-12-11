import OMAStatements.S_oeis_a157713
import Mathlib

/-!
Mathar's recurrence for A157713:  n * a n = 4 * (2n+1) * (2n-3) * a (n-1)  for n ≥ 2.

Proof sketch: write n = m + 2, expand a (m+2) and a (m+1) in terms of the three
factorials (2m+3)!, (2m)!, m! (using k! = (k+2)(k+1)·(k)! shifts), clear the
denominators and finish by a polynomial identity in ℚ.
-/

namespace OMA.Aux

lemma f2 (k : ℕ) : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
  rw [show k + 2 = k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  simp [mul_assoc]

lemma a_succ1 (m : ℕ) :
    OMA.S_oeis_a157713.a (m + 1) =
      ((2 * m + 3).factorial * (2 * m).factorial : ℚ) /
        ((m.factorial : ℚ) * ((m + 1).factorial : ℚ) ^ 2 * 6) := by
  unfold OMA.S_oeis_a157713.a
  rw [show (2 * (m + 1) + 1 : ℕ) = 2 * m + 3 by omega, show (2 * (m + 1) - 2 : ℕ) = 2 * m by omega,
    show (m + 1 - 1 : ℕ) = m by omega]

lemma a_succ2 (m : ℕ) :
    OMA.S_oeis_a157713.a (m + 2) =
      ((2 * m + 5).factorial * (2 * m + 2).factorial : ℚ) /
        (((m + 1).factorial : ℚ) * ((m + 2).factorial : ℚ) ^ 2 * 6) := by
  rw [show (m + 2 : ℕ) = (m + 1) + 1 by omega, a_succ1 (m + 1)]
  rw [show (2 * (m + 1) + 3 : ℕ) = 2 * m + 5 by omega, show (2 * (m + 1) : ℕ) = 2 * m + 2 by omega,
    show (m + 1) + 1 = m + 2 by omega]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a157713.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show (m + 2) - 1 = m + 1 by omega, OMA.Aux.a_succ2, OMA.Aux.a_succ1]
  have h1 : ((2 * m + 5 : ℕ).factorial : ℚ) =
      (2 * m + 5 : ℚ) * (2 * m + 4) * ((2 * m + 3).factorial : ℚ) := by
    exact_mod_cast OMA.Aux.f2 (2 * m + 3)
  have h2 : ((2 * m + 2 : ℕ).factorial : ℚ) =
      (2 * m + 2 : ℚ) * (2 * m + 1) * ((2 * m).factorial : ℚ) := by
    exact_mod_cast OMA.Aux.f2 (2 * m)
  have h3 : (((m + 2 : ℕ)).factorial : ℚ) = (m + 2 : ℚ) * (m + 1) * (m.factorial : ℚ) := by
    exact_mod_cast OMA.Aux.f2 m
  have h4 : (((m + 1 : ℕ)).factorial : ℚ) = (m + 1 : ℚ) * (m.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ m
  rw [h1, h2, h3, h4]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring
