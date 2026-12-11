import OMAStatements.S_oeis_a274504
import Mathlib

/-!
The Kronecker symbol `(a|14)` factors as `χ₈(a) * J(a|7)` (the exponent of `2` in `14` is `1`),
and both factors depend on `a` only through `a % 8` and `a % 7`, hence only through `a % 56`.
We rewrite the two factors as explicit `if`-expressions (which are whnf-reducible) and then
decide the statement for all `56` residue classes at once.
-/

namespace OMA.Aux

open OMA.S_oeis_a274504
open jacobiSym

/-- Computable stand-in for `ZMod.χ₈` on integers. -/
def chi8 (a : ℤ) : ℤ := if a % 2 = 0 then 0 else if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1

/-- Computable stand-in for the Jacobi symbol `J(a | 7)`. -/
def jac7 (a : ℤ) : ℤ :=
  if a % 7 = 0 then 0 else if a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4 then 1 else -1

lemma chi8_eq (a : ℤ) : ZMod.χ₈ a = chi8 a := ZMod.χ₈_int_eq_if_mod_eight a

lemma jac7_mod (a : ℤ) : jac7 a = jac7 (a % 7) := by simp [jac7]

lemma jac7_eq (a : ℤ) : jacobiSym a 7 = jac7 a := by
  rw [jacobiSym.mod_left, jac7_mod]
  have h0 : 0 ≤ a % (7 : ℤ) := Int.emod_nonneg a (by norm_num)
  have h1 : a % (7 : ℤ) < 7 := Int.emod_lt_abs a (by norm_num)
  interval_cases (a % (7 : ℤ)) <;> norm_num [jac7]

lemma factor14 : (14 : ℕ).factorization 2 = 1 := by
  rw [Nat.factorization_def 14 (by norm_num : Nat.Prime 2)]
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [show (14 : ℕ) = 2 * 7 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬(2 : ℕ) ∣ 7)]

lemma kron_eq (a : ℤ) : kronecker a 14 = chi8 a * jac7 a := by
  show ZMod.χ₈ (a : ZMod 8) ^ (14 : ℕ).factorization 2 *
      jacobiSym a (14 / 2 ^ (14 : ℕ).factorization 2) = _
  rw [factor14, pow_one]
  show (ZMod.χ₈ (a : ZMod 8) : ℤ) * jacobiSym a 7 = _
  rw [chi8_eq, jac7_eq]

/-- `(a|14)` depends on `a` only via `a % 56`. -/
lemma kron_periodic (a b : ℤ) (h : (56 : ℤ) ∣ a - b) : kronecker a 14 = kronecker b 14 := by
  rw [kron_eq, kron_eq]
  have h2 : a % 2 = b % 2 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd (dvd_trans (by norm_num : (2 : ℤ) ∣ 56) h))
  have h8 : a % 8 = b % 8 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd (dvd_trans (by norm_num : (8 : ℤ) ∣ 56) h))
  have h7 : a % 7 = b % 7 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd (dvd_trans (by norm_num : (7 : ℤ) ∣ 56) h))
  simp only [chi8, jac7, h2, h8, h7]

set_option maxHeartbeats 2000000 in
lemma check_fin : ∀ r ∈ Finset.range 56,
    (chi8 (r : ℤ) * jac7 (r : ℤ) ≠ 1 ↔
      r ∉ ({1, 3, 5, 9, 13, 15, 19, 23, 25, 27, 39, 45} : Finset ℕ)) := by
  decide

lemma check (r : ℕ) (hr : r < 56) : kronecker (r : ℤ) 14 ≠ 1 ↔
    r ∉ ({1, 3, 5, 9, 13, 15, 19, 23, 25, 27, 39, 45} : Finset ℕ) := by
  rw [kron_eq]
  simpa using check_fin r (Finset.mem_range.mpr hr)

theorem main_proof : ∀ p : ℕ, Nat.Prime p →
    (kronecker p 14 ≠ 1 ↔
      p % 56 ∉ ({1, 3, 5, 9, 13, 15, 19, 23, 25, 27, 39, 45} : Finset ℕ)) := by
  intro p hp
  have h : (56 : ℤ) ∣ (p : ℤ) - (p % 56 : ℕ) := by
    use (p : ℤ) / 56
    omega
  rw [kron_periodic (p : ℤ) (p % 56 : ℕ) h]
  exact check (p % 56) (Nat.mod_lt p (by norm_num : (0 : ℕ) < 56))

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a274504.main := by
  exact OMA.Aux.main_proof
