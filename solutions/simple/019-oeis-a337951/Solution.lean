import OMAStatements.S_oeis_a337951
import Mathlib

namespace OMA.Aux

open OMA.S_oeis_a337951

theorem hpow_even (m : ℕ) : 4 ^ (2 * m) ≡ 1 [MOD 5] := by
  have h : (4 : ℕ) ^ 2 ≡ 1 [MOD 5] := by decide
  have h2 := Nat.ModEq.pow m h
  rw [Nat.one_pow] at h2
  rw [← pow_mul] at h2
  exact h2

theorem hpow_odd (m : ℕ) : 4 ^ (2 * m + 1) ≡ 4 [MOD 5] := by
  have h1 : 4 ^ (2*m+1) = 4 ^ (2*m) * 4 := by rw [pow_add, pow_one]
  rw [h1]
  exact Nat.ModEq.mul_right 4 (hpow_even m)

theorem d1 (n : ℕ) : (2*n+1)*(2*n+1-1)/2 = n*(2*n+1) :=
  Nat.div_eq_of_eq_mul_left (by omega : 0 < (2:ℕ)) (by
    rw [show (2*n+1:ℕ)-1 = 2*n by omega]
    ring)

theorem d2 (n : ℕ) : (2*n+1)*(2*n+1+1)/2 = (n+1)*(2*n+1) :=
  Nat.div_eq_of_eq_mul_left (by omega : 0 < (2:ℕ)) (by ring)

theorem d3 (n : ℕ) : (4*n+2)*(4*n+2-1)/2 = (2*n+1)*(4*n+1) :=
  Nat.div_eq_of_eq_mul_left (by omega : 0 < (2:ℕ)) (by
    rw [show (4*n+2:ℕ)-1 = 4*n+1 by omega]
    ring)

theorem d4 (n : ℕ) : (4*n+2)*(4*n+2+1)/2 = (2*n+1)*(4*n+3) :=
  Nat.div_eq_of_eq_mul_left (by omega : 0 < (2:ℕ)) (by ring)

theorem d5 (n : ℕ) : (4*n+4)*(4*n+4-1)/2 = (2*n+2)*(4*n+3) :=
  Nat.div_eq_of_eq_mul_left (by omega : 0 < (2:ℕ)) (by
    rw [show (4*n+4:ℕ)-1 = 4*n+3 by omega]
    ring)

theorem d6 (n : ℕ) : (4*n+4)*(4*n+4+1)/2 = (2*n+2)*(4*n+5) :=
  Nat.div_eq_of_eq_mul_left (by omega : 0 < (2:ℕ)) (by ring)

theorem unfold1 (n : ℕ) : a (2*n+1) = 4^(n*(2*n+1)) + 4^((n+1)*(2*n+1)) := by
  rw [a, if_neg (show (2*n+1:ℕ) ≠ 0 by omega), d1, d2]

theorem unfold2 (n : ℕ) : a (4*n+2) = 4^((2*n+1)*(4*n+1)) + 4^((2*n+1)*(4*n+3)) := by
  rw [a, if_neg (show (4*n+2:ℕ) ≠ 0 by omega), d3, d4]

theorem unfold3 (n : ℕ) : a (4*n+4) = 4^((2*n+2)*(4*n+3)) + 4^((2*n+2)*(4*n+5)) := by
  rw [a, if_neg (show (4*n+4:ℕ) ≠ 0 by omega), d5, d6]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a337951.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rw [OMA.Aux.unfold1]
    have hb : (n+1)*(2*n+1) = n*(2*n+1) + (2*n+1) := by ring
    rw [hb, pow_add]
    have hf : 4^(n*(2*n+1)) + 4^(n*(2*n+1)) * 4^(2*n+1) =
        4^(n*(2*n+1)) * (1 + 4^(2*n+1)) := by ring
    rw [hf]
    have key : (1 + 4^(2*n+1) : ℕ) ≡ 0 [MOD 5] :=
      Nat.ModEq.trans (Nat.ModEq.add (Nat.ModEq.refl 1) (OMA.Aux.hpow_odd n))
        (by decide : (1+4:ℕ) ≡ 0 [MOD 5])
    exact Nat.ModEq.mul_left (4^(n*(2*n+1))) key
  · rw [OMA.Aux.unfold2]
    have p1 : (2*n+1)*(4*n+1) = 2*(4*n*n+3*n)+1 := by ring
    have p2 : (2*n+1)*(4*n+3) = 2*(4*n*n+5*n+1)+1 := by ring
    rw [p1, p2]
    refine Nat.ModEq.trans (Nat.ModEq.add (OMA.Aux.hpow_odd _) (OMA.Aux.hpow_odd _))
      (by decide : (4+4:ℕ) ≡ 3 [MOD 5])
  · rw [OMA.Aux.unfold3]
    have p1 : (2*n+2)*(4*n+3) = 2*((n+1)*(4*n+3)) := by ring
    have p2 : (2*n+2)*(4*n+5) = 2*((n+1)*(4*n+5)) := by ring
    rw [p1, p2]
    refine Nat.ModEq.trans (Nat.ModEq.add (OMA.Aux.hpow_even _) (OMA.Aux.hpow_even _))
      (by decide : (1+1:ℕ) ≡ 2 [MOD 5])
