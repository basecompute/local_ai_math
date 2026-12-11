import OMAStatements.S_oeis_a261681

namespace OMA.Aux

open OMA.S_oeis_a261681

/-- Mathar's recurrence, stated in `ℚ` (with `a` cast to `ℚ`). -/
def Goala (n : ℕ) : ℚ :=
  -((n : ℚ) + 1) * ((n : ℚ) - 4) * (a n : ℚ) + (3 * (n : ℚ) ^ 2 - 9 * (n : ℚ) - 8) * (a (n - 1) : ℚ) +
    2 * ((n : ℚ) ^ 2 - 9 * (n : ℚ) + 16) * (a (n - 2) : ℚ) +
    4 * (-3 * (n : ℚ) ^ 2 + 18 * (n : ℚ) - 25) * (a (n - 3) : ℚ) +
    8 * ((n : ℚ) - 3) ^ 2 * (a (n - 4) : ℚ)

lemma cast_a (k : ℕ) : (a k : ℚ) = (2 : ℚ) ^ k + (k.choose (k / 2) : ℚ) - 1 := by
  simp only [a]
  push_cast
  ring

/-! ### Ratio facts for `n ↦ n.choose (n/2)` -/

-- cross multiplied identities in `ℕ`, coming from `Nat.choose_mul_succ_eq` / `Nat.add_one_mul_choose_eq`

lemma int_R1 (k : ℕ) :
    (k + 2) * (2 * k + 4).choose (k + 2) = (2 * k + 4) * (2 * k + 3).choose (k + 1) := by
  have h := Nat.add_one_mul_choose_eq (2 * k + 3) (k + 1)
  have h1 : 2 * k + 3 + 1 = 2 * k + 4 := by omega
  have h2 : k + 1 + 1 = k + 2 := by omega
  rw [h1, h2] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm

lemma int_R2 (k : ℕ) :
    (k + 2) * (2 * k + 3).choose (k + 1) = (2 * k + 3) * (2 * k + 2).choose (k + 1) := by
  have h := Nat.choose_mul_succ_eq (2 * k + 2) (k + 1)
  have h1 : 2 * k + 2 + 1 - (k + 1) = k + 2 := by omega
  have h2 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
  rw [h1, h2] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm

lemma int_R3 (k : ℕ) :
    (k + 1) * (2 * k + 2).choose (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
  have h := Nat.add_one_mul_choose_eq (2 * k + 1) k
  have h1 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [h1] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm

lemma int_R4 (k : ℕ) :
    (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
  have h := Nat.choose_mul_succ_eq (2 * k) k
  have h1 : 2 * k + 1 - k = k + 1 := by omega
  rw [h1] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm

lemma int_R5 (k : ℕ) :
    (k + 3) * (2 * k + 5).choose (k + 2) = (2 * k + 5) * (2 * k + 4).choose (k + 2) := by
  have h := Nat.choose_mul_succ_eq (2 * k + 4) (k + 2)
  have h1 : 2 * k + 4 + 1 - (k + 2) = k + 3 := by omega
  have h2 : 2 * k + 4 + 1 = 2 * k + 5 := by omega
  rw [h1, h2] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm

-- the same identities in `ℚ`

lemma cR1 (k : ℕ) : ((k : ℚ) + 2) * ((2 * k + 4).choose (k + 2) : ℚ) =
    (2 * (k : ℚ) + 4) * ((2 * k + 3).choose (k + 1) : ℚ) := by
  exact_mod_cast int_R1 k

lemma cR2 (k : ℕ) : ((k : ℚ) + 2) * ((2 * k + 3).choose (k + 1) : ℚ) =
    (2 * (k : ℚ) + 3) * ((2 * k + 2).choose (k + 1) : ℚ) := by
  exact_mod_cast int_R2 k

lemma cR3 (k : ℕ) : ((k : ℚ) + 1) * ((2 * k + 2).choose (k + 1) : ℚ) =
    (2 * (k : ℚ) + 2) * ((2 * k + 1).choose k : ℚ) := by
  exact_mod_cast int_R3 k

lemma cR4 (k : ℕ) : ((k : ℚ) + 1) * ((2 * k + 1).choose k : ℚ) =
    (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
  exact_mod_cast int_R4 k

lemma cR5 (k : ℕ) : ((k : ℚ) + 3) * ((2 * k + 5).choose (k + 2) : ℚ) =
    (2 * (k : ℚ) + 5) * ((2 * k + 4).choose (k + 2) : ℚ) := by
  exact_mod_cast int_R5 k

lemma ratio_eq {x y d n : ℚ} (hd : d ≠ 0) (h : x * d = n * y) : x = n / d * y := by
  field_simp [hd]
  ring_nf at h ⊢
  exact h

-- ratio facts in division form, ready to be used as rewrite rules

lemma f1 (k : ℕ) : ((2 * k + 4).choose (k + 2) : ℚ) =
    (2 * (k : ℚ) + 4) / ((k : ℚ) + 2) * ((2 * k + 3).choose (k + 1) : ℚ) := by
  refine ratio_eq (by positivity) ?_
  rw [mul_comm]
  exact cR1 k

lemma f2 (k : ℕ) : ((2 * k + 3).choose (k + 1) : ℚ) =
    (2 * (k : ℚ) + 3) / ((k : ℚ) + 2) * ((2 * k + 2).choose (k + 1) : ℚ) := by
  refine ratio_eq (by positivity) ?_
  rw [mul_comm]
  exact cR2 k

lemma f3 (k : ℕ) : ((2 * k + 2).choose (k + 1) : ℚ) =
    (2 * (k : ℚ) + 2) / ((k : ℚ) + 1) * ((2 * k + 1).choose k : ℚ) := by
  refine ratio_eq (by positivity) ?_
  rw [mul_comm]
  exact cR3 k

lemma f4 (k : ℕ) : ((2 * k + 1).choose k : ℚ) =
    (2 * (k : ℚ) + 1) / ((k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
  refine ratio_eq (by positivity) ?_
  rw [mul_comm]
  exact cR4 k

lemma f5 (k : ℕ) : ((2 * k + 5).choose (k + 2) : ℚ) =
    (2 * (k : ℚ) + 5) / ((k : ℚ) + 3) * ((2 * k + 4).choose (k + 2) : ℚ) := by
  refine ratio_eq (by positivity) ?_
  rw [mul_comm]
  exact cR5 k

/-! ### Powers of two -/

lemma pw1 (k : ℕ) : (2 : ℚ) ^ (2 * k + 1) = 2 * (2 : ℚ) ^ (2 * k) := by
  rw [pow_add]; norm_num; ring

lemma pw2 (k : ℕ) : (2 : ℚ) ^ (2 * k + 2) = 4 * (2 : ℚ) ^ (2 * k) := by
  rw [pow_add]; norm_num; ring

lemma pw3 (k : ℕ) : (2 : ℚ) ^ (2 * k + 3) = 8 * (2 : ℚ) ^ (2 * k) := by
  rw [pow_add]; norm_num; ring

lemma pw4 (k : ℕ) : (2 : ℚ) ^ (2 * k + 4) = 16 * (2 : ℚ) ^ (2 * k) := by
  rw [pow_add]; norm_num; ring

lemma pw5 (k : ℕ) : (2 : ℚ) ^ (2 * k + 5) = 32 * (2 : ℚ) ^ (2 * k) := by
  rw [pow_add]; norm_num; ring

/-! ### The two parities -/

theorem even_goal (k : ℕ) : Goala (2 * k + 4) = 0 := by
  simp only [Goala, cast_a]
  rw [show (2 * k + 4) - 1 = 2 * k + 3 by omega, show (2 * k + 4) - 2 = 2 * k + 2 by omega,
    show (2 * k + 4) - 3 = 2 * k + 1 by omega, show (2 * k + 4) - 4 = 2 * k by omega]
  rw [show (2 * k + 4) / 2 = k + 2 by omega, show (2 * k + 3) / 2 = k + 1 by omega,
    show (2 * k + 2) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
    show (2 * k) / 2 = k by omega]
  rw [pw4, pw3, pw2, pw1]
  rw [f1, f2, f3, f4]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

theorem odd_goal (k : ℕ) : Goala (2 * k + 5) = 0 := by
  simp only [Goala, cast_a]
  rw [show (2 * k + 5) - 1 = 2 * k + 4 by omega, show (2 * k + 5) - 2 = 2 * k + 3 by omega,
    show (2 * k + 5) - 3 = 2 * k + 2 by omega, show (2 * k + 5) - 4 = 2 * k + 1 by omega]
  rw [show (2 * k + 5) / 2 = k + 2 by omega, show (2 * k + 4) / 2 = k + 2 by omega,
    show (2 * k + 3) / 2 = k + 1 by omega, show (2 * k + 2) / 2 = k + 1 by omega,
    show (2 * k + 1) / 2 = k by omega]
  rw [pw5, pw4, pw3, pw2, pw1]
  rw [f5, f1, f2, f3]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

lemma parity_cover (n : ℕ) (hn : 4 ≤ n) : (∃ k, n = 2 * k + 4) ∨ (∃ k, n = 2 * k + 5) := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h
  · left
    use n / 2 - 2
    omega
  · right
    use n / 2 - 2
    omega

theorem rat_identity (n : ℕ) (hn : 4 ≤ n) : Goala n = 0 := by
  rcases parity_cover n hn with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact even_goal k
  · exact odd_goal k

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a261681.main := by
  intro n hn
  refine (Int.cast_eq_zero (α := ℚ)).mp ?_
  push_cast
  exact OMA.Aux.rat_identity n hn
