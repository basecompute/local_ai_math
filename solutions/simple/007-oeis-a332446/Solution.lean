import OMAStatements.S_oeis_a332446

namespace OMA.Aux

open OMA.S_oeis_a332446

/-- `A087808 (2n+1) = A087808 n + 1` (the odd clause of the A087808 recursion). -/
theorem a_odd (n : ℕ) : A087808 (2 * n + 1) = A087808 n + 1 := by
  rw [A087808.eq_1, dif_neg (by omega : 2 * n + 1 ≠ 0)]
  rw [if_neg (by omega : ¬((2 * n + 1) % 2 = 0))]
  rw [show (2 * n + 1) / 2 = n by omega]

/-- `A087808 (2n) = 2 * A087808 n` for `0 < n` (the even clause). -/
theorem a_double_pos (n : ℕ) (h : 0 < n) : A087808 (2 * n) = 2 * A087808 n := by
  rw [A087808.eq_1, dif_neg (by omega : 2 * n ≠ 0)]
  rw [if_pos (by omega : (2 * n) % 2 = 0)]
  rw [show (2 * n) / 2 = n by omega]

theorem a_zero : A087808 0 = 0 := by rw [A087808.eq_1, dif_pos rfl]

/-- `A087808 (2n) = 2 * A087808 n`, all `n`. -/
theorem a_double (n : ℕ) : A087808 (2 * n) = 2 * A087808 n := by
  cases n with
  | zero => rw [Nat.mul_zero, a_zero]
  | succ m => exact a_double_pos (m + 1) (Nat.succ_pos m)

/-- For a prime `p = 8k+3`, both `A087808 (p+1)` and `A087808 (2p)` equal `4 * A087808 k + 4`. -/
theorem a_sigma_side (k : ℕ) : A087808 (8 * k + 4) = 4 * A087808 k + 4 := by
  have h : 8 * k + 4 = 2 * (2 * (2 * k + 1)) := by ring
  rw [h, a_double, a_double, a_odd]
  ring

theorem a_two_p_side (k : ℕ) : A087808 (2 * (8 * k + 3)) = 4 * A087808 k + 4 := by
  have h1 : 2 * (8 * k + 3) = 2 * (2 * (4 * k + 1) + 1) := by ring
  have h2 : 4 * k + 1 = 2 * (2 * k) + 1 := by ring
  rw [h1, a_double, a_odd, h2, a_odd, a_double]
  ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a332446.main := by
  intro p hp h8
  refine ⟨hp.pos, ?_⟩
  rw [Nat.Prime.sum_divisors hp]
  obtain ⟨k, rfl⟩ : ∃ k, p = 8 * k + 3 := ⟨p / 8, by
    have := Nat.div_add_mod p 8
    rw [h8] at this
    omega⟩
  rw [show 8 * k + 3 + 1 = 8 * k + 4 by ring, OMA.Aux.a_sigma_side, OMA.Aux.a_two_p_side]
