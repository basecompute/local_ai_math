import OMAStatements.S_oeis_a121636

/-!
Proof of Mathar's corrected recurrence for A121636 (valid from `n = 5` on).

Writing `n = k + 5`, the defining recurrence `a (m+3) = (m+3) * (m+1)! + (m+2) * a (m+2)`
is applied three times (at `m = k+2`, `m = k+1`, `m = k`); the remaining terms collapse via
the factorial relations `(k+3)! = (k+3) * (k+2)!` and `(k+2)! = (k+2) * (k+1)!`, and everything
cancels.
-/

namespace OMA.Aux

open OMA.S_oeis_a121636

theorem a_step (m : ℕ) :
    a (m + 3) = ((m : ℤ) + 3) * ((m + 1).factorial : ℤ) + ((m : ℤ) + 2) * a (m + 2) := by
  simp [a]

theorem a5 (k : ℕ) :
    a (k + 5) = ((k : ℤ) + 5) * ((k + 3).factorial : ℤ) + ((k : ℤ) + 4) * a (k + 4) := by
  have h := a_step (k + 2)
  simp only [show (k + 2 : ℕ) + 3 = k + 5 from rfl, show (k + 2 : ℕ) + 2 = k + 4 from rfl,
    show (k + 2 : ℕ) + 1 = k + 3 from rfl, Nat.cast_add] at h ⊢
  ring_nf at h ⊢
  exact h

theorem a4 (k : ℕ) :
    a (k + 4) = ((k : ℤ) + 4) * ((k + 2).factorial : ℤ) + ((k : ℤ) + 3) * a (k + 3) := by
  have h := a_step (k + 1)
  simp only [show (k + 1 : ℕ) + 3 = k + 4 from rfl, show (k + 1 : ℕ) + 2 = k + 3 from rfl,
    show (k + 1 : ℕ) + 1 = k + 2 from rfl, Nat.cast_add] at h ⊢
  ring_nf at h ⊢
  exact h

theorem a3 (k : ℕ) :
    a (k + 3) = ((k : ℤ) + 3) * ((k + 1).factorial : ℤ) + ((k : ℤ) + 2) * a (k + 2) := by
  have h := a_step k
  ring_nf at h ⊢
  exact h

theorem f5 (k : ℕ) : ((k + 3).factorial : ℤ) = ((k : ℤ) + 3) * ((k + 2).factorial : ℤ) := by
  rw [show (k + 3 : ℕ) = k + 2 + 1 from rfl, Nat.factorial_succ]
  push_cast
  ring

theorem f4 (k : ℕ) : ((k + 2).factorial : ℤ) = ((k : ℤ) + 2) * ((k + 1).factorial : ℤ) := by
  rw [show (k + 2 : ℕ) = k + 1 + 1 from rfl, Nat.factorial_succ]
  push_cast
  ring

theorem aux (k : ℕ) :
    a (k + 5) + (-2 * (k : ℤ) - 7) * a (k + 4) + ((k : ℤ) ^ 2 + 5 * (k : ℤ) + 7) * a (k + 3) +
      ((k : ℤ) + 2) ^ 2 * a (k + 2) = 0 := by
  rw [a5, a4, a3, f5, f4]
  ring

theorem recurrence : ∀ n : ℕ, 5 ≤ n →
    a n + (-2 * (n : ℤ) + 3) * a (n - 1) + ((n : ℤ) ^ 2 - 5 * (n : ℤ) + 7) * a (n - 2) +
      ((n : ℤ) - 3) ^ 2 * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := by
    use n - 5
    omega
  have h := aux k
  rw [show ((k + 5 : ℕ) - 1) = k + 4 from by omega,
    show ((k + 5 : ℕ) - 2) = k + 3 from by omega,
    show ((k + 5 : ℕ) - 3) = k + 2 from by omega]
  simp only [Nat.cast_add] at h ⊢
  ring_nf at h ⊢
  exact h

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a121636.main := by
  exact OMA.Aux.recurrence
