import OMAStatements.S_oeis_a125792
import Mathlib

open OMA.S_oeis_a125792 Finset

namespace OMA.Aux

lemma T_zero (k : ℕ) : T 0 k = 1 := by simp [T]
lemma T_succ_zero (n : ℕ) : T (n+1) 0 = 1 := by simp [T]
lemma T_rec (n k : ℕ) : T (n+1) (k+1) = T (n+1) k + T n (2*(k+1)) := by simp [T]

/-- One step of the nested sum: `N (n+1) (k+2) = N (n+1) (k+1) + N n (2k+3)`. -/
lemma N_step (n k : ℕ) : N (n+1) (k+2) = N (n+1) (k+1) + N n (2*k+3) := by
  have h : N (n+1) (k+2) = ∑ i ∈ Finset.Icc 1 (k+2), N n (2*i-1) := by simp [N]
  rw [h, Finset.sum_Icc_succ_top (by omega : 1 ≤ k+2)]
  have h2 : ∑ i ∈ Finset.Icc 1 (k+1), N n (2*i-1) = N (n+1) (k+1) := by simp [N]
  rw [h2, show (2*(k+2)-1 : ℕ) = 2*k+3 by omega]

/-- The main identity: `T (n+1) k = N n (k+1)` for all `n, k`. -/
lemma T_eq_N (n : ℕ) : ∀ k : ℕ, T (n+1) k = N n (k+1) := by
  induction n with
  | zero =>
      have hT1 : ∀ k : ℕ, T 1 k = k + 1 := by
        intro k
        induction k with
        | zero => simpa using T_succ_zero 0
        | succ k ih => rw [T_rec, ih, T_zero]
      intro k
      rw [hT1]
      simp [N]
  | succ n ih =>
      intro k
      induction k with
      | zero =>
          have h1 : N (n+1) 1 = N n 1 := by
            show ∑ i ∈ Finset.Icc 1 1, N n (2*i-1) = N n 1
            rw [show (Finset.Icc 1 1 : Finset ℕ) = {1} by decide]
            simp
          have h2 : N n 1 = 1 := by
            rw [← ih 0, T_succ_zero]
          show T (n+2) 0 = N (n+1) (0+1)
          rw [Nat.zero_add, T_succ_zero, h1, h2]
      | succ k ihk =>
          show T (n+2) (k+1) = N (n+1) (k+2)
          rw [T_rec, ihk, ih (2*(k+1))]
          rw [show (2*(k+1)+1 : ℕ) = 2*k+3 by omega, (N_step n k).symm]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a125792.main := by
  intro n hn
  show a (n+1) = N n 3
  rw [show a (n+1) = T (n+1) 2 by rfl, OMA.Aux.T_eq_N n 2]
