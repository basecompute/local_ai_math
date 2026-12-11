import OMAStatements.S_mo_408352
import Mathlib.Tactic

open scoped BigOperators
open OMA.S_mo_408352

namespace OMA.Aux

def P (bits : ℕ → ZMod 2) (k : ℕ) : ZMod 2 :=
  if k % 2 = 0 then ∑ j ∈ Finset.range (k / 2), (1 + bits (2 * j + 1))
  else ∑ j ∈ Finset.range (k / 2 + 1), (1 + bits (2 * j))

private lemma hmod0 (m : ℕ) : 2 * m % 2 = 0 := by omega
private lemma hmod1 (m : ℕ) : (2 * m + 1) % 2 = 1 := by omega
private lemma hdiv0 (m : ℕ) : 2 * m / 2 = m := by omega
private lemma hdiv1 (m : ℕ) : (2 * m + 1) / 2 = m := by omega

lemma P_even (bits : ℕ → ZMod 2) (m : ℕ) :
    P bits (2 * m) = ∑ j ∈ Finset.range m, (1 + bits (2 * j + 1)) := by
  rw [P, hmod0, if_pos rfl, hdiv0]

lemma P_odd (bits : ℕ → ZMod 2) (m : ℕ) :
    P bits (2 * m + 1) = ∑ j ∈ Finset.range (m + 1), (1 + bits (2 * j)) := by
  rw [P, hmod1, if_neg (by omega : 1 ≠ 0), hdiv1]

lemma P_even_succ (bits : ℕ → ZMod 2) (m : ℕ) :
    P bits (2 * m + 2) = ∑ j ∈ Finset.range (m + 1), (1 + bits (2 * j + 1)) := by
  have h0 : 2 * m + 2 = 2 * (m + 1) := by ring
  rw [h0, P_even]

lemma P_odd_succ (bits : ℕ → ZMod 2) (m : ℕ) :
    P bits (2 * m + 3) = ∑ j ∈ Finset.range (m + 2), (1 + bits (2 * j)) := by
  have h0 : 2 * m + 3 = 2 * (m + 1) + 1 := by omega
  rw [h0, P_odd]

lemma P_step_odd (bits : ℕ → ZMod 2) (m : ℕ) :
    P bits (2 * m + 2) = P bits (2 * m) + 1 + bits (2 * m + 1) := by
  rw [P_even_succ, P_even, Finset.sum_range_succ]
  simp only [add_assoc]

lemma P_step_even (bits : ℕ → ZMod 2) (k : ℕ) :
    P bits (2 * (k + 1) + 1) = P bits (2 * (k + 1) - 1) + 1 + bits (2 * (k + 1)) := by
  have h1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h1, h2, P_odd_succ, P_odd, Finset.sum_range_succ]
  simp only [add_assoc]

/-- The master recurrence. -/
lemma P_rec (bits : ℕ → ZMod 2) (i : ℕ) :
    P bits (i + 1) = (if i = 0 then 0 else P bits (i - 1)) + 1 + bits i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.zero_add, if_pos rfl]
    have h1 : P bits 1 = 1 + bits 0 := by
      rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, P_odd, Finset.sum_range_one, Nat.mul_zero]
    rw [h1, zero_add]
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hi)]
    rcases Nat.even_or_odd i with h | h
    · obtain ⟨m, rfl⟩ := h
      simp only [← two_mul] at *
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact P_step_even bits k
    · obtain ⟨m, rfl⟩ := h
      exact P_step_odd bits m

private lemma zmod2_step (x y : ZMod 2) : x + y + (y + 1 + x) = 1 := by
  revert x y; decide

private lemma zmod2_flip (x y : ZMod 2) : x + y = 1 ↔ y + 1 + x = 0 := by
  revert x y; decide

lemma reachable_of {L : ℕ} {bits : ℕ → ZMod 2} (h : P bits L = 0) : reachable L bits :=
  ⟨P bits, fun i hi => by
    have hstep : P bits (i + 1) = (if i = 0 then 0 else P bits (i - 1)) + 1 + bits i :=
      P_rec bits i
    rcases Nat.lt_or_ge (i + 1) L with hlt | hge
    · rw [if_pos hlt]
      rw [hstep]
      exact zmod2_step (bits i) _
    · have heq : i + 1 = L := by omega
      rw [if_neg (by omega : ¬ (i + 1 < L)), add_zero]
      have h2 : (if i = 0 then 0 else P bits (i - 1)) + 1 + bits i = 0 := by
        rw [← hstep, heq]; exact h
      exact (zmod2_flip (bits i) _).mpr h2 ⟩

lemma sum_bit_even (bits : ℕ → ZMod 2) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1), (if i % 2 = 0 then bits i else 0)) =
      ∑ j ∈ Finset.range (m + 1), bits (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    have h3 : (2 * m + 2) % 2 = 0 := by omega
    have h4 : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h1, Finset.sum_range_succ (f := fun i => if i % 2 = 0 then bits i else 0),
      Finset.sum_range_succ (f := fun i => if i % 2 = 0 then bits i else 0), ih,
      show (2 : ℕ) * m + 1 + 1 = 2 * m + 2 by omega,
      Finset.sum_range_succ (f := fun j => bits (2 * j)), h2, h3,
      Finset.sum_range_succ (f := fun j => bits (2 * j)),
      Finset.sum_range_succ (f := fun j => bits (2 * j)), h4,
      if_neg (by omega : (1 : ℕ) ≠ 0), if_pos rfl, add_zero, add_assoc]

lemma evenParity_odd_len (bits : ℕ → ZMod 2) (m : ℕ) :
    evenParity (2 * m + 1) bits = ∑ j ∈ Finset.range (m + 1), bits (2 * j) := by
  unfold evenParity; exact sum_bit_even bits m

private lemma sum_ones_odd (m : ℕ) : ∑ j ∈ Finset.range (2 * m + 1), (1 : ZMod 2) = 1 := by
  induction m with
  | zero => rw [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    decide

private lemma sum_ones_even (m : ℕ) : ∑ j ∈ Finset.range (2 * m + 2), (1 : ZMod 2) = 0 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, show (0 : ℕ) + 2 = 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_one]
    decide
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    decide

lemma P_val_one (bits : ℕ → ZMod 2) (n : ℕ) :
    P bits (4 * n + 1) = 1 + evenParity (4 * n + 1) bits := by
  have h1 : 4 * n + 1 = 2 * (2 * n) + 1 := by ring
  rw [h1, P_odd, Finset.sum_add_distrib, sum_ones_odd]
  rw [← evenParity_odd_len bits (2 * n), ← h1]

lemma P_val_two (bits : ℕ → ZMod 2) (n : ℕ) :
    P bits (4 * n + 3) = 0 + evenParity (4 * n + 3) bits := by
  have h1 : 4 * n + 3 = 2 * (2 * n + 1) + 1 := by ring
  have h2 : (2 * n + 1) + 1 = 2 * n + 2 := by omega
  rw [h1, P_odd, h2, Finset.sum_add_distrib, sum_ones_even]
  rw [← evenParity_odd_len bits (2 * n + 1), ← h1]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_408352.main := by
  refine ⟨fun n bits h => Aux.reachable_of ?_, fun n bits h => Aux.reachable_of ?_⟩
  · rw [Aux.P_val_one, h]
    decide
  · rw [Aux.P_val_two, h]
    decide
