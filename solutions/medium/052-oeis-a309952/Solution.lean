import OMAStatements.S_oeis_a309952

namespace OMA.Aux
open Nat List
open OMA.S_oeis_a309952

lemma digits_two_two {m : ℕ} (hm : 2 ≤ m) :
    digits 2 m = m % 2 :: (m / 2) % 2 :: digits 2 (m / 4) := by
  have h1 : digits 2 m = m % 2 :: digits 2 (m / 2) :=
    Nat.digits_eq_cons_digits_div (by omega) (by omega)
  have h2 : digits 2 (m / 2) = (m / 2) % 2 :: digits 2 (m / 2 / 2) :=
    Nat.digits_eq_cons_digits_div (by omega) (by omega)
  have h3 : m / 2 / 2 = m / 4 := by omega
  rw [h1, h2, h3]

lemma a_val (m : ℕ) : a m = (m % 2 ^^^ (m / 2) % 2) + 2 * a (m / 4) := by
  rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with h | h | h
  · subst h; rfl
  · subst h; rfl
  · show ofDigits 2 (pairXor (digits 2 m)) =
        (m % 2 ^^^ (m / 2) % 2) + 2 * ofDigits 2 (pairXor (digits 2 (m / 4)))
    rw [digits_two_two h]
    show ofDigits 2 ((m % 2 ^^^ (m / 2) % 2) :: pairXor (digits 2 (m / 4))) = _
    rw [ofDigits_cons]

lemma a_four (n : ℕ) : a (4 * n) = 2 * a n := by
  rw [a_val]
  have h1 : (4 * n) % 2 = 0 := by omega
  have h2 : (4 * n / 2) % 2 = 0 := by omega
  have h3 : 4 * n / 4 = n := by omega
  rw [h1, h2, h3, show (0:ℕ) ^^^ 0 = 0 from rfl, zero_add]

lemma a_four_add_one (n : ℕ) : a (4 * n + 1) = 2 * a n + 1 := by
  rw [a_val]
  have h1 : (4 * n + 1) % 2 = 1 := by omega
  have h2 : (4 * n + 1) / 2 % 2 = 0 := by omega
  have h3 : (4 * n + 1) / 4 = n := by omega
  rw [h1, h2, h3, show (1:ℕ) ^^^ 0 = 1 from rfl]
  omega

lemma a_four_add_two (n : ℕ) : a (4 * n + 2) = 2 * a n + 1 := by
  rw [a_val]
  have h1 : (4 * n + 2) % 2 = 0 := by omega
  have h2 : (4 * n + 2) / 2 % 2 = 1 := by omega
  have h3 : (4 * n + 2) / 4 = n := by omega
  rw [h1, h2, h3, show (0:ℕ) ^^^ 1 = 1 from rfl]
  omega

lemma a_four_add_three (n : ℕ) : a (4 * n + 3) = 2 * a n := by
  rw [a_val]
  have h1 : (4 * n + 3) % 2 = 1 := by omega
  have h2 : (4 * n + 3) / 2 % 2 = 1 := by omega
  have h3 : (4 * n + 3) / 4 = n := by omega
  rw [h1, h2, h3, show (1:ℕ) ^^^ 1 = 0 from rfl, zero_add]

lemma mdb_two_n (n : ℕ) : mdb (2 * n) = 4 * mdb n := by
  rcases (show n = 0 ∨ 0 < n by omega) with h | h
  · subst h; rfl
  · show ofDigits 4 (digits 2 (2 * n)) = 4 * ofDigits 4 (digits 2 n)
    rw [Nat.digits_eq_cons_digits_div (by omega) (by omega)]
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n) / 2 = n := by omega
    rw [h1, h2, ofDigits_cons]
    omega

lemma mdb_two_n_add_one (n : ℕ) : mdb (2 * n + 1) = 4 * mdb n + 1 := by
  show ofDigits 4 (digits 2 (2 * n + 1)) = 4 * ofDigits 4 (digits 2 n) + 1
  rw [Nat.digits_eq_cons_digits_div (by omega) (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, ofDigits_cons]
  ring

theorem a_mdb : ∀ k, a (mdb k) = k := by
  intro k
  refine Nat.strongRecOn k (fun j ih => ?_)
  rcases (show j = 0 ∨ 1 ≤ j by omega) with h | h
  · subst h; rfl
  · have hj : j / 2 < j := by omega
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h2 | h2
    · have hj2 : j = 2 * (j / 2) := by omega
      rw [hj2, mdb_two_n, a_four, ih (j / 2) hj]
    · have hj2 : j = 2 * (j / 2) + 1 := by omega
      rw [hj2, mdb_two_n_add_one, a_four_add_one, ih (j / 2) hj]

theorem mdb_a_le_aux : ∀ q r, r < 4 → mdb (a (4 * q + r)) ≤ 4 * q + r := by
  intro q
  refine Nat.strongRecOn q (fun k ih => ?_)
  intro r hr
  rcases (show k = 0 ∨ 1 ≤ k by omega) with h | h
  · subst h
    interval_cases r <;> decide
  · have hkd : k / 4 < k := by omega
    have key := ih (k / 4) hkd (k % 4) (by omega)
    rw [show 4 * (k / 4) + k % 4 = k by omega] at key
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · have h1 : a (4 * k + 0) = 2 * a k := a_four k
      rw [h1, mdb_two_n]
      omega
    · have h1 : a (4 * k + 1) = 2 * a k + 1 := a_four_add_one k
      rw [h1, mdb_two_n_add_one]
      omega
    · have h1 : a (4 * k + 2) = 2 * a k + 1 := a_four_add_two k
      rw [h1, mdb_two_n_add_one]
      omega
    · have h1 : a (4 * k + 3) = 2 * a k := a_four_add_three k
      rw [h1, mdb_two_n]
      omega

theorem mdb_a_le : ∀ m, mdb (a m) ≤ m := by
  intro m
  have h := mdb_a_le_aux (m / 4) (m % 4) (by omega)
  rwa [show 4 * (m / 4) + m % 4 = m by omega] at h

theorem conjecture : ∀ k, a (mdb k) = k ∧ ∀ m < mdb k, a m ≠ k := by
  intro k
  refine ⟨a_mdb k, ?_⟩
  intro m hm h2
  have h3 := mdb_a_le m
  rw [h2] at h3
  omega

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a309952.main := by
  exact OMA.Aux.conjecture
