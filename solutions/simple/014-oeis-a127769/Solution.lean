import OMAStatements.S_oeis_a127769
import Mathlib

/-!
The OEIS entry A127769 conjectures that `a(n) = 3*choose(4*n-2,2*n)/(2*n+1)`
satisfies `n*(2*n+1)*(2*n-3)*a(n) = 2*(4*n-5)*(4*n-3)*(2*n-1)*a(n-1)`.
Here `term k = a(k+1)` and the index is written `n = t+2`, so the claim is a
identity between exact rational numbers.

The proof is Euclid-style bookkeeping with factorials: writing
`term k = 3*(4k+2)!/((2k+3)!(2k)!)`, stepping the factorials

  (4t+6)! = (4t+3)(4t+4)(4t+5)(4t+6) * (4t+2)!
  (2t+5)! = (2t+4)(2t+5) * (2t+3)!
  (2t+2)! = (2t+1)(2t+2) * (2t)!

shows `term (t+1) = 2(4t+3)(4t+5)(2t+3) / ((t+2)(2t+5)(2t+1)) * term t`, and
then the polynomial identity `(t+2)(2t+5)(2t+1)(4t+4)(4t+6)
  = 2(2t+3)(2t+4)(2t+2)(2t+1)(2t+5)` finishes it.
-/

open OMA.S_oeis_a127769

/-- Stepping `(m+4)!` down to `m!`, in ℕ. -/
private lemma fac4step (t : ℕ) :
    (4*t+6).factorial = (4*t+6)*(4*t+5)*(4*t+4)*(4*t+3)*(4*t+2).factorial := by
  rw [show (4*t+6).factorial = (4*t+6) * (4*t+5).factorial from Nat.factorial_succ (4*t+5)]
  rw [show (4*t+5).factorial = (4*t+5) * (4*t+4).factorial from Nat.factorial_succ (4*t+4)]
  rw [show (4*t+4).factorial = (4*t+4) * (4*t+3).factorial from Nat.factorial_succ (4*t+3)]
  rw [show (4*t+3).factorial = (4*t+3) * (4*t+2).factorial from Nat.factorial_succ (4*t+2)]
  ring

/-- Stepping `(m+2)!` down to `m!`, for `m = 2t+3`, in ℕ. -/
private lemma fac2stepa (t : ℕ) :
    (2*t+5).factorial = (2*t+5)*(2*t+4)*(2*t+3).factorial := by
  rw [show (2*t+5).factorial = (2*t+5) * (2*t+4).factorial from Nat.factorial_succ (2*t+4)]
  rw [show (2*t+4).factorial = (2*t+4) * (2*t+3).factorial from Nat.factorial_succ (2*t+3)]
  ring

/-- Stepping `(m+2)!` down to `m!`, for `m = 2t`, in ℕ. -/
private lemma fac2stepb (t : ℕ) :
    (2*t+2).factorial = (2*t+2)*(2*t+1)*(2*t).factorial := by
  rw [show (2*t+2).factorial = (2*t+2) * (2*t+1).factorial from Nat.factorial_succ (2*t+1)]
  rw [show (2*t+1).factorial = (2*t+1) * (2*t).factorial from Nat.factorial_succ (2*t)]
  ring

/-- Factorials never vanish, even after casting to `ℚ`. -/
private lemma factorial_ne_zero_rat (m : ℕ) : ((m.factorial : ℕ) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

/-- The three stepping relations, in `ℚ`. -/
private lemma cast_fac4step (t : ℕ) : ((4*t+6).factorial : ℚ) =
    (4*t+3)*(4*t+4)*(4*t+5)*(4*t+6) * ((4*t+2).factorial : ℚ) := by
  rw [fac4step t]
  push_cast
  ring

private lemma cast_fac2stepa (t : ℕ) : ((2*t+5).factorial : ℚ) =
    (2*t+4)*(2*t+5) * ((2*t+3).factorial : ℚ) := by
  rw [fac2stepa t]
  push_cast
  ring

private lemma cast_fac2stepb (t : ℕ) : ((2*t+2).factorial : ℚ) =
    (2*t+1)*(2*t+2) * ((2*t).factorial : ℚ) := by
  rw [fac2stepb t]
  push_cast
  ring

private lemma idx4 (t : ℕ) : 4*(t+1)+2 = 4*t+6 := by ring
private lemma idx2 (t : ℕ) : 2*(t+1) = 2*t+2 := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a127769.main := by
  intro t
  -- replace the local definition `n = t + 2`
  dsimp only
  -- write out both occurrences of `term`
  have h1 : term (t+1) =
      (3 : ℚ) * ((4*t+6).factorial : ℚ) / (((2*t+5).factorial : ℚ) * ((2*t+2).factorial : ℚ)) := by
    simp only [term, idx4, idx2]
  have h2 : term t =
      (3 : ℚ) * ((4*t+2).factorial : ℚ) / (((2*t+3).factorial : ℚ) * ((2*t).factorial : ℚ)) := by
    simp only [term]
  rw [h1, h2, cast_fac4step, cast_fac2stepa, cast_fac2stepb]
  -- the remaining statement is a polynomial identity in `t`, `(4t+2)!` and `(2t)!`
  field_simp [factorial_ne_zero_rat]
  ring
