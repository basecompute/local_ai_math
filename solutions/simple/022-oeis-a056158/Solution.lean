import OMAStatements.S_oeis_a056158
import Mathlib

namespace OMA.Aux

open OMA.S_oeis_a056158

/-- One step of the defining recurrence of `fromThree`. -/
lemma rec (m : ℕ) :
    fromThree (m + 1) = -((m : ℤ) + 1) * fromThree m - 2 * ((m : ℤ) + 3) := rfl

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a056158.main := by
  intro k
  have h0 := OMA.Aux.rec k
  have h1 := OMA.Aux.rec (k + 1)
  have h2 := OMA.Aux.rec (k + 2)
  rw [h2, h1, h0]
  push_cast
  ring
