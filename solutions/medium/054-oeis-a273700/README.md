# 054 · A273700: Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular automaton defined by "Rule 865", based on the 5-

- **Problem id:** `oeis-a273700` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A273700
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a273700 (open at launch; first solved there 2026-11-28; reference proof 53 lines)
- **Exactly what the model saw:** [`problems/medium/054-oeis-a273700/`](../../../problems/medium/054-oeis-a273700/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: Rule 881 also generates this sequence.

## Lean target

`OMA.S_oeis_a273700.main` in `OMAStatements.S_oeis_a273700`:

```lean
theorem main : ∀ n : ℕ, count 881 (2 ^ n - 1) = a n
```

## Outcome

**Solved** on attempt 2 of 3 (110,884 output tokens, proof).

Totals over all attempts: 2 attempt(s), 317,284 output tokens, 16,285,499 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 206,400 | 284,174 | 12,234,574 | 139 | 139 | 0 |
| 2 | solved | 110,884 | 158,665 | 4,050,925 | 53 | 56 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a273700

/-!
The conjecture is true, for a structural reason.

The Wolfram codes 865 and 881 differ in exactly one bit, namely bit `4`, i.e. the case
"the cell is OFF and has exactly two ON neighbours".  We show that this situation never
occurs in the evolution of rule 865:

* (light cone) for every `t ≥ 1` every cell with `|x| + |y| > t` is ON, because bits `0`
  and `9` of 865 are set;
* (parity) at stage `2` all OFF cells have even `x + y`, and since bits `8` and `9` of the
  rule are set, the property "all OFF cells lie in one parity class" propagates to the
  other parity class at the next stage.  Hence for `t ≥ 2` all OFF cells share a single
  parity class, so every OFF cell is surrounded by four ON cells;
* stages `0` and `1` are checked directly.

Therefore the two automata have identical configurations at every stage, whence
`count 881 t = count 865 t` for every `t`, in particular for `t = 2 ^ n - 1`.
-/

namespace OMA.Aux
open OMA.S_oeis_a273700

/-- Number of ON orthogonal neighbours of `(x, y)` at stage `t` of rule `r`. -/
def nb (r : ℕ) (t : ℕ) (x y : ℤ) : ℕ :=
  (state r t (x - 1) y).toNat + (state r t (x + 1) y).toNat +
    (state r t x (y - 1)).toNat + (state r t x (y + 1)).toNat

private lemma toNat_le (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

theorem nb_le (r : ℕ) (t : ℕ) (x y : ℤ) : nb r t x y ≤ 4 := by
  have h1 : (state r t (x - 1) y).toNat ≤ 1 := toNat_le _
  have h2 : (state r t (x + 1) y).toNat ≤ 1 := toNat_le _
  have h3 : (state r t x (y - 1)).toNat ≤ 1 := toNat_le _
  have h4 : (state r t x (y + 1)).toNat ≤ 1 := toNat_le _
  unfold nb
  omega

private lemma eq_true_or_eq_false (b : Bool) : b = true ∨ b = false := by
  cases b <;> simp

lemma state_zero (r : ℕ) (x y : ℤ) : state r 0 x y = decide (x = 0 ∧ y = 0) := rfl

lemma state_succ (r : ℕ) (t : ℕ) (x y : ℤ) :
    state r (t + 1) x y = Nat.testBit r ((state r t x y).toNat + 2 * nb r t x y) := rfl

/-- Far away from the origin, no neighbour of a cell is ON at stage `0`. -/
theorem nb0_zero (r : ℕ) (x y : ℤ) (h : x.natAbs + y.natAbs ≥ 2) : nb r 0 x y = 0 := by
  have e1 : state r 0 (x - 1) y = false := by rw [state_zero]; simp; omega
  have e2 : state r 0 (x + 1) y = false := by rw [state_zero]; simp; omega
  have e3 : state r 0 x (y - 1) = false := by rw [state_zero]; simp; omega
  have e4 : state r 0 x (y + 1) = false := by rw [state_zero]; simp; omega
  simp only [nb, e1, e2, e3, e4]
  decide

/-- Outside the light cone everything is ON: first stage. -/
theorem lightcone1 (x y : ℤ) (h : x.natAbs + y.natAbs > 1) : state 865 1 x y = true := by
  have hc : state 865 0 x y = false := by rw [state_zero]; simp; omega
  rw [state_succ, hc, nb0_zero 865 x y (by omega)]
  decide

/-- Outside the light cone everything is ON: induction step. -/
theorem lightconeStep (t : ℕ)
    (ih : ∀ x y : ℤ, x.natAbs + y.natAbs > t → state 865 t x y = true)
    (x y : ℤ) (h : x.natAbs + y.natAbs > t + 1) : state 865 (t + 1) x y = true := by
  have hc : state 865 t x y = true := ih x y (by omega)
  have h1 : state 865 t (x - 1) y = true := ih (x - 1) y (by omega)
  have h2 : state 865 t (x + 1) y = true := ih (x + 1) y (by omega)
  have h3 : state 865 t x (y - 1) = true := ih x (y - 1) (by omega)
  have h4 : state 865 t x (y + 1) = true := ih x (y + 1) (by omega)
  have hnb : nb 865 t x y = 4 := by simp only [nb, h1, h2, h3, h4]; decide
  rw [state_succ, hc, hnb]
  decide

theorem lightcone :
    ∀ t : ℕ, 1 ≤ t → ∀ x y : ℤ, x.natAbs + y.natAbs > t → state 865 t x y = true := by
  intro t
  induction t with
  | zero =>
    intro ht x y h
    omega
  | succ t ih =>
    intro ht x y h
    rcases (by omega : t = 0 ∨ 1 ≤ t) with (rfl | ht')
    · exact lightcone1 x y (by omega)
    · exact lightconeStep t (ih ht') x y (by omega)

private lemma ball1 (x y : ℤ) (h : x.natAbs + y.natAbs ≤ 1) :
    (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
  have hx' : -1 ≤ x ∧ x ≤ 1 := by omega
  have hy' : -1 ≤ y ∧ y ≤ 1 := by omega
  obtain ⟨hx1, hx2⟩ := hx'
  obtain ⟨hy1, hy2⟩ := hy'
  interval_cases x <;> interval_cases y <;> omega

private lemma ball1' (x y : ℤ) (h : x.natAbs + y.natAbs = 1) :
    (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
  have hx' : -1 ≤ x ∧ x ≤ 1 := by omega
  have hy' : -1 ≤ y ∧ y ≤ 1 := by omega
  obtain ⟨hx1, hx2⟩ := hx'
  obtain ⟨hy1, hy2⟩ := hy'
  interval_cases x <;> interval_cases y <;> omega

theorem nb_ne_two_0 : ∀ x y : ℤ, state 865 0 x y = false → nb 865 0 x y ≠ 2 := by
  intro x y h
  by_cases hb : x.natAbs + y.natAbs ≤ 1
  · rcases ball1 x y hb with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exfalso
      have hf0 : state 865 0 (0 : ℤ) 0 = true := by decide
      exact absurd hf0 (by rw [h]; decide)
    · decide
    · decide
    · decide
    · decide
  · have h2 : x.natAbs + y.natAbs ≥ 2 := by omega
    have h0 : nb 865 0 x y = 0 := nb0_zero 865 x y h2
    omega

theorem nb_ne_two_1 : ∀ x y : ℤ, state 865 1 x y = false → nb 865 1 x y ≠ 2 := by
  intro x y h
  have hL : x.natAbs + y.natAbs ≤ 1 := by
    by_contra hc
    have htrue : state 865 1 x y = true := lightcone 1 (by omega) x y (by omega)
    exact absurd htrue (by rw [h]; decide)
  rcases ball1 x y hL with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · decide
  · decide
  · decide
  · decide
  · decide

/-- At stage `2` every OFF cell has even coordinate sum. -/
theorem parity_2 : ∀ x y : ℤ, state 865 2 x y = false → (x + y) % 2 = 0 := by
  intro x y h
  have hL : x.natAbs + y.natAbs ≤ 2 := by
    by_contra hc
    have htrue : state 865 2 x y = true := lightcone 2 (by omega) x y (by omega)
    exact absurd htrue (by rw [h]; decide)
  by_contra hcon
  have hodd : (x + y) % 2 = 1 := by omega
  have hsum : x.natAbs + y.natAbs = 1 := by omega
  rcases ball1' x y hsum with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact absurd h (by decide : state 865 2 (1 : ℤ) 0 ≠ false)
  · exact absurd h (by decide : state 865 2 (-1 : ℤ) 0 ≠ false)
  · exact absurd h (by decide : state 865 2 0 1 ≠ false)
  · exact absurd h (by decide : state 865 2 0 (-1 : ℤ) ≠ false)

/-- One parity step: if all OFF cells lie in one parity class then at the next stage all OFF
cells lie in the other one, because bits `8` and `9` of the rule are set. -/
theorem parity_step (t : ℕ) (p : ℤ) (hp01 : p = 0 ∨ p = 1)
    (hp : ∀ x y : ℤ, state 865 t x y = false → (x + y) % 2 = p) :
    ∀ x y : ℤ, state 865 (t + 1) x y = false → (x + y) % 2 = 1 - p := by
  intro x y h
  have hne : (x + y) % 2 ≠ p := by
    by_contra heq
    have e1 : state 865 t (x - 1) y = true := by
      rcases eq_true_or_eq_false (state 865 t (x - 1) y) with hb | hb
      · exact hb
      · exact absurd (hp (x - 1) y hb) (by omega)
    have e2 : state 865 t (x + 1) y = true := by
      rcases eq_true_or_eq_false (state 865 t (x + 1) y) with hb | hb
      · exact hb
      · exact absurd (hp (x + 1) y hb) (by omega)
    have e3 : state 865 t x (y - 1) = true := by
      rcases eq_true_or_eq_false (state 865 t x (y - 1)) with hb | hb
      · exact hb
      · exact absurd (hp x (y - 1) hb) (by omega)
    have e4 : state 865 t x (y + 1) = true := by
      rcases eq_true_or_eq_false (state 865 t x (y + 1)) with hb | hb
      · exact hb
      · exact absurd (hp x (y + 1) hb) (by omega)
    have hnb : nb 865 t x y = 4 := by simp only [nb, e1, e2, e3, e4]; decide
    rw [state_succ, hnb] at h
    rcases eq_true_or_eq_false (state 865 t x y) with hs | hs
    · rw [hs] at h
      exact absurd h (by decide : Nat.testBit 865 (true.toNat + 2 * 4) ≠ false)
    · rw [hs] at h
      exact absurd h (by decide : Nat.testBit 865 (false.toNat + 2 * 4) ≠ false)
  have hm : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
  rcases hm with h0 | h1
  · rw [h0]
    omega
  · rw [h1]
    omega

theorem parity_ge2 : ∀ t : ℕ, 2 ≤ t →
    ∃ p : ℤ, (p = 0 ∨ p = 1) ∧ ∀ x y : ℤ, state 865 t x y = false → (x + y) % 2 = p := by
  intro t
  induction t with
  | zero =>
    intro ht
    exfalso
    omega
  | succ t ih =>
    intro ht
    rcases (by omega : t = 1 ∨ 2 ≤ t) with (rfl | ht')
    · exact ⟨0, Or.inl rfl, parity_2⟩
    · obtain ⟨p, hp01, hp⟩ := ih ht'
      exact ⟨1 - p, by omega, parity_step t p (by omega) hp⟩

theorem nb_ne_two_ge (t : ℕ) (ht : 2 ≤ t) :
    ∀ x y : ℤ, state 865 t x y = false → nb 865 t x y ≠ 2 := by
  obtain ⟨p, hp01, hp⟩ := parity_ge2 t ht
  intro x y h
  have hx : (x + y) % 2 = p := hp x y h
  have e1 : state 865 t (x - 1) y = true := by
    rcases eq_true_or_eq_false (state 865 t (x - 1) y) with hb | hb
    · exact hb
    · exact absurd (hp (x - 1) y hb) (by omega)
  have e2 : state 865 t (x + 1) y = true := by
    rcases eq_true_or_eq_false (state 865 t (x + 1) y) with hb | hb
    · exact hb
    · exact absurd (hp (x + 1) y hb) (by omega)
  have e3 : state 865 t x (y - 1) = true := by
    rcases eq_true_or_eq_false (state 865 t x (y - 1)) with hb | hb
    · exact hb
    · exact absurd (hp x (y - 1) hb) (by omega)
  have e4 : state 865 t x (y + 1) = true := by
    rcases eq_true_or_eq_false (state 865 t x (y + 1)) with hb | hb
    · exact hb
    · exact absurd (hp x (y + 1) hb) (by omega)
  have hnb : nb 865 t x y = 4 := by simp only [nb, e1, e2, e3, e4]; decide
  omega

theorem nb_ne_two : ∀ (t : ℕ) (x y : ℤ), state 865 t x y = false → nb 865 t x y ≠ 2 := by
  intro t x y h
  rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with (rfl | rfl | ht)
  · exact nb_ne_two_0 x y h
  · exact nb_ne_two_1 x y h
  · exact nb_ne_two_ge t ht x y h

lemma bits_agree : ∀ i : ℕ, i ≤ 9 → i ≠ 4 → Nat.testBit 865 i = Nat.testBit 881 i := by
  intro i hi hne
  interval_cases i <;> (first | contradiction | decide)

theorem state_eq_of (t : ℕ) (ih : ∀ x y : ℤ, state 865 t x y = state 881 t x y)
    (h2 : ∀ x y : ℤ, state 865 t x y = false → nb 865 t x y ≠ 2) :
    ∀ x y : ℤ, state 865 (t + 1) x y = state 881 (t + 1) x y := by
  intro x y
  rw [state_succ, state_succ]
  have hn : nb 881 t x y = nb 865 t x y := by
    simp only [nb, ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1)]
  rw [hn, ← ih x y]
  rcases eq_true_or_eq_false (state 865 t x y) with hs | hs
  · rw [hs, show (true : Bool).toNat = 1 from rfl]
    have hle := nb_le 865 t x y
    exact bits_agree (1 + 2 * nb 865 t x y) (by omega) (by omega)
  · rw [hs, show (false : Bool).toNat = 0 from rfl, Nat.zero_add]
    have hle := nb_le 865 t x y
    have hne := h2 x y hs
    exact bits_agree (2 * nb 865 t x y) (by omega) (by omega)

theorem state_eq : ∀ t : ℕ, ∀ x y : ℤ, state 865 t x y = state 881 t x y := by
  intro t
  induction t with
  | zero => intro x y; rfl
  | succ t ih => exact state_eq_of t ih (nb_ne_two t)

theorem count_eq (t : ℕ) : count 881 t = count 865 t := by
  have hf : (Finset.Icc (-(t : ℤ)) t ×ˢ Finset.Icc (-(t : ℤ)) t).filter
      (fun p => state 881 t p.1 p.2 = true) =
    (Finset.Icc (-(t : ℤ)) t ×ˢ Finset.Icc (-(t : ℤ)) t).filter
      (fun p => state 865 t p.1 p.2 = true) := by
    refine Finset.filter_congr (fun p _ => ⟨?_, ?_⟩)
    · intro hp; exact (state_eq t p.1 p.2).symm ▸ hp
    · intro hp; exact state_eq t p.1 p.2 ▸ hp
  exact congrArg Finset.card hf

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a273700.main := by
  intro n
  exact OMA.Aux.count_eq (2 ^ n - 1)
```
