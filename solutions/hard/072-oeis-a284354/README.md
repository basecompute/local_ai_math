# 072 · A284354: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellul

- **Problem id:** `oeis-a284354` · **Tier:** hard · **Source:** OEIS conjectures — https://oeis.org/A284354
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a284354 (open at launch; first solved there 2026-11-28; reference proof 182 lines)
- **Exactly what the model saw:** [`problems/hard/072-oeis-a284354/`](../../../problems/hard/072-oeis-a284354/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

Conjectures from Colin Barker, Mar 26 2017: G.f.: (1 + x + x^2) / ((1 - x)*(1 - 2*x)*(1 + 2*x)). a(n) = (2^(n+3) - 4)/4 for n even. a(n) = (3*2^(n+1) - 4)/4 for n odd. a(n) = a(n-1) + 4*a(n-2) - 4*a(n-3) for n>2.

## Lean target

`OMA.S_oeis_a284354.main` in `OMAStatements.S_oeis_a284354`:

```lean
theorem main :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) =
      (1 + X + X ^ 2 : PowerSeries ℤ) ∧
    (∀ n : ℕ, n % 2 = 0 → 4 * (a n : ℤ) = 2 ^ (n + 3) - 4) ∧
    (∀ n : ℕ, n % 2 = 1 → 4 * (a n : ℤ) = 3 * 2 ^ (n + 1) - 4) ∧
    (∀ n : ℕ, 2 < n → (a n : ℤ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3))
```

## Outcome

**Solved** on attempt 1 of 3 (184,805 output tokens, proof).

Totals over all attempts: 1 attempt(s), 184,805 output tokens, 10,004,722 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 184,805 | 248,845 | 10,004,722 | 77 | 79 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a284354

/-!
Barker's conjectures for OEIS A284354 (the x-axis of the two dimensional Rule 899 cellular
automaton).

The analysis of the automaton shows that from stage 1 on the configuration is 2-periodic: the
only OFF cells are the four neighbours of the origin at odd stages, and the four diagonal
neighbours of the origin at the even stages.  The closed forms, the recurrence and the generating
function follow from this description.
-/

namespace OMA.Aux

open OMA.S_oeis_a284354 PowerSeries

/-- The cells that are OFF at odd stages. -/
def offC : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- The cells that are OFF at the even (positive) stages. -/
def offD : Finset (ℤ × ℤ) := {(1, 1), (1, -1), (-1, 1), (-1, -1)}

@[simp] lemma mem_offC (x y : ℤ) :
    (x, y) ∈ offC ↔
      (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
  simp [offC]

@[simp] lemma mem_offD (x y : ℤ) :
    (x, y) ∈ offD ↔
      (x = 1 ∧ y = 1) ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨ (x = -1 ∧ y = -1) := by
  simp [offD]

/-- One step of Rule 899 applied to the configuration `g`. -/
def nxt (g : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 899 ((g x y).toNat + 2 *
    ((g (x - 1) y).toNat + (g (x + 1) y).toNat + (g x (y - 1)).toNat + (g x (y + 1)).toNat))

/-- ON everywhere except at the four neighbours of the origin (odd stages). -/
def fC (x y : ℤ) : Bool := decide ((x, y) ∉ offC)

/-- ON everywhere except at the four diagonal neighbours of the origin (even stages). -/
def fD (x y : ℤ) : Bool := decide ((x, y) ∉ offD)

/-- The initial configuration: ON only at the origin. -/
def f0 (x y : ℤ) : Bool := decide (x = 0 ∧ y = 0)

lemma state_f0 (x y : ℤ) : state 0 x y = f0 x y := by
  simp [f0, state]

lemma state_nxt (n : ℕ) (x y : ℤ) : state (n + 1) x y = nxt (state n) x y := by
  simp [nxt, state]

lemma dec_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact h

/-- If the five relevant cells are ON then the new cell is ON. -/
lemma nxt_all_true {g h : ℤ → ℤ → Bool} (x y : ℤ) (h0 : g x y = true) (h1 : g (x - 1) y = true)
    (h2 : g (x + 1) y = true) (h3 : g x (y - 1) = true) (h4 : g x (y + 1) = true)
    (h5 : h x y = true) : nxt g x y = h x y := by
  simp only [nxt, h0, h1, h2, h3, h4, h5]
  decide

/-- If the five relevant cells are OFF then the new cell is ON. -/
lemma nxt_all_false {g h : ℤ → ℤ → Bool} (x y : ℤ) (h0 : g x y = false) (h1 : g (x - 1) y = false)
    (h2 : g (x + 1) y = false) (h3 : g x (y - 1) = false) (h4 : g x (y + 1) = false)
    (h5 : h x y = true) : nxt g x y = h x y := by
  simp only [nxt, h0, h1, h2, h3, h4, h5]
  decide

theorem box_C : ∀ x ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ∀ y ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
    nxt fC x y = fD x y := by
  intro x hx y hy
  fin_cases hx <;> fin_cases hy <;> decide

theorem box_D : ∀ x ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ∀ y ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
    nxt fD x y = fC x y := by
  intro x hx y hy
  fin_cases hx <;> fin_cases hy <;> decide

theorem box_0 : ∀ x ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ∀ y ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
    nxt f0 x y = fC x y := by
  intro x hx y hy
  fin_cases hx <;> fin_cases hy <;> decide

theorem cyc_CD : ∀ x y : ℤ, nxt fC x y = fD x y := by
  intro x y
  by_cases hxy : x < -2 ∨ x > 2 ∨ y < -2 ∨ y > 2
  · refine nxt_all_true x y ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [fC, fD, decide_eq_true_eq, mem_offC, mem_offD] <;> omega
  · have hx : x ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hy : y ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact box_C x hx y hy

theorem cyc_DC : ∀ x y : ℤ, nxt fD x y = fC x y := by
  intro x y
  by_cases hxy : x < -2 ∨ x > 2 ∨ y < -2 ∨ y > 2
  · refine nxt_all_true x y ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [fC, fD, decide_eq_true_eq, mem_offC, mem_offD] <;> omega
  · have hx : x ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hy : y ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact box_D x hx y hy

theorem cyc_0C : ∀ x y : ℤ, nxt f0 x y = fC x y := by
  intro x y
  by_cases hxy : x < -2 ∨ x > 2 ∨ y < -2 ∨ y > 2
  · refine nxt_all_false x y ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [f0, fC, decide_eq_true_eq, decide_eq_false_iff_not, not_and, mem_offC] <;>
        omega
  · have hx : x ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hy : y ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact box_0 x hx y hy

/-- The whole automaton: from stage 1 on the pattern is 2-periodic. -/
theorem state_succ : ∀ (n : ℕ) (x y : ℤ),
    state (n + 1) x y = if n % 2 = 0 then fC x y else fD x y := by
  intro n
  induction n with
  | zero =>
      have h0 : state 0 = f0 := by funext p q; exact state_f0 p q
      intro x y
      rw [state_nxt, h0, cyc_0C]
      simp only [Nat.zero_mod, ite_true]
  | succ n ih =>
      have hf : state (n + 1) = (fun p q => if n % 2 = 0 then fC p q else fD p q) := by
        funext p q; exact ih p q
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · -- n even: state (n+1) = fC, hence state (n+2) = fD
        have e1 : (fun p q => if n % 2 = 0 then fC p q else fD p q) = fC := by
          funext p q; exact if_pos h
        have e2 : ¬((n + 1) % 2 = 0) := by omega
        intro x y
        rw [state_nxt, hf, e1, cyc_CD, if_neg e2]
      · -- n odd: state (n+1) = fD, hence state (n+2) = fC
        have hn : ¬(n % 2 = 0) := by omega
        have e1 : (fun p q => if n % 2 = 0 then fC p q else fD p q) = fD := by
          funext p q; exact if_neg hn
        have e2 : (n + 1) % 2 = 0 := by omega
        intro x y
        rw [state_nxt, hf, e1, cyc_DC, if_pos e2]

theorem state_odd_val {n : ℕ} (h : n % 2 = 1) (x y : ℤ) : state n x y = fC x y := by
  have h2 : (n - 1) % 2 = 0 := by omega
  have h1 : n - 1 + 1 = n := by omega
  rw [← h1, state_succ, if_pos h2]

theorem state_even_val {n : ℕ} (h0 : 1 ≤ n) (h : n % 2 = 0) (x y : ℤ) : state n x y = fD x y := by
  have h2 : ¬((n - 1) % 2 = 0) := by omega
  have h1 : n - 1 + 1 = n := by omega
  rw [← h1, state_succ, if_neg h2]

/-- The bits that `a n` reads along the positive x-axis, at an odd stage. -/
theorem bit_odd {n : ℕ} (h : n % 2 = 1) (j : ℕ) : fC (j : ℤ) 0 = decide ((j : ℤ) ≠ 1) := by
  have key : ((j : ℤ), (0 : ℤ)) ∉ offC ↔ (j : ℤ) ≠ 1 := by
    simp only [mem_offC]
    simp
  simp only [fC]
  rw [dec_iff key]

theorem state_bit_odd {n : ℕ} (h : n % 2 = 1) (j : ℕ) : state n (j : ℤ) 0 = decide ((j : ℤ) ≠ 1) := by
  rw [state_odd_val h, bit_odd h j]

/-- The bits that `a n` reads along the positive x-axis, at a positive even stage. -/
theorem state_bit_even {n : ℕ} (h0 : 1 ≤ n) (h : n % 2 = 0) (j : ℕ) : state n (j : ℤ) 0 = true := by
  rw [state_even_val h0 h]
  simp only [fD, decide_eq_true_eq, mem_offD]
  simp

/-- Sum of the reflected first powers of two. -/
lemma sum_two_pow_reflect (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 : ℤ) ^ (n - j) = ∑ j ∈ Finset.range (n + 1), (2 : ℤ) ^ j := by
  have h : (fun j => (2 : ℤ) ^ (n - j)) = (fun j => (2 : ℤ) ^ ((n + 1) - 1 - j)) := by
    funext j
    rw [Nat.add_sub_cancel_right]
  rw [h, ← Finset.sum_range_reflect (fun i => (2 : ℤ) ^ i) (n + 1)]

/-- Sum of the first powers of two. -/
lemma sum_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℤ) ^ i = (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hp : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by
        rw [pow_succ, mul_comm]
      have hge : (1 : ℤ) ≤ 2 ^ n := by
        norm_cast
        exact Nat.one_le_pow _ _ (by omega)
      linarith

lemma sum_two_pow_le (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 : ℤ) ^ (n - j) = (2 : ℤ) ^ (n + 1) - 1 := by
  rw [sum_two_pow_reflect, sum_two_pow]

theorem a_even_val (n : ℕ) (h : n % 2 = 0) : (a n : ℤ) = (2 : ℤ) ^ (n + 1) - 1 := by
  cases n with
  | zero => decide
  | succ m =>
      have h1 : (m + 1) % 2 = 0 := h
      have h0 : 1 ≤ m + 1 := by omega
      have hb : ∀ j ∈ Finset.range (m + 2),
          ((if state (m + 1) (j : ℤ) 0 then (2 : ℕ) ^ (m + 1 - j) else 0 : ℕ) : ℤ)
            = (2 : ℤ) ^ (m + 1 - j) := by
        intro j _
        have hbit : state (m + 1) (j : ℤ) 0 = true := state_bit_even h0 h1 j
        simp [hbit]
      calc (a (m + 1) : ℤ)
          = ∑ j ∈ Finset.range (m + 2), ((if state (m + 1) (j : ℤ) 0
              then (2 : ℕ) ^ (m + 1 - j) else 0 : ℕ) : ℤ) := by
              simp only [a, Nat.cast_sum]
        _ = ∑ j ∈ Finset.range (m + 2), (2 : ℤ) ^ (m + 1 - j) := by
              rw [Finset.sum_congr rfl hb]
        _ = (2 : ℤ) ^ (m + 2) - 1 := by
              rw [sum_two_pow_le]

theorem a_odd_val (n : ℕ) (h : n % 2 = 1) : (a n : ℤ) = 3 * (2 : ℤ) ^ (n - 1) - 1 := by
  have hn : 1 ≤ n := by omega
  have hb : ∀ j ∈ Finset.range (n + 1),
      ((if state n (j : ℤ) 0 then (2 : ℕ) ^ (n - j) else 0 : ℕ) : ℤ)
        = (if (j : ℤ) = 1 then (0 : ℤ) else (2 : ℤ) ^ (n - j)) := by
    intro j _
    rcases (em ((j : ℤ) = 1)) with hj | hj
    · have hbit : state n (j : ℤ) 0 = false := by
        rw [state_bit_odd h j, decide_eq_false_iff_not]
        omega
      rw [hbit, if_pos hj]
      simp
    · have hbit : state n (j : ℤ) 0 = true := by
        rw [state_bit_odd h j, decide_eq_true_eq]
        exact hj
      rw [hbit, if_neg hj]
      simp
  have h1 : ∑ j ∈ Finset.range (n + 1), (if (j : ℤ) = 1 then (0 : ℤ) else (2 : ℤ) ^ (n - j))
      = ∑ j ∈ Finset.range (n + 1),
        ((2 : ℤ) ^ (n - j) - ite ((j : ℤ) = 1) ((2 : ℤ) ^ (n - j)) (0 : ℤ)) := by
    apply Finset.sum_congr rfl
    intro j _
    rcases (em ((j : ℤ) = 1)) with hj | hj
    · rw [if_pos hj, if_pos hj]
      simp
    · rw [if_neg hj, if_neg hj]
      simp
  have h2 : ∑ j ∈ Finset.range (n + 1),
        ((2 : ℤ) ^ (n - j) - ite ((j : ℤ) = 1) ((2 : ℤ) ^ (n - j)) (0 : ℤ))
      = (∑ j ∈ Finset.range (n + 1), (2 : ℤ) ^ (n - j))
        - ∑ j ∈ Finset.range (n + 1), ite ((j : ℤ) = 1) ((2 : ℤ) ^ (n - j)) (0 : ℤ) := by
    rw [Finset.sum_sub_distrib]
  have h3 : ∑ j ∈ Finset.range (n + 1), ite ((j : ℤ) = 1) ((2 : ℤ) ^ (n - j)) (0 : ℤ)
      = ∑ j ∈ Finset.range (n + 1), (if (j : ℕ) = 1 then (2 : ℤ) ^ (n - 1) else (0 : ℤ)) := by
    apply Finset.sum_congr rfl
    intro j _
    rcases (em (j = 1)) with hj | hj
    · subst hj
      rfl
    · have hjz : ¬((j : ℤ) = 1) := by omega
      rw [if_neg hjz, if_neg hj]
  have h4 : ∑ j ∈ Finset.range (n + 1), (if (j : ℕ) = 1 then (2 : ℤ) ^ (n - 1) else (0 : ℤ))
      = (2 : ℤ) ^ (n - 1) := by
    rw [Finset.sum_ite_eq']
    rw [if_pos (by rw [Finset.mem_range]; omega : (1 : ℕ) ∈ Finset.range (n + 1))]
  calc (a n : ℤ)
      = ∑ j ∈ Finset.range (n + 1), ((if state n (j : ℤ) 0
          then (2 : ℕ) ^ (n - j) else 0 : ℕ) : ℤ) := by
          simp only [a, Nat.cast_sum]
    _ = ∑ j ∈ Finset.range (n + 1), (if (j : ℤ) = 1 then (0 : ℤ) else (2 : ℤ) ^ (n - j)) := by
          rw [Finset.sum_congr rfl hb]
    _ = (∑ j ∈ Finset.range (n + 1), (2 : ℤ) ^ (n - j))
          - ∑ j ∈ Finset.range (n + 1), ite ((j : ℤ) = 1) ((2 : ℤ) ^ (n - j)) (0 : ℤ) := by
          rw [h1, h2]
    _ = ((2 : ℤ) ^ (n + 1) - 1) - (2 : ℤ) ^ (n - 1) := by
          rw [sum_two_pow_le, h3, h4]
    _ = 3 * (2 : ℤ) ^ (n - 1) - 1 := by
          have hz : (n + 1 : ℕ) = (n - 1) + 2 := by omega
          rw [show (2 : ℤ) ^ (n + 1) = (2 : ℤ) ^ ((n - 1) + 2) by rw [hz], pow_add]
          norm_num
          ring

theorem closed_even (n : ℕ) (h : n % 2 = 0) : 4 * (a n : ℤ) = (2 : ℤ) ^ (n + 3) - 4 := by
  rw [a_even_val n h]
  have h1 : (n + 3 : ℕ) = (n + 1) + 2 := by omega
  rw [show (2 : ℤ) ^ (n + 3) = (2 : ℤ) ^ ((n + 1) + 2) by rw [h1], pow_add]
  norm_num
  ring

theorem closed_odd (n : ℕ) (h : n % 2 = 1) : 4 * (a n : ℤ) = 3 * (2 : ℤ) ^ (n + 1) - 4 := by
  rw [a_odd_val n h]
  have h1 : (n + 1 : ℕ) = (n - 1) + 2 := by omega
  rw [show (2 : ℤ) ^ (n + 1) = (2 : ℤ) ^ ((n - 1) + 2) by rw [h1], pow_add]
  norm_num
  ring

lemma a_step2 {n : ℕ} (hn : 2 ≤ n) : (a n : ℤ) = 4 * (a (n - 2) : ℤ) + 3 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [a_even_val n h, a_even_val (n - 2) (by omega : (n - 2) % 2 = 0)]
    have h1 : (n + 1 : ℕ) = (n - 1) + 2 := by omega
    have h2 : n - 2 + 1 = n - 1 := by omega
    rw [show (2 : ℤ) ^ (n + 1) = (2 : ℤ) ^ ((n - 1) + 2) by rw [h1], pow_add,
      show (2 : ℤ) ^ (n - 2 + 1) = (2 : ℤ) ^ (n - 1) by rw [h2]]
    ring
  · rw [a_odd_val n h, a_odd_val (n - 2) (by omega : (n - 2) % 2 = 1)]
    have h1 : (n - 1 : ℕ) = (n - 3) + 2 := by omega
    have h2 : n - 2 - 1 = n - 3 := by omega
    rw [show (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ ((n - 3) + 2) by rw [h1], pow_add,
      show (2 : ℤ) ^ (n - 2 - 1) = (2 : ℤ) ^ (n - 3) by rw [h2]]
    norm_num
    ring

theorem recurrence (n : ℕ) (hn : 2 < n) :
    (a n : ℤ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3) := by
  have h1 : (a n : ℤ) = 4 * (a (n - 2) : ℤ) + 3 := a_step2 (by omega)
  have h2 : (a (n - 1) : ℤ) = 4 * (a (n - 3) : ℤ) + 3 := a_step2 (by omega)
  rw [h1, h2]
  ring

lemma coeff_four (n : ℕ) (ψ : PowerSeries ℤ) : coeff n (4 * ψ) = (4 : ℤ) * coeff n ψ := by
  rw [show (4 * ψ : PowerSeries ℤ) = (4 : ℕ) • ψ by simp [nsmul_eq_mul]]
  rw [map_nsmul]
  simp

theorem gf :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) =
      (1 + X + X ^ 2 : PowerSeries ℤ) := by
  have hd : ((1 - X) * (1 - 2 * X) * (1 + 2 * X) : PowerSeries ℤ) =
      1 - X - 4 * X ^ 2 + 4 * X ^ 3 := by ring
  set A : PowerSeries ℤ := mk (fun n => (a n : ℤ)) with hA
  have hco : ∀ m : ℕ, coeff m A = (a m : ℤ) := by
    intro m
    simpa [A] using (coeff_mk (fun n => (a n : ℤ)) m)
  have h2 : A * (1 - X - 4 * X ^ 2 + 4 * X ^ 3) =
      A - A * X - 4 * (A * X ^ 2) + 4 * (A * X ^ 3) := by ring
  rw [hd, h2]
  refine PowerSeries.ext fun n => ?_
  have hx1 : A * X = A * X ^ 1 := by rw [pow_one]
  have hcL : coeff n (A - A * X - 4 * (A * X ^ 2) + 4 * (A * X ^ 3))
      = (a n : ℤ) - (if (1 : ℕ) ≤ n then (a (n - 1) : ℤ) else 0)
          - (4 : ℤ) * (if (2 : ℕ) ≤ n then (a (n - 2) : ℤ) else 0)
          + (4 : ℤ) * (if (3 : ℕ) ≤ n then (a (n - 3) : ℤ) else 0) := by
    rw [hx1]
    simp only [map_add, map_sub]
    rw [coeff_four n (A * X ^ 2), coeff_four n (A * X ^ 3)]
    simp only [coeff_mul_X_pow', hco]
    (try omega)
  have hcR : coeff n (1 + X + X ^ 2 : PowerSeries ℤ)
      = (if n = 0 then (1 : ℤ) else 0) + (if n = 1 then 1 else 0) + (if n = 2 then 1 else 0) := by
    simp only [map_add, coeff_one, coeff_X, coeff_X_pow]
    (try omega)
  rw [hcL, hcR]
  rcases n with _|_|_|m
  · decide
  · decide
  · decide
  · have hr : (a (m + 3) : ℤ) = a (m + 2) + 4 * a (m + 1) - 4 * a m := by
      have hrec := recurrence (m + 3) (by omega : 2 < m + 3)
      simpa using hrec
    rw [hr]
    rw [if_pos (by omega : (1 : ℕ) ≤ m + 3), if_pos (by omega : (2 : ℕ) ≤ m + 3),
      if_pos (by omega : (3 : ℕ) ≤ m + 3)]
    rw [if_neg (by omega : ¬(m + 3 = 0)), if_neg (by omega : ¬(m + 3 = 1)),
      if_neg (by omega : ¬(m + 3 = 2))]
    have e1 : m + 1 + 1 + 1 - 1 = m + 2 := by omega
    have e2 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
    have e3 : m + 1 + 1 + 1 - 3 = m := by omega
    simp only [e1, e2, e3]
    ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a284354.main := by
  refine ⟨OMA.Aux.gf, ?_, ?_, ?_⟩
  · exact fun n hn => OMA.Aux.closed_even n hn
  · exact fun n hn => OMA.Aux.closed_odd n hn
  · exact fun n hn => OMA.Aux.recurrence n hn
```
