# 081 · A286066: Positions of 1 in A286064; complement of A286065.

- **Problem id:** `oeis-a286066` · **Tier:** hard · **Source:** OEIS conjectures — https://oeis.org/A286066
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a286066 (open at launch; first solved there 2026-11-28; reference proof 297 lines)
- **Exactly what the model saw:** [`problems/hard/081-oeis-a286066/`](../../../problems/hard/081-oeis-a286066/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

Conjecture: a(n)/n -> 3/2.

## Lean target

`OMA.S_oeis_a286066.main` in `OMAStatements.S_oeis_a286066`:

```lean
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (3 / 2))
```

## Outcome

**Solved** on attempt 1 of 3 (291,213 output tokens, proof).

Totals over all attempts: 1 attempt(s), 291,213 output tokens, 27,172,982 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 291,213 | 415,977 | 27,172,982 | 147 | 148 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a286066
import Mathlib

namespace OMA.Aux
open Filter Topology Finset
open OMA.S_oeis_a286066

theorem count_one_cons_zero (l : List ℕ) : (0 :: l).count 1 = l.count 1 := by
  rw [List.count_cons]; simp
theorem count_one_cons_one (l : List ℕ) : (1 :: l).count 1 = l.count 1 + 1 := by
  rw [List.count_cons]; simp

theorem tm_two_mul (n : ℕ) : tm (2*n) = tm n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rfl
  · show (Nat.digits 2 (2*n)).count 1 % 2 = tm n
    rw [show (2*n : ℕ) = 0 + 2*n by omega, Nat.digits_add 2 (by norm_num) 0 n (by omega) (by omega),
      count_one_cons_zero]
    rfl

theorem tm_two_mul_add_one (n : ℕ) : tm (2*n+1) = 1 - tm n := by
  have hd : Nat.digits 2 (2*n+1) = 1 :: Nat.digits 2 n := by
    rw [show (2*n+1 : ℕ) = 1 + 2*n by omega, Nat.digits_add 2 (by norm_num) 1 n (by omega) (by omega)]
  show ((Nat.digits 2 (2*n+1)).count 1) % 2 = 1 - tm n
  rw [hd, count_one_cons_one]
  have h : tm n = (Nat.digits 2 n).count 1 % 2 := rfl
  have h2 : (Nat.digits 2 n).count 1 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

theorem tm_two_mul_add_two (m : ℕ) : tm (2*m+2) = tm (m+1) := by
  rw [show (2*m+2 : ℕ) = 2*(m+1) by ring, tm_two_mul]
theorem tm_two_mul_add_three (m : ℕ) : tm (2*m+3) = 1 - tm (m+1) := by
  rw [show (2*m+3 : ℕ) = 2*(m+1)+1 by ring, tm_two_mul_add_one]

theorem tm_lt_two (n : ℕ) : tm n < 2 := Nat.mod_lt _ (by norm_num)
theorem tm_le_one (n : ℕ) : tm n ≤ 1 := by
  have h := tm_lt_two n; omega

/-- the block condition `0110` starting at position `p` -/
def Ec (p : ℕ) : Prop := tm p = 0 ∧ tm (p+1) = 1 ∧ tm (p+2) = 1 ∧ tm (p+3) = 0
/-- `Fm m` records the half-pattern at `m` -/
def Fm (m : ℕ) : Prop := tm m = 0 ∧ tm (m+1) = 1

theorem Fm_not_succ (m : ℕ) (h : Fm m) : ¬ Fm (m+1) := by
  intro h2; have a := h.2; have b := h2.1; omega

theorem Ec_two_mul (m : ℕ) : Ec (2*m) ↔ Fm m := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    rw [tm_two_mul] at h0
    rw [tm_two_mul_add_two] at h2
    exact ⟨h0, h2⟩
  · rintro ⟨h0, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [tm_two_mul]; exact h0
    · rw [tm_two_mul_add_one, h0]
    · rw [tm_two_mul_add_two]; exact h2
    · rw [tm_two_mul_add_three, h2]

theorem Ec_not_odd (m : ℕ) : ¬ Ec (2*m+1) := by
  rintro ⟨h0, h1, h2, h3⟩
  rw [tm_two_mul_add_one] at h0
  rw [tm_two_mul_add_two] at h1
  rw [tm_two_mul_add_three] at h2
  have a := tm_le_one m
  have b := tm_le_one (m+1)
  omega

theorem Ec_even (p : ℕ) (h : Ec p) : 2 ∣ p := by
  rcases Nat.even_or_odd p with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r, by ring⟩
  · exact absurd h (Ec_not_odd r)

theorem Ec_gap (p q : ℕ) (hp : Ec p) (hq : Ec q) (h : p < q) : p + 4 ≤ q := by
  obtain ⟨m, rfl⟩ := Ec_even p hp
  obtain ⟨m', rfl⟩ := Ec_even q hq
  have h1 := (Ec_two_mul m).mp hp
  have h2 := (Ec_two_mul m').mp hq
  have hnot : ¬ Fm (m+1) := Fm_not_succ m h1
  have : m' ≠ m + 1 := by intro H; subst H; exact hnot h2
  omega

-- instances for decidability of the block predicates
instance : DecidablePred Ec := fun p =>
  inferInstanceAs (Decidable (tm p = 0 ∧ tm (p+1) = 1 ∧ tm (p+2) = 1 ∧ tm (p+3) = 0))
instance : DecidablePred Fm := fun m =>
  inferInstanceAs (Decidable (tm m = 0 ∧ tm (m+1) = 1))

theorem tm_zero : tm 0 = 0 := rfl

theorem pos_zero : pos 0 = 0 := rfl

theorem pos_succ_raw (k : ℕ) : pos (k+1) =
    if tm (pos k) = 0 ∧ tm (pos k+1) = 1 ∧ tm (pos k+2) = 1 ∧ tm (pos k+3) = 0
    then pos k + 4 else pos k + 1 := by
  simp [pos]

theorem pos_succ_Ec (k : ℕ) (h : Ec (pos k)) : pos (k+1) = pos k + 4 := by
  rw [pos_succ_raw]; exact if_pos h

theorem pos_succ_not (k : ℕ) (h : ¬ Ec (pos k)) : pos (k+1) = pos k + 1 := by
  rw [pos_succ_raw]; exact if_neg h

theorem w_raw (k : ℕ) : w k =
    if tm (pos k) = 0 ∧ tm (pos k+1) = 1 ∧ tm (pos k+2) = 1 ∧ tm (pos k+3) = 0
    then 1 else tm (pos k) := by simp [w]

theorem w_eq_Ec (k : ℕ) (h : Ec (pos k)) : w k = 1 := by
  rw [w_raw]; exact if_pos h

theorem w_eq_not (k : ℕ) (h : ¬ Ec (pos k)) : w k = tm (pos k) := by
  rw [w_raw]; exact if_neg h

theorem w_one_iff (k : ℕ) : w k = 1 ↔ (Ec (pos k) ∨ (¬ Ec (pos k) ∧ tm (pos k) = 1)) := by
  constructor
  · intro h
    rcases Classical.em (Ec (pos k)) with hc | hc
    · exact Or.inl hc
    · rw [w_eq_not k hc] at h; exact Or.inr ⟨hc, h⟩
  · rintro (hc | ⟨hc, h⟩)
    · exact w_eq_Ec k hc
    · exact (w_eq_not k hc).trans h

theorem pos_lt_succ (k : ℕ) : pos k < pos (k+1) := by
  rcases Classical.em (Ec (pos k)) with h | h
  · rw [pos_succ_Ec k h]; omega
  · rw [pos_succ_not k h]; omega

theorem pos_succ_le (k : ℕ) : pos (k+1) ≤ pos k + 4 := by
  rcases Classical.em (Ec (pos k)) with h | h
  · rw [pos_succ_Ec k h]
  · rw [pos_succ_not k h]; omega

theorem pos_lt {m k : ℕ} (h : m < k) : pos m < pos k := by
  induction' h with k h ih
  · exact pos_lt_succ m
  · exact lt_trans ih (pos_lt_succ k)

theorem pos_le_self (k : ℕ) : k ≤ pos k := by
  induction' k with k ih
  · omega
  · have h := pos_lt_succ k; omega

theorem pos_strictMono : StrictMono pos := fun _ _ h => pos_lt h

theorem pos_injective : Function.Injective pos := pos_strictMono.injective

-- counting tools ---------------------------------------------------------------

theorem sum_range_two_mul {α : Type} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (Finset.range (2*n)).sum f = (Finset.range n).sum fun m => f (2*m) + f (2*m+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2*(n+1) : ℕ) = 2*n+2 by ring]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp [add_assoc]

theorem card_filter_ind (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card = s.sum (fun x => if p x then 1 else 0) := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem log2_le_log2 {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · rw [ha, Nat.log2_zero]; omega
  · have hb : b ≠ 0 := by omega
    have h1 : (2 : ℕ) ^ a.log2 ≤ a :=
      (Nat.le_log2 (Nat.ne_of_gt ha)).mp (Nat.le_refl (Nat.log2 a))
    have h2 : (2 : ℕ) ^ a.log2 ≤ b := le_trans h1 h
    exact (Nat.le_log2 (by omega)).mpr h2

-- small analysis helpers ------------------------------------------------------

lemma squeeze_zero {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, |f n| ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at *
  intro ε hε
  obtain ⟨N, hN⟩ := hg ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  use max N M + 1
  intro n hn
  have h1 := hN n (by omega)
  have h2 := hM n (by omega)
  have h3 : 0 ≤ g n := le_trans (abs_nonneg (f n)) h2
  calc dist (f n) 0 = |f n| := by simp [Real.dist_eq]
    _ ≤ g n := h2
    _ = |g n| := (abs_of_nonneg h3).symm
    _ = dist (g n) 0 := by simp [Real.dist_eq]
    _ < ε := h1

lemma tendsto_of_abs_sub_le {f : ℕ → ℝ} {a : ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |f n - a| ≤ e n) : Tendsto f atTop (𝓝 a) := by
  have h2 : Tendsto (fun n => f n - a) atTop (𝓝 0) :=
    squeeze_zero h he
  have : f = (fun n => (f n - a) + a) := by funext n; ring
  rw [this]
  have hc : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have := h2.add hc
  rw [zero_add] at this
  exact this

theorem tendsto_one_div_nat : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
  (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).div_atTop
    tendsto_natCast_atTop_atTop

-- The number of `1`s of the Thue-Morse word ----------------------------------

/-- `Av n` = number of ones of the Thue-Morse word below position `n`. -/
def Av (n : ℕ) : ℕ := (Finset.range n).sum tm

theorem Av_two_mul (n : ℕ) : Av (2*n) = n := by
  show (Finset.range (2*n)).sum tm = n
  rw [sum_range_two_mul]
  have h : ∀ m, tm (2*m) + tm (2*m+1) = 1 := by
    intro m
    rw [tm_two_mul, tm_two_mul_add_one]
    have := tm_le_one m
    omega
  rw [Finset.sum_congr rfl (fun m _ => h m)]
  simp

theorem Av_two_mul_add_one (n : ℕ) : Av (2*n+1) = n + tm n := by
  show (Finset.range (2*n+1)).sum tm = n + tm n
  rw [Finset.sum_range_succ]
  have h : (Finset.range (2*n)).sum tm = n := Av_two_mul n
  rw [h, tm_two_mul]

theorem Av_int_bound (n : ℕ) : |((2 : ℤ) * (Av n : ℤ)) - (n : ℤ)| ≤ 1 := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2 : n = 2*m := by omega
    rw [h2, Av_two_mul]
    push_cast
    ring_nf
    simp
  · have h2 : n = 2*m+1 := by omega
    rw [h2, Av_two_mul_add_one]
    push_cast
    have hh := tm_lt_two m
    rcases (show tm m = 0 ∨ tm m = 1 from by omega) with hx | hx
    · rw [hx]; push_cast; ring_nf; norm_num
    · rw [hx]; push_cast; ring_nf; norm_num

theorem Av_real_bound (n : ℕ) : |(Av n : ℝ) - (n : ℝ)/2| ≤ 1 := by
  have h : ((Av n : ℝ) - (n : ℝ)/2) = ((2 : ℝ) * (Av n : ℝ) - (n : ℝ)) / 2 := by ring
  rw [h, abs_div]
  have h2 : |(2 : ℝ)| = (2 : ℝ) := by norm_num [abs_of_pos]
  rw [h2]
  have h3 : |((2 : ℝ) * (Av n : ℝ) - (n : ℝ))| ≤ 1 := by
    have := Av_int_bound n
    exact_mod_cast this
  have h6 : |((2 : ℝ) * (Av n : ℝ) - (n : ℝ))| / 2 ≤ 1/2 := by gcongr
  linarith

theorem tendsto_Av : Tendsto (fun n : ℕ => (Av n : ℝ) / n) atTop (𝓝 (1/2)) := by
  refine tendsto_of_abs_sub_le tendsto_one_div_nat ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by norm_cast; omega
  have h_eq : (Av n : ℝ)/n - 1/2 = ((Av n : ℝ) - (n : ℝ)/2)/n := by field_simp
  rw [h_eq, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ))]
  gcongr
  exact Av_real_bound n

-- Transition counts and the density of the block `0110` ----------------------

def tr (q : ℕ) : ℕ := if tm q ≠ tm (q+1) then 1 else 0
def trX (q : ℕ) : ℕ := if tm q = 0 ∧ tm (q+1) = 1 then 1 else 0
def trY (q : ℕ) : ℕ := if tm q = 1 ∧ tm (q+1) = 0 then 1 else 0
def trE (q : ℕ) : ℕ := if Ec q then 1 else 0

/-- `Sv m` = number of positions `q < m` where the Thue-Morse word changes value. -/
def Sv (m : ℕ) : ℕ := (Finset.range m).sum tr
/-- `Xv m` = number of `q < m` with `tm q = 0`, `tm (q+1) = 1`. -/
def Xv (m : ℕ) : ℕ := (Finset.range m).sum trX
/-- `Yv m` = number of `q < m` with `tm q = 1`, `tm (q+1) = 0`. -/
def Yv (m : ℕ) : ℕ := (Finset.range m).sum trY
/-- `Ov n` = number of occurrences of the block `0110` starting below `n`. -/
def Ov (n : ℕ) : ℕ := (Finset.range n).sum trE

theorem tr_two_mul (i : ℕ) : tr (2*i) = 1 := by
  have h : tm (2*i) ≠ tm (2*i+1) := by
    rw [tm_two_mul, tm_two_mul_add_one]
    have := tm_le_one i
    omega
  show (if tm (2*i) ≠ tm (2*i+1) then 1 else 0) = 1
  exact if_pos h

theorem tr_two_mul_add_one (i : ℕ) : tr (2*i+1) + tr i = 1 := by
  have a := tm_le_one i
  have b := tm_le_one (i+1)
  have h1 : tm (2*i+1) = 1 - tm i := tm_two_mul_add_one i
  have h2 : tm (2*i+1+1) = tm (i+1) := by
    have : (2*i+1+1 : ℕ) = 2*(i+1) := by ring
    rw [this, tm_two_mul]
  show (if tm (2*i+1) ≠ tm (2*i+1+1) then 1 else 0) + (if tm i ≠ tm (i+1) then 1 else 0) = 1
  rw [h1, h2]
  rcases (show tm i = 0 ∨ tm i = 1 from by omega) with hi | hi <;>
    rcases (show tm (i+1) = 0 ∨ tm (i+1) = 1 from by omega) with hj | hj <;>
      simp [hi, hj]

theorem tr_eq_trX_add_trY (q : ℕ) : tr q = trX q + trY q := by
  have h1 := tm_le_one q
  have h2 := tm_le_one (q+1)
  show (if tm q ≠ tm (q+1) then 1 else 0)
      = (if tm q = 0 ∧ tm (q+1) = 1 then 1 else 0) + (if tm q = 1 ∧ tm (q+1) = 0 then 1 else 0)
  rcases (show tm q = 0 ∨ tm q = 1 from by omega) with hq | hq <;>
    rcases (show tm (q+1) = 0 ∨ tm (q+1) = 1 from by omega) with hr | hr <;>
      simp [hq, hr]

theorem trX_sub_trY_int (q : ℕ) :
    ((trX q : ℤ) - (trY q : ℤ)) = (tm (q+1) : ℤ) - (tm q : ℤ) := by
  have h1 := tm_le_one q
  have h2 := tm_le_one (q+1)
  rcases (show tm q = 0 ∨ tm q = 1 from by omega) with hq | hq <;>
    rcases (show tm (q+1) = 0 ∨ tm (q+1) = 1 from by omega) with hr | hr <;>
      simp [trX, trY, hq, hr]

theorem Sv_eq_Xv_add_Yv (m : ℕ) : Sv m = Xv m + Yv m := by
  show (Finset.range m).sum tr = (Finset.range m).sum trX + (Finset.range m).sum trY
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun q _ => tr_eq_trX_add_trY q)

theorem Xv_sub_Yv_int (m : ℕ) : (Xv m : ℤ) - (Yv m : ℤ) = (tm m : ℤ) := by
  have hA : (Xv m : ℤ) = (Finset.range m).sum (fun q => (trX q : ℤ)) := by
    rw [Xv, Nat.cast_sum]
  have hB : (Yv m : ℤ) = (Finset.range m).sum (fun q => (trY q : ℤ)) := by
    rw [Yv, Nat.cast_sum]
  rw [hA, hB, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun q _ => trX_sub_trY_int q)]
  rw [Finset.sum_range_sub (fun i => (tm i : ℤ)) m]
  rw [tm_zero]
  simp

theorem Xv_twice (m : ℕ) : (2 : ℤ) * (Xv m : ℤ) = (Sv m : ℤ) + (tm m : ℤ) := by
  have h1 := Sv_eq_Xv_add_Yv m
  have h2 := Xv_sub_Yv_int m
  have h3 : ((Sv m : ℤ) : ℤ) = (Xv m : ℤ) + (Yv m : ℤ) := by
    rw [h1]; push_cast; ring
  linarith

theorem tr_sum_key (i : ℕ) : tr (2*i) + tr (2*i+1) + tr i = 2 := by
  rw [tr_two_mul i]
  have h2 := tr_two_mul_add_one i
  omega

theorem Sv_two_mul (m : ℕ) : Sv (2*m) + Sv m = 2*m := by
  have hs : (Finset.range m).sum (fun x => tr (2*x) + tr (2*x+1) + tr x)
      = (Finset.range m).sum (fun _ => (2 : ℕ)) :=
    Finset.sum_congr rfl (fun x _ => by
      show tr (2*x) + tr (2*x+1) + tr x = 2
      exact tr_sum_key x)
  show (Finset.range (2*m)).sum tr + (Finset.range m).sum tr = 2*m
  rw [sum_range_two_mul, ← Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_range]
  simp [mul_comm]

theorem Sv_two_mul_sub (m : ℕ) : Sv (2*m) = 2*m - Sv m := by
  have h := Sv_two_mul m
  have h2 : Sv m ≤ 2*m := by omega
  omega

theorem Sv_two_mul_add_one (m : ℕ) : Sv (2*m+1) = Sv (2*m) + 1 := by
  show (Finset.range (2*m+1)).sum tr = (Finset.range (2*m)).sum tr + 1
  rw [Finset.sum_range_succ, tr_two_mul m]

/-- `phi m = 3 * Sv m - 2 * m`, the deviation of the transition count from `2m/3`. -/
def phi (m : ℕ) : ℤ := (3 : ℤ) * (Sv m : ℤ) - 2 * (m : ℤ)

theorem phi_zero : phi 0 = 0 := by
  show (3 : ℤ) * (Sv 0 : ℤ) - 2 * (0 : ℤ) = 0
  rw [Sv]
  simp

theorem phi_two_mul (m : ℕ) : phi (2*m) = -phi m := by
  have h1 : (Sv (2*m) : ℤ) + (Sv m : ℤ) = (2*m : ℤ) := by exact_mod_cast Sv_two_mul m
  show (3 : ℤ) * (Sv (2*m) : ℤ) - 2 * ((2*m : ℕ) : ℤ) = -((3 : ℤ) * (Sv m : ℤ) - 2 * (m : ℤ))
  push_cast
  linarith

theorem phi_two_mul_add_one (m : ℕ) : phi (2*m+1) = 1 - phi m := by
  have h1 : (Sv (2*m+1) : ℤ) = (Sv (2*m) : ℤ) + 1 := by exact_mod_cast Sv_two_mul_add_one m
  have h2 : (Sv (2*m) : ℤ) + (Sv m : ℤ) = (2*m : ℤ) := by exact_mod_cast Sv_two_mul m
  show (3 : ℤ) * (Sv (2*m+1) : ℤ) - 2 * ((2*m+1 : ℕ) : ℤ) = 1 - ((3 : ℤ) * (Sv m : ℤ) - 2 * (m : ℤ))
  push_cast
  linarith

theorem phi_step (m : ℕ) (H : ∀ k, k < m → |phi k| ≤ (k.log2 : ℤ) + 1) :
    |phi m| ≤ (m.log2 : ℤ) + 1 := by
  rcases m with _|m
  · rw [phi_zero]
    simp
  · rcases (show (m+1) % 2 = 0 ∨ (m+1) % 2 = 1 from Nat.mod_two_eq_zero_or_one _) with h3 | h3
    · -- m+1 even
      have he : m+1 = 2 * ((m+1)/2) := by omega
      have hlt : (m+1)/2 < m+1 := by omega
      have hb := H ((m+1)/2) hlt
      rw [he, phi_two_mul, abs_neg]
      have hmono : ((m+1)/2 : ℕ).log2 ≤ (2*((m+1)/2) : ℕ).log2 := log2_le_log2 (by omega)
      omega
    · -- m+1 odd
      set k := (m+1)/2 with hk
      by_cases hk0 : k = 0
      · have hz : m + 1 = 1 := by omega
        have hg : |phi 1| ≤ ((1 : ℕ).log2 : ℤ) + 1 := by decide
        rw [hz]
        exact hg
      · have hlt : k < m+1 := by omega
        have hb := H k hlt
        have he : m+1 = 2*k+1 := by omega
        rw [he, phi_two_mul_add_one]
        have h2 : |(1 : ℤ) - phi k| ≤ 1 + |phi k| := by
          calc |(1 : ℤ) - phi k| ≤ |(1 : ℤ)| + |phi k| := abs_sub _ _
            _ = 1 + |phi k| := by norm_num
        have h12 : k.log2 + 1 ≤ (2*k+1 : ℕ).log2 := by
          have ht : (2*k : ℕ).log2 = k.log2 + 1 := Nat.log2_two_mul hk0
          have hmono : (2*k : ℕ).log2 ≤ (2*k+1 : ℕ).log2 := log2_le_log2 (by omega)
          omega
        omega

theorem phi_bound (m : ℕ) : |phi m| ≤ (m.log2 : ℤ) + 1 :=
  Nat.strong_induction_on (p := fun n => |phi n| ≤ (n.log2 : ℤ) + 1) m phi_step

theorem Sv_real_bound (m : ℕ) :
    |(Sv m : ℝ) - (2 : ℝ)*(m : ℝ)/3| ≤ ((m.log2 : ℝ) + 1)/3 := by
  have h : (Sv m : ℝ) - (2 : ℝ)*(m : ℝ)/3 = (phi m : ℝ)/3 := by
    rw [phi]
    push_cast
    ring
  rw [h, abs_div]
  have h3 : |(3 : ℝ)| = (3 : ℝ) := by norm_num [abs_of_pos]
  rw [h3]
  have hb : |(phi m : ℝ)| ≤ (m.log2 : ℝ) + 1 := by exact_mod_cast phi_bound m
  have h4 : |(phi m : ℝ)| / 3 ≤ ((m.log2 : ℝ) + 1)/3 := by gcongr
  linarith

theorem Xv_real_bound (m : ℕ) :
    |(Xv m : ℝ) - (m : ℝ)/3| ≤ ((m.log2 : ℝ) + 4)/3 := by
  have h2 : (2 : ℝ) * (Xv m : ℝ) = (Sv m : ℝ) + (tm m : ℝ) := by
    have := Xv_twice m
    exact_mod_cast this
  have hb := Sv_real_bound m
  have ht : (tm m : ℝ) ≤ 1 := by exact_mod_cast tm_le_one m
  have ht0 : (0 : ℝ) ≤ (tm m : ℝ) := by positivity
  have hsum : (Xv m : ℝ) - (m : ℝ)/3 = ((Sv m : ℝ) - (2 : ℝ)*(m : ℝ)/3 + (tm m : ℝ))/2 := by linarith
  rw [hsum, abs_div]
  have hd : |(2 : ℝ)| = (2 : ℝ) := by norm_num [abs_of_pos]
  rw [hd]
  have h3 : |(Sv m : ℝ) - (2 : ℝ)*(m : ℝ)/3 + (tm m : ℝ)|
      ≤ |((Sv m : ℝ) - (2 : ℝ)*(m : ℝ)/3)| + 1 := by
    calc |(Sv m : ℝ) - (2 : ℝ)*(m : ℝ)/3 + (tm m : ℝ)|
        ≤ |(Sv m : ℝ) - (2 : ℝ)*(m : ℝ)/3| + |(tm m : ℝ)| := abs_add_le _ _
      _ ≤ |(Sv m : ℝ) - (2 : ℝ)*(m : ℝ)/3| + 1 := by gcongr; rw [abs_of_nonneg ht0]; linarith
  have h4 : (|(Sv m : ℝ) - (2 : ℝ)*(m : ℝ)/3| + 1)/2 ≤ (((m.log2 : ℝ) + 1)/3 + 1)/2 := by gcongr
  have hp : (0 : ℝ) ≤ (m.log2 : ℝ) + 4 := by positivity
  have h5 : (((m.log2 : ℝ) + 1)/3 + 1)/2 ≤ ((m.log2 : ℝ) + 4)/3 := by linarith
  linarith

theorem Ov_eq_Xv (n : ℕ) : Ov n = Xv ((n+1)/2) := by
  have hf : (Finset.range n).filter (fun q => Ec q)
      = ((Finset.range ((n+1)/2)).filter (fun m => tm m = 0 ∧ tm (m+1) = 1)).image (fun m => 2*m) := by
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hq, hqE⟩
      obtain ⟨m, rfl⟩ := Ec_even q hqE
      have hm : m < (n+1)/2 := by omega
      exact ⟨m, ⟨hm, (Ec_two_mul m).mp hqE⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hmF⟩, rfl⟩
      exact ⟨by omega, (Ec_two_mul m).mpr hmF⟩
  have h1 : Ov n = ((Finset.range n).filter (fun q => Ec q)).card := by
    show (Finset.range n).sum (fun q => if Ec q then 1 else 0)
        = ((Finset.range n).filter (fun q => Ec q)).card
    exact (card_filter_ind (Finset.range n) (fun q => Ec q)).symm
  have h2 : Xv ((n+1)/2) = ((Finset.range ((n+1)/2)).filter (fun m => tm m = 0 ∧ tm (m+1) = 1)).card := by
    show (Finset.range ((n+1)/2)).sum (fun m => if tm m = 0 ∧ tm (m+1) = 1 then 1 else 0)
        = ((Finset.range ((n+1)/2)).filter (fun m => tm m = 0 ∧ tm (m+1) = 1)).card
    exact (card_filter_ind (Finset.range ((n+1)/2)) (fun m => tm m = 0 ∧ tm (m+1) = 1)).symm
  rw [h1, h2, hf, Finset.card_image_of_injective _ (fun a b hab => by
    have h2 : (2 : ℕ) * a = 2 * b := hab
    omega)]

lemma tendsto_of_abs_le {f : ℕ → ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |f n| ≤ e n) : Tendsto f atTop (𝓝 0) :=
  squeeze_zero h he

theorem sq_le_two_pow_aux : ∀ j : ℕ, (j + 4) * (j + 4) ≤ 2 ^ (j + 4) := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : ((j+1) + 4 : ℕ) = (j+4) + 1 := by omega
    rw [h1]
    have h2 : ((j+4) + 1) * ((j+4) + 1) = (j+4)*(j+4) + 2*(j+4) + 1 := by ring
    have h3 : (2 : ℕ) ^ ((j+4)+1) = 2 ^ (j+4) * 2 := by
      rw [Nat.pow_succ]
    have h4 : 4 ≤ j + 4 := by omega
    nlinarith [sq_le_two_pow_aux j]

theorem log2_sq_le (n : ℕ) (hn : 16 ≤ n) : (Nat.log2 n) * (Nat.log2 n) ≤ n := by
  have h4 : 4 ≤ Nat.log2 n := by
    have h16 : (16 : ℕ) = 2^4 := by norm_num
    rw [h16] at hn
    exact (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  have hle : (2 : ℕ) ^ (Nat.log2 n) ≤ n :=
    (Nat.le_log2 (by omega : n ≠ 0)).mp (Nat.le_refl (Nat.log2 n))
  have h2 : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
    intro k hk
    have h3 : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    obtain ⟨j, rfl⟩ := h3
    exact sq_le_two_pow_aux j
  calc (Nat.log2 n) * (Nat.log2 n) ≤ 2 ^ (Nat.log2 n) := h2 _ h4
    _ ≤ n := hle

theorem tendsto_log2_div : Tendsto (fun n : ℕ => ((Nat.log2 n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have hmain : ∀ᶠ n : ℕ in atTop, |((Nat.log2 n : ℕ) : ℝ)/n| ≤ 1 / Real.sqrt (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16] with n hn
    have hsq2 : ((Nat.log2 n : ℕ) : ℝ) * ((Nat.log2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast log2_sq_le n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by norm_cast; omega
    have hle : ((Nat.log2 n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), pow_two]
      exact hsq2
    have hnn : (0 : ℝ) ≤ ((Nat.log2 n : ℕ) : ℝ)/n := by positivity
    rw [abs_of_nonneg hnn]
    calc ((Nat.log2 n : ℕ) : ℝ)/n ≤ Real.sqrt (n : ℝ)/n := by gcongr
      _ = 1 / Real.sqrt (n : ℝ) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        rw [Real.mul_self_sqrt (by positivity)]
        ring
  refine tendsto_of_abs_le ?_ hmain
  · have h1 : Tendsto (fun x : ℝ => (1 : ℝ)/x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop
    exact h1.comp h2

theorem tendsto_two_div : Tendsto (fun n : ℕ => ((2 : ℕ) : ℝ) / n) atTop (𝓝 0) :=
  (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).div_atTop
    tendsto_natCast_atTop_atTop

theorem tendsto_log2_shift : Tendsto (fun n : ℕ => ((Nat.log2 (n+2) : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((Nat.log2 (n+2) : ℕ) : ℝ) / ((n+2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_log2_div.comp (show Tendsto (fun n : ℕ => n+2) atTop atTop from by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      use b
      intro n hn
      omega)
  have hb : ∀ᶠ n : ℕ in atTop, |((Nat.log2 (n+2) : ℕ) : ℝ)/n| ≤
      2 * |((Nat.log2 (n+2) : ℕ) : ℝ)/((n+2 : ℕ) : ℝ)| := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by norm_cast; omega
    have h2 : (0 : ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    have h3 : ((n : ℝ) + 2 = ((n+2 : ℕ) : ℝ)) := by norm_cast
    have hnonneg : (0 : ℝ) ≤ ((Nat.log2 (n+2) : ℕ) : ℝ)/n := by positivity
    have hnonneg2 : (0 : ℝ) ≤ ((Nat.log2 (n+2) : ℕ) : ℝ)/((n+2 : ℕ) : ℝ) := by positivity
    rw [abs_of_nonneg hnonneg, abs_of_nonneg hnonneg2]
    have hle : (1 : ℝ)/(n : ℝ) ≤ 2/((n+2 : ℕ) : ℝ) := by
      have hnn2 : ((n+2 : ℕ) : ℝ) = (n : ℝ) + 2 := by norm_cast
      rw [hnn2]
      have hr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      field_simp
      linarith
    calc ((Nat.log2 (n+2) : ℕ) : ℝ)/n = ((Nat.log2 (n+2) : ℕ) : ℝ) * (1/(n : ℝ)) := by ring
      _ ≤ ((Nat.log2 (n+2) : ℕ) : ℝ) * (2/((n+2 : ℕ) : ℝ)) := by gcongr
      _ = 2 * (((Nat.log2 (n+2) : ℕ) : ℝ)/((n+2 : ℕ) : ℝ)) := by ring
  have h2 : Tendsto (fun n : ℕ => 2 * |((Nat.log2 (n+2) : ℕ) : ℝ)/((n+2 : ℕ) : ℝ)|)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul h1.abs
    convert h using 1
    · norm_num
  exact tendsto_of_abs_le h2 hb

theorem Ov_real_bound (n : ℕ) :
    |(Ov n : ℝ) - (n : ℝ)/6| ≤ ((Nat.log2 (n+2) : ℕ) : ℝ) + 3 := by
  have h1 : (Ov n : ℝ) = (Xv ((n+1)/2) : ℝ) := by
    norm_cast
    rw [Ov_eq_Xv]
  rw [h1]
  set m := (n+1)/2 with hm
  have h2 := Xv_real_bound m
  have h3 : (2 * m : ℕ) ≤ n + 1 := by omega
  have h4 : n ≤ 2 * m := by omega
  have hcm : ((2*m : ℕ) : ℝ) = (m : ℝ) * 2 := by push_cast; ring
  have hc3 : (m : ℝ) * 2 ≤ (n : ℝ) + 1 := by
    have := h3
    linarith [show ((2*m : ℕ) : ℝ) ≤ (n : ℝ) + 1 from by exact_mod_cast this, hcm]
  have hc4 : (n : ℝ) ≤ (m : ℝ) * 2 := by
    have := h4
    linarith [show (n : ℝ) ≤ ((2*m : ℕ) : ℝ) from by exact_mod_cast this, hcm]
  have h5 : |(m : ℝ)/3 - (n : ℝ)/6| ≤ 1/6 := by
    rw [abs_le]
    constructor <;> linarith
  have h6 : |(Xv m : ℝ) - (n : ℝ)/6|
      ≤ |(Xv m : ℝ) - (m : ℝ)/3| + |(m : ℝ)/3 - (n : ℝ)/6| := by
    have h61 : (Xv m : ℝ) - (n : ℝ)/6 = ((Xv m : ℝ) - (m : ℝ)/3) + ((m : ℝ)/3 - (n : ℝ)/6) := by ring
    rw [h61]
    exact abs_add_le _ _
  have h7 : ((Nat.log2 m : ℕ) : ℝ) + 4 ≤ ((Nat.log2 (n+2) : ℕ) : ℝ) + 4 := by
    have hmc : m ≤ n + 2 := by omega
    have h71 : Nat.log2 m ≤ Nat.log2 (n+2) := log2_le_log2 hmc
    have h72 : ((Nat.log2 m : ℕ) : ℝ) ≤ ((Nat.log2 (n+2) : ℕ) : ℝ) := by exact_mod_cast h71
    linarith
  have h8 : |(Xv m : ℝ) - (m : ℝ)/3| ≤ ((Nat.log2 m : ℕ) : ℝ)/3 + 4/3 := by
    have := h2
    linarith
  linarith

theorem tendsto_Ov : Tendsto (fun n : ℕ => (Ov n : ℝ) / n) atTop (𝓝 (1/6)) := by
  have he : Tendsto (fun n : ℕ => (((Nat.log2 (n+2) : ℕ) : ℝ) + 3) / (n : ℝ)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (3 : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3)).div_atTop
        tendsto_natCast_atTop_atTop
    have h4 : Tendsto (fun n : ℕ => ((Nat.log2 (n+2) : ℕ) : ℝ)/(n : ℝ) + (3 : ℝ)/(n : ℝ))
        atTop (𝓝 (0 + 0)) := tendsto_log2_shift.add h3
    convert h4 using 1
    · funext n
      rw [add_div]
    · norm_num
  refine tendsto_of_abs_sub_le he ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < (n : ℝ) := by positivity
  have h := Ov_real_bound n
  have h2 : (Ov n : ℝ)/n - 1/6 = ((Ov n : ℝ) - (n : ℝ)/6)/n := by field_simp
  rw [h2, abs_div, abs_of_nonneg (le_of_lt hn')]
  gcongr

-- The scan -------------------------------------------------------------------

def trP (i : ℕ) : ℕ := if Ec (pos i) then 1 else 0
/-- number of replacements among the first `k` output letters -/
def Rv (k : ℕ) : ℕ := (Finset.range k).sum trP
/-- number of ones among the first `k` letters of `w` -/
def Wv (k : ℕ) : ℕ := Nat.count (fun i => w i = 1) k

theorem exists_pos_eq (q : ℕ) : ∀ k : ℕ, Ec q → q < pos k → ∃ i < k, pos i = q := by
  intro k
  induction k with
  | zero =>
    intro hq hk
    rw [pos_zero] at hk
    omega
  | succ k ih =>
    intro hq hk
    rcases Nat.lt_or_ge q (pos k) with h | h
    · obtain ⟨i, hi, rfl⟩ := ih hq h
      exact ⟨i, by omega, rfl⟩
    · by_cases hE : Ec (pos k)
      · have h2 := pos_succ_Ec k hE
        have hq2 : q = pos k := by
          by_contra hc
          have h3 : pos k < q := by omega
          have h4 := Ec_gap (pos k) q hE hq h3
          omega
        exact ⟨k, by omega, hq2.symm⟩
      · have h2 := pos_succ_not k hE
        have hq2 : q = pos k := by omega
        rw [hq2] at hq
        exact absurd hq hE

theorem Rv_eq_Ov (k : ℕ) : Rv k = Ov (pos k) := by
  have hset : ((Finset.range k).filter (fun i => Ec (pos i))).image pos =
      (Finset.range (pos k)).filter (fun q => Ec q) := by
    apply Finset.ext
    intro q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hE⟩, rfl⟩
      exact ⟨pos_lt hi, hE⟩
    · rintro ⟨hq, hE⟩
      obtain ⟨i, hi, rfl⟩ := exists_pos_eq q k hE hq
      exact ⟨i, ⟨hi, hE⟩, rfl⟩
  have h1 : Rv k = ((Finset.range k).filter (fun i => Ec (pos i))).card := by
    show (Finset.range k).sum (fun i => if Ec (pos i) then 1 else 0)
        = ((Finset.range k).filter (fun i => Ec (pos i))).card
    exact (card_filter_ind (Finset.range k) (fun i => Ec (pos i))).symm
  have h2 : Ov (pos k) = ((Finset.range (pos k)).filter (fun q => Ec q)).card := by
    show (Finset.range (pos k)).sum (fun q => if Ec q then 1 else 0)
        = ((Finset.range (pos k)).filter (fun q => Ec q)).card
    exact (card_filter_ind (Finset.range (pos k)) (fun q => Ec q)).symm
  rw [h1, h2]
  rw [← hset]
  exact (Finset.card_image_of_injective _ pos_injective).symm

theorem Rv_succ (k : ℕ) : Rv (k+1) = Rv k + (if Ec (pos k) then 1 else 0) := by
  show (Finset.range (k+1)).sum trP = (Finset.range k).sum trP + trP k
  rw [Finset.sum_range_succ]

theorem pos_eq_Rv (k : ℕ) : pos k = k + 3 * Rv k := by
  induction k with
  | zero => simp [pos_zero, Rv]
  | succ k ih =>
    rcases Classical.em (Ec (pos k)) with h | h
    · rw [pos_succ_Ec k h, Rv_succ, if_pos h, ih]
      ring
    · rw [pos_succ_not k h, Rv_succ, if_neg h, ih]
      ring

theorem Av_step_Ec (k : ℕ) (h : Ec (pos k)) : Av (pos (k+1)) = Av (pos k) + 2 := by
  rw [pos_succ_Ec k h]
  have h1 : Av (pos k) + (Finset.Ico (pos k) (pos k + 4)).sum tm = Av (pos k + 4) := by
    show (Finset.range (pos k)).sum tm + (Finset.Ico (pos k) (pos k + 4)).sum tm
        = (Finset.range (pos k + 4)).sum tm
    rw [Finset.sum_range_add_sum_Ico tm (by omega : pos k ≤ pos k + 4)]
  rw [← h1]
  have h2 : Finset.Ico (pos k) (pos k + 4) = {pos k, pos k+1, pos k+2, pos k+3} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [h2]
  obtain ⟨h0, h1a, h1b, h3⟩ := h
  simp [h0, h1a, h1b, h3]
  <;> omega

theorem Av_step_not (k : ℕ) (h : ¬ Ec (pos k)) : Av (pos (k+1)) = Av (pos k) + tm (pos k) := by
  rw [pos_succ_not k h]
  show (Finset.range (pos k + 1)).sum tm = (Finset.range (pos k)).sum tm + tm (pos k)
  rw [Finset.sum_range_succ]

theorem Wv_succ (k : ℕ) : Wv (k+1) = Wv k + (if w k = 1 then 1 else 0) :=
  Nat.count_succ _ k

theorem Wv_add_Rv (k : ℕ) : Wv k + Rv k = Av (pos k) := by
  induction k with
  | zero => simp [Wv, Rv, Av, pos_zero]
  | succ k ih =>
    rcases Classical.em (Ec (pos k)) with h | h
    · rw [Wv_succ, Rv_succ, if_pos h, Av_step_Ec k h]
      have hw : w k = 1 := w_eq_Ec k h
      rw [if_pos hw]
      omega
    · rw [Wv_succ, Rv_succ, if_neg h, Av_step_not k h]
      have hw : w k = tm (pos k) := w_eq_not k h
      have ht := tm_le_one (pos k)
      by_cases h2 : tm (pos k) = 1
      · rw [hw, h2]
        norm_num
        omega
      · have h3 : tm (pos k) = 0 := by omega
        rw [hw, h3]
        norm_num
        omega

-- asymptotics of the scan ----------------------------------------------------

theorem tendsto_pos_atTop : Tendsto pos atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  use b
  intro k hk
  exact le_trans hk (pos_le_self k)

theorem tendsto_pos_div : Tendsto (fun k : ℕ => (pos k : ℝ) / k) atTop (𝓝 2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (1/12 : ℝ) (ε/48) with hδ
  have hδ0 : (0 : ℝ) < δ := by
    rw [hδ]
    positivity
  have hδ12 : δ ≤ (1/12 : ℝ) := by rw [hδ]; exact min_le_left _ _
  have hδε : δ ≤ ε/48 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_Ov δ (by linarith)
  use max N 1
  intro k hk
  have hkn : N ≤ k := by
    have h1 : N ≤ max N 1 := le_max_left _ _
    omega
  have hk1 : (1 : ℕ) ≤ k := by
    have h2 : (1 : ℕ) ≤ max N 1 := le_max_right _ _
    omega
  have hpke : (pos k : ℝ) = (k : ℝ) + 3 * (Ov (pos k) : ℝ) := by
    have h5 : pos k = k + 3 * Ov (pos k) := by
      rw [← Rv_eq_Ov, pos_eq_Rv]
    exact_mod_cast h5
  have hkk : (k : ℕ) ≤ pos k := pos_le_self k
  have hp0 : (0 : ℝ) < (pos k : ℝ) := by
    norm_cast
    omega
  have h1 : |((Ov (pos k) : ℝ) / (pos k : ℝ)) - 1/6| < δ :=
    hN (pos k) (by omega)
  rw [abs_lt] at h1
  obtain ⟨hl, hr⟩ := h1
  have hl2 : ((1/6 : ℝ) - δ) * (pos k : ℝ) < (Ov (pos k) : ℝ) :=
    (lt_div_iff₀ hp0).mp (by linarith)
  have hr2 : (Ov (pos k) : ℝ) < ((1/6 : ℝ) + δ) * (pos k : ℝ) :=
    (div_lt_iff₀ hp0).mp (by linarith)
  have hA : (0 : ℝ) < 1/2 - 3*δ := by linarith [hδ12]
  have hB : (0 : ℝ) < 1/2 + 3*δ := by linarith [hδ0.le]
  have hup : (pos k : ℝ) * (1/2 - 3*δ) < (k : ℝ) := by linarith
  have hlo : (k : ℝ) < (pos k : ℝ) * (1/2 + 3*δ) := by linarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by norm_cast
  have h2 : (pos k : ℝ)/(k : ℝ) < 1/(1/2 - 3*δ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : 1/(1/2 + 3*δ) < (pos k : ℝ)/(k : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 : (1 : ℝ)/(1/2 - 3*δ) ≤ 2 + 24*δ :=
    (div_le_iff₀ hA).mpr (by nlinarith [hδ12])
  have h5 : (2 : ℝ) - (1 : ℝ)/(1/2 + 3*δ) ≤ 12*δ := by
    have h : (2 - 12*δ) * (1/2 + 3*δ) ≤ 1 := by nlinarith [hδ12]
    have h2 : (2 : ℝ) - 12*δ ≤ (1 : ℝ)/(1/2 + 3*δ) := (le_div_iff₀ hB).mpr h
    linarith
  have h8 : (2 : ℝ) - (pos k : ℝ)/(k : ℝ) < ε := by
    linarith [h3, h5, hδε]
  have h9 : (pos k : ℝ)/(k : ℝ) - 2 < ε := by
    linarith [h2, h4, hδε]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem tendsto_Wv : Tendsto (fun k : ℕ => (Wv k : ℝ) / k) atTop (𝓝 (2/3)) := by
  have hA : Tendsto (fun k : ℕ => (Av (pos k) : ℝ)/(pos k)) atTop (𝓝 (1/2)) :=
    tendsto_Av.comp tendsto_pos_atTop
  have hO : Tendsto (fun k : ℕ => (Ov (pos k) : ℝ)/(pos k)) atTop (𝓝 (1/6)) :=
    tendsto_Ov.comp tendsto_pos_atTop
  have hS : Tendsto (fun k : ℕ => ((Av (pos k) : ℝ) - (Ov (pos k) : ℝ))/(pos k))
      atTop (𝓝 (1/3)) := by
    have h := hA.sub hO
    convert h using 1
    · funext k
      rw [sub_div]
    · norm_num
  have hM : Tendsto (fun k : ℕ =>
      ((Av (pos k) : ℝ) - (Ov (pos k) : ℝ))/(pos k) * ((pos k : ℝ)/k)) atTop (𝓝 (2/3)) := by
    have h := hS.mul tendsto_pos_div
    convert h using 1
    · norm_num
  have heq : (fun k : ℕ => (Wv k : ℝ)/k) =ᶠ[atTop]
      (fun k => ((Av (pos k) : ℝ) - (Ov (pos k) : ℝ))/(pos k) * ((pos k : ℝ)/k)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by norm_cast; omega
    have hp0 : (pos k : ℝ) ≠ 0 := by
      have hps : (k : ℕ) ≤ pos k := pos_le_self k
      norm_cast
      omega
    have h5 : Wv k + Ov (pos k) = Av (pos k) := by
      rw [← Rv_eq_Ov, Wv_add_Rv]
    have h2 : (Wv k : ℝ) = (Av (pos k) : ℝ) - (Ov (pos k) : ℝ) := by
      have h6 : ((Wv k + Ov (pos k) : ℕ) : ℝ) = (Av (pos k) : ℝ) := by
        norm_cast
      push_cast at h6
      linarith
    calc (Wv k : ℝ)/k = ((Av (pos k) : ℝ) - (Ov (pos k) : ℝ))/k := by rw [h2]
      _ = ((Av (pos k) : ℝ) - (Ov (pos k) : ℝ))/(pos k) * ((pos k : ℝ)/(k : ℝ)) := by
        field_simp [hk0, hp0]
  exact hM.congr' heq.symm

-- Inverting the counting function -------------------------------------------
lemma tendsto_inverse {f g : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 c))
    (h1 : ∀ m, f (g m) = m)
    (h3 : ∀ n, f n ≤ n) :
    Tendsto (fun m : ℕ => (g m : ℝ) / m) atTop (𝓝 (1/c)) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  set δ := min (c/2) (c^2*ε/8) with hδ
  have hδ0 : (0 : ℝ) < δ := by
    rw [hδ]
    positivity
  have hδc : δ ≤ c/2 := by rw [hδ]; exact min_le_left _ _
  have hδe : δ ≤ c^2*ε/8 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨N, hN⟩ := h δ (by linarith)
  use max N 1
  intro m hm
  set k := g m with hk
  have hmk : m ≤ k := by
    have hle : f k ≤ k := h3 k
    have heq : f k = m := h1 m
    omega
  have hkN : N ≤ k := by omega
  have hm1 : (1 : ℕ) ≤ m := by
    have h1' : (1 : ℕ) ≤ max N 1 := le_max_right _ _
    omega
  have hk1 : (1 : ℕ) ≤ k := by omega
  have hk0 : (0 : ℝ) < (k : ℝ) := by
    have h1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have h1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hb := hN k hkN
  rw [Real.dist_eq, abs_lt] at hb
  have he : ((f k : ℝ)/(k : ℝ) - c) = ((m : ℝ)/(k : ℝ) - c) := by
    norm_cast
    rw [h1]
  rw [he] at hb
  have hl : (c - δ) * (k : ℝ) < (m : ℝ) :=
    (lt_div_iff₀ hk0).mp (by linarith only [hb.1])
  have hr : (m : ℝ) < (c + δ) * (k : ℝ) :=
    (div_lt_iff₀ hk0).mp (by linarith only [hb.2])
  have hcδ : (0 : ℝ) < c - δ := by linarith only [hδc, hc]
  have hcd : (0 : ℝ) < c + δ := by linarith only [hδ0, hc]
  have hlow : (1 : ℝ)/(c + δ) < (k : ℝ)/(m : ℝ) :=
    (div_lt_div_iff₀ hcd hm0).mpr (by nlinarith only [hr])
  have hup : (k : ℝ)/(m : ℝ) < (1 : ℝ)/(c - δ) :=
    (div_lt_div_iff₀ hm0 hcδ).mpr (by nlinarith only [hl])
  have h53 : (c*(c - δ) : ℝ) ≥ c^2/2 := by nlinarith only [hδc, hc.le]
  have hq : (c : ℝ)^2 ≤ c*(c+δ) := by nlinarith only [hc.le, hδ0.le]
  have e1 : (1 : ℝ)/c - (1 : ℝ)/(c+δ) = δ/(c*(c+δ)) := by
    field_simp
    ring
  have e2 : δ/(c*(c+δ)) ≤ δ/c^2 := by
    refine (div_le_div_iff₀ (by positivity : (0 : ℝ) < c*(c+δ)) (by positivity : (0 : ℝ) < c^2)).mpr ?_
    nlinarith only [hδ0.le, hq]
  have e3 : δ/c^2 ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < c^2)]
    nlinarith only [hδe, hε.le, hc.le]
  have f1 : (1 : ℝ)/(c-δ) - (1 : ℝ)/c = δ/(c*(c-δ)) := by
    field_simp
    ring
  have f2 : δ/(c*(c-δ)) ≤ δ/(c^2/2) := by
    refine (div_le_div_iff₀ (by positivity : (0 : ℝ) < c*(c-δ)) (by positivity : (0 : ℝ) < c^2/2)).mpr ?_
    nlinarith only [hδ0.le, h53]
  have f3 : δ/(c^2/2) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < c^2/2)]
    nlinarith only [hδe, hε.le, hc.le]
  have g1 : (1 : ℝ)/c - ε ≤ (k : ℝ)/(m : ℝ) := by linarith
  have g2 : (k : ℝ)/(m : ℝ) ≤ (1 : ℝ)/c + ε := by linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma nth_tendsto {p : ℕ → Prop} [DecidablePred p] {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => (Nat.nth p m : ℝ) / m) atTop (𝓝 (1/c)) := by
  have hinf : (Set.ofPred p).Infinite := by
    by_contra hnot
    have hF : (Set.ofPred p).Finite := Set.not_infinite.mp hnot
    have h2 : Tendsto (fun n : ℕ => ((hF.toFinset.card : ℕ) : ℝ) / n) atTop (𝓝 0) := by
      convert tendsto_one_div_nat.const_mul (hF.toFinset.card : ℝ) using 1
      · funext n
        ring
      · norm_num
    have h3 : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 0) := by
      refine tendsto_of_abs_sub_le h2 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hle : (Nat.count p n : ℝ) ≤ (hF.toFinset.card : ℝ) := by
        exact_mod_cast Nat.count_le_card hF n
      rw [sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.count p n : ℝ)/n)]
      gcongr
    have := tendsto_nhds_unique h h3
    linarith
  have h1 : ∀ m, Nat.count p (Nat.nth p m) = m := Nat.count_nth_of_infinite hinf
  have h3 : ∀ n, Nat.count p n ≤ n := fun n => Nat.count_le p
  exact tendsto_inverse hc h h1 h3

theorem tendsto_nth_one : Tendsto (fun m : ℕ => (Nat.nth (fun k => w k = 1) m : ℝ) / m)
    atTop (𝓝 (3/2)) := by
  have h0 : Tendsto (fun n : ℕ => (Nat.count (fun k => w k = 1) n : ℝ)/n) atTop (𝓝 (2/3)) := by
    show Tendsto (fun n : ℕ => (Wv n : ℝ)/n) atTop (𝓝 (2/3))
    exact tendsto_Wv
  have h1 := nth_tendsto (show (0 : ℝ) < 2/3 by norm_num) h0
  convert h1 using 1
  · norm_num

theorem tendsto_nth_shift : Tendsto (fun n : ℕ => ((Nat.nth (fun k => w k = 1) n : ℝ) + 1)/((n : ℝ) + 1))
    atTop (𝓝 (3/2)) := by
  have h1m : Tendsto (fun m : ℕ => (1 : ℝ)/((m : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_of_abs_le tendsto_one_div_nat ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hnn : (0 : ℝ) ≤ (1 : ℝ)/((m : ℝ) + 1) := by positivity
    rw [abs_of_nonneg hnn]
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmm : Tendsto (fun m : ℕ => (m : ℝ)/((m : ℝ) + 1)) atTop (𝓝 1) := by
    have heq : (fun m : ℕ => (m : ℝ)/((m : ℝ) + 1)) =
        (fun m : ℕ => (1 : ℝ) - (1 : ℝ)/((m : ℝ) + 1)) := by
      funext m
      field_simp
      linarith
    rw [heq]
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    convert hc.sub h1m using 1
    · norm_num
  have heq2 : (fun m : ℕ => ((Nat.nth (fun k => w k = 1) m : ℝ) + 1)/((m : ℝ) + 1)) =ᶠ[atTop]
      (fun m : ℕ => (Nat.nth (fun k => w k = 1) m : ℝ)/(m : ℝ) * ((m : ℝ)/((m : ℝ) + 1)) +
        (1 : ℝ)/((m : ℝ) + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by norm_cast; omega
    have h1 : ((m : ℝ) + 1 ≠ 0) := by positivity
    field_simp [hm0, h1]
  have hmain : Tendsto (fun m : ℕ => (Nat.nth (fun k => w k = 1) m : ℝ)/(m : ℝ) *
      ((m : ℝ)/((m : ℝ) + 1)) + (1 : ℝ)/((m : ℝ) + 1)) atTop (𝓝 (3/2)) := by
    have h := tendsto_nth_one.mul hmm
    have h2 := h.add h1m
    convert h2 using 1
    · norm_num
  exact hmain.congr' heq2.symm

theorem tendsto_a : Tendsto (fun n : ℕ => (OMA.S_oeis_a286066.a n : ℝ) / n) atTop (𝓝 (3/2)) := by
  have hcomp : Tendsto (fun n : ℕ => (n : ℕ) - 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    use b + 1
    intro n hn
    have : n ≥ b + 1 := hn
    have : (n : ℕ) - 1 ≥ b := by omega
    exact this
  have h1 : Tendsto (fun n : ℕ => ((Nat.nth (fun k => w k = 1) (n - 1) : ℝ) + 1)/(((n - 1 : ℕ) : ℝ) + 1))
      atTop (𝓝 (3/2)) := tendsto_nth_shift.comp hcomp
  have h2 : (fun n : ℕ => ((Nat.nth (fun k => w k = 1) (n - 1) : ℝ) + 1)/(((n - 1 : ℕ) : ℝ) + 1)) =ᶠ[atTop]
      (fun n : ℕ => ((Nat.nth (fun k => w k = 1) (n - 1) : ℝ) + 1)/(n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have h : (n - 1 : ℕ) + 1 = n := by omega
      norm_cast
    rw [this]
  have h3 : Tendsto (fun n : ℕ => ((Nat.nth (fun k => w k = 1) (n - 1) : ℝ) + 1)/(n : ℝ))
      atTop (𝓝 (3/2)) := h1.congr' h2
  have h4 : (fun n : ℕ => (OMA.S_oeis_a286066.a n : ℝ)/n) =ᶠ[atTop]
      (fun n : ℕ => ((Nat.nth (fun k => w k = 1) (n - 1) : ℝ) + 1)/(n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    show (((Nat.nth (fun k => w k = 1) (n - 1) + 1 : ℕ) : ℝ)/(n : ℝ)) =
        ((Nat.nth (fun k => w k = 1) (n - 1) : ℝ) + 1)/(n : ℝ)
    push_cast
    rfl
  exact h3.congr' h4.symm

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a286066.main := by
  exact OMA.Aux.tendsto_a
```
