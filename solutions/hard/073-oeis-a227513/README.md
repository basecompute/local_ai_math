# 073 · A227513: Round(-1/n + 1/log((2n+1)/(2n-1))).

- **Problem id:** `oeis-a227513` · **Tier:** hard · **Source:** OEIS conjectures — https://oeis.org/A227513
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a227513 (open at launch; first solved there 2026-11-28; reference proof 185 lines)
- **Exactly what the model saw:** [`problems/hard/073-oeis-a227513/`](../../../problems/hard/073-oeis-a227513/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

a(n) = 12*n^3 - round(9*n/5) (conjectured, based on computations by Peter J. C. Moses, Jul 14 2013). · a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) + a(n-5) - 3*a(n-6) + 3*a(n-7) - a(n-8) (conjectured; verified up to n = 100000 ). · G.f.: x*(10 + 62*x + 73*x^2 + 70*x^3 + 73*x^4 + 62*x^5 + 10*x^6)/((-1 + x)^4*(1 + x + x^2 + x^3 + x^4)) (conjectured).

## Lean target

`OMA.S_oeis_a227513.main` in `OMAStatements.S_oeis_a227513`:

```lean
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 12 * n ^ 3 - round (9 * n / 5 : ℚ)) ∧
      (∀ n : ℕ, 9 ≤ n → a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 5)
        - 3 * a (n - 6) + 3 * a (n - 7) - a (n - 8)) ∧
      PowerSeries.mk (fun n => if n = 0 then 0 else a n) *
          ((-1 + X) ^ 4 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : ℤ⟦X⟧) =
        X * (10 + 62 * X + 73 * X ^ 2 + 70 * X ^ 3 + 73 * X ^ 4 + 62 * X ^ 5 + 10 * X ^ 6)
```

## Outcome

**Solved** on attempt 3 of 3 (253,639 output tokens, proof).

Totals over all attempts: 3 attempt(s), 1,253,663 output tokens, 177,410,315 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 500,005 | 722,057 | 88,165,999 | 244 | 244 | 0 |
| 2 | token_budget | 500,019 | 710,788 | 63,508,869 | 214 | 218 | 0 |
| 3 | solved | 253,639 | 384,848 | 25,735,447 | 126 | 131 | 3 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a227513

open intervalIntegral Set MeasureTheory OMA.S_oeis_a227513

namespace Aux
open OMA.S_oeis_a227513

private lemma mem_uIcc0 (ht0 : (0:ℝ) ≤ t) {s : ℝ} (hs : s ∈ uIcc (0:ℝ) t) : 0 ≤ s ∧ s ≤ t := by
  rw [uIcc_of_le ht0] at hs
  exact hs

private lemma pow_ge_one (x : ℝ) (hx : 1 ≤ x) (k : ℕ) : (1:ℝ) ≤ x^k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; nlinarith [ih, hx]

private lemma powmono (x : ℝ) (hx : 1 ≤ x) {m n : ℕ} (h : m ≤ n) : x^m ≤ x^n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hm : (0:ℝ) ≤ x^m := pow_nonneg (by linarith) m
  calc x^(m+k) = x^m * x^k := pow_add x m k
    _ ≥ x^m * 1 := mul_le_mul_of_nonneg_left (pow_ge_one x hx k) hm
    _ = x^m := mul_one _

private lemma intI2 (t : ℝ) : IntervalIntegrable (fun s : ℝ => (2:ℝ) + (2:ℝ)*s^2 + (2:ℝ)*s^4) volume 0 t := by
  apply Continuous.intervalIntegrable
  continuity

private lemma intI3 (t : ℝ) : IntervalIntegrable (fun s : ℝ => (2:ℝ) + (2:ℝ)*s^2) volume 0 t := by
  apply Continuous.intervalIntegrable
  continuity

private lemma intI6 (t : ℝ) : IntervalIntegrable (fun s : ℝ => (2:ℝ)*s^6) volume 0 t := by
  apply Continuous.intervalIntegrable
  continuity

private lemma intI4 (t : ℝ) : IntervalIntegrable (fun s : ℝ => (2:ℝ)*s^4) volume 0 t := by
  apply Continuous.intervalIntegrable
  continuity

private lemma intIs (t : ℝ) : IntervalIntegrable (fun s : ℝ => (2:ℝ)*s^2) volume 0 t := by
  apply Continuous.intervalIntegrable
  continuity

private lemma intIc (t : ℝ) : IntervalIntegrable (fun s : ℝ => (2:ℝ)) volume 0 t := by
  apply Continuous.intervalIntegrable
  continuity

private lemma intI8 (t : ℝ) : IntervalIntegrable (fun s : ℝ => (8/3 : ℝ)*s^8) volume 0 t := by
  apply Continuous.intervalIntegrable
  continuity

lemma log_ratio_integral (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1/2) :
    Real.log ((1 + t) / (1 - t)) = ∫ s in (0:ℝ)..t, (2:ℝ)/(1 - s^2) := by
  have ht1' : t < 1 := by linarith
  have hf : IntervalIntegrable (fun s : ℝ => ((1:ℝ) + s)⁻¹) volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht0.le
      (ContinuousOn.inv₀ (f := fun x : ℝ => (1:ℝ) + x) (s := Icc (0:ℝ) t) ?_ ?_)
    · exact continuousOn_const.add continuousOn_id
    · intro s hs; linarith [hs.1, ht0]
  have hg : IntervalIntegrable (fun s : ℝ => ((1:ℝ) - s)⁻¹) volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht0.le
      (ContinuousOn.inv₀ (f := fun x : ℝ => (1:ℝ) - x) (s := Icc (0:ℝ) t) ?_ ?_)
    · exact continuousOn_const.sub continuousOn_id
    · intro s hs; linarith [hs.2, ht1']
  have h1 : ∫ s in (0:ℝ)..t, ((1:ℝ) + s)⁻¹ = Real.log (1 + t) := by
    rw [integral_comp_add_left (f := fun x : ℝ => x⁻¹) (d := (1:ℝ))]
    simp only [add_zero]
    rw [integral_inv_of_pos (a := (1:ℝ)) (b := (1:ℝ) + t) zero_lt_one (by linarith)]
    rw [div_one]
  have h2 : ∫ s in (0:ℝ)..t, ((1:ℝ) - s)⁻¹ = -Real.log (1 - t) := by
    rw [integral_comp_sub_left (f := fun x : ℝ => x⁻¹) (d := (1:ℝ))]
    simp only [sub_zero]
    rw [integral_inv_of_pos (a := (1:ℝ) - t) (b := (1:ℝ)) (by linarith) zero_lt_one]
    rw [Real.log_div (by norm_num) (by linarith), Real.log_one]
    ring
  have h3 : (1:ℝ) + t ≠ 0 := by linarith
  have h4 : (1:ℝ) - t ≠ 0 := by linarith
  calc Real.log ((1 + t) / (1 - t))
      = Real.log (1 + t) - Real.log (1 - t) := Real.log_div h3 h4
    _ = (∫ s in (0:ℝ)..t, ((1:ℝ) + s)⁻¹) + (∫ s in (0:ℝ)..t, ((1:ℝ) - s)⁻¹) := by
        rw [← h1, h2]; ring
    _ = ∫ s in (0:ℝ)..t, (((1:ℝ) + s)⁻¹ + ((1:ℝ) - s)⁻¹) := (intervalIntegral.integral_add hf hg).symm
    _ = ∫ s in (0:ℝ)..t, (2:ℝ)/(1 - s^2) := intervalIntegral.integral_congr (fun s hs => by
          obtain ⟨hs1, hs2⟩ := mem_uIcc0 ht0.le hs
          have h1s : (1:ℝ) - s ≠ 0 := by linarith [hs2, ht1]
          have h2s : (1:ℝ) + s ≠ 0 := by linarith
          have h3s : (1:ℝ) - s^2 ≠ 0 := by nlinarith
          field_simp
          ring)

private lemma hpoly (t : ℝ) : ∫ s in (0:ℝ)..t, (2:ℝ)*(1 + s^2 + s^4 + s^6)
      = 2*(t + t^3/3 + t^5/5 + t^7/7) := by
  have e1 : (fun s : ℝ => (2:ℝ)*(1 + s^2 + s^4 + s^6))
      = (fun s : ℝ => (2:ℝ) + (2:ℝ)*s^2 + (2:ℝ)*s^4 + (2:ℝ)*s^6) := by
    funext s; ring
  have hA : ∫ s in (0:ℝ)..t, (2:ℝ) = (2:ℝ)*t := by rw [intervalIntegral.integral_const]; ring
  have hB : ∫ s in (0:ℝ)..t, (2:ℝ)*s^2 = (2:ℝ)*t^3/3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring_nf
  have hC : ∫ s in (0:ℝ)..t, (2:ℝ)*s^4 = (2:ℝ)*t^5/5 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring_nf
  have hD : ∫ s in (0:ℝ)..t, (2:ℝ)*s^6 = (2:ℝ)*t^7/7 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring_nf
  rw [e1]
  rw [intervalIntegral.integral_add (intI2 t) (intI6 t),
      intervalIntegral.integral_add (intI3 t) (intI4 t),
      intervalIntegral.integral_add (intIc t) (intIs t)]
  rw [hA, hB, hC, hD]
  ring

private lemma hint9 (t : ℝ) : ∫ s in (0:ℝ)..t, (8/3 : ℝ)*s^8 = (8/27)*t^9 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring_nf

lemma log_taylor_bounds (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1/2) :
    2*(t + t^3/3 + t^5/5 + t^7/7) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2*(t + t^3/3 + t^5/5 + t^7/7) + (8/27)*t^9 := by
  rw [log_ratio_integral t ht0 ht1]
  have hI1 : IntervalIntegrable (fun s : ℝ => (2:ℝ)/(1 - s^2)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht0.le
      (ContinuousOn.div continuousOn_const (continuousOn_const.sub (continuousOn_id.pow 2)) ?_)
    intro s hs
    have : (1:ℝ) - s^2 > 0 := by nlinarith [hs.1, hs.2, ht1]
    linarith
  have hI2 : IntervalIntegrable (fun s : ℝ => (2:ℝ)*(1 + s^2 + s^4 + s^6)) volume 0 t := by
    apply Continuous.intervalIntegrable
    continuity
  have hI3 : IntervalIntegrable (fun s : ℝ => (2:ℝ)*(1 + s^2 + s^4 + s^6) + (8/3:ℝ)*s^8)
      volume 0 t := by
    apply IntervalIntegrable.add hI2
    apply Continuous.intervalIntegrable
    continuity
  constructor
  · rw [← hpoly]
    refine integral_mono_on ht0.le hI2 hI1 (fun s hs => ?_)
    have hden : (0:ℝ) < 1 - s^2 := by nlinarith [hs.1, hs.2, ht1]
    rw [le_div_iff₀ hden]
    have h8 : (0:ℝ) ≤ s^8 := pow_nonneg hs.1 8
    nlinarith [sq_nonneg (s^2), sq_nonneg (s^4)]
  · rw [← hpoly, ← hint9, ← intervalIntegral.integral_add hI2 (intI8 t)]
    refine integral_mono_on ht0.le hI1 hI3 (fun s hs => ?_)
    have hden : (0:ℝ) < 1 - s^2 := by nlinarith [hs.1, hs.2, ht1]
    rw [div_le_iff₀ hden]
    have hs2 : (s:ℝ)^2 ≤ 1/4 := by nlinarith [hs.1, hs.2, ht1]
    have h8 : (0:ℝ) ≤ s^8 := pow_nonneg hs.1 8
    have h10 : (s:ℝ)^10 = s^8 * s^2 := by ring
    have hne : (8/3:ℝ)*s^10 ≤ (2/3:ℝ)*s^8 := by
      rw [h10]; nlinarith
    nlinarith [sq_nonneg (s^2), sq_nonneg (s^4)]

lemma g_bounds (x : ℝ) (hx : 1 ≤ x) :
    (5040*x^4 + 756*x^2 + 135)/(60480*x^7) ≤ Real.log ((2*x+1)/(2*x-1)) - 1/x ∧
    Real.log ((2*x+1)/(2*x-1)) - 1/x ≤ (5040*x^6 + 756*x^4 + 135*x^2 + 35)/(60480*x^9) := by
  set t : ℝ := 1/(2*x) with htdef
  have ht0 : 0 < t := by
    rw [htdef]
    positivity
  have ht1 : t ≤ 1/2 := by
    rw [htdef]
    have : (0:ℝ) < 2*x := by linarith
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*x)]
    nlinarith
  obtain ⟨h1, h2⟩ := log_taylor_bounds t ht0 ht1
  have hx0 : (x:ℝ) ≠ 0 := by linarith
  have hx1 : (2:ℝ)*x - 1 ≠ 0 := by
    have : (1:ℝ) ≤ x := hx
    nlinarith
  have h1t : (1:ℝ) - t ≠ 0 := by
    rw [htdef]
    have h2 : (1:ℝ)/(2*x) < 1 := by
      apply (div_lt_one (by positivity)).mpr
      nlinarith
    linarith
  have heq : (2*x+1)/(2*x-1) = (1+t)/(1-t) := by
    rw [htdef]
    field_simp
  have hlog : Real.log ((2*x+1)/(2*x-1)) = Real.log ((1+t)/(1-t)) := by rw [heq]
  have e1 : 2*(t + t^3/3 + t^5/5 + t^7/7) - 1/x = (5040*x^4 + 756*x^2 + 135)/(60480*x^7) := by
    rw [htdef]
    field_simp
    ring
  have e2 : (8/27 : ℝ)*t^9 = 1/(1728*x^9) := by
    rw [htdef]
    field_simp
    ring
  have e3 : (5040*x^4 + 756*x^2 + 135)/(60480*x^7) + 1/(1728*x^9)
      = (5040*x^6 + 756*x^4 + 135*x^2 + 35)/(60480*x^9) := by
    field_simp
    ring
  constructor <;> linarith

lemma key_bound (x : ℝ) (hx : 1 ≤ x) :
    (12*x^3 - (9/5)*x - 1/(10*x) ≤ 1/(Real.log ((2*x+1)/(2*x-1)) - 1/x)) ∧
    (1/(Real.log ((2*x+1)/(2*x-1)) - 1/x) ≤ 12*x^3 - (9/5)*x) := by
  obtain ⟨hL, hU⟩ := g_bounds x hx
  have hx0 : (x:ℝ) ≠ 0 := by linarith
  have hL0 : (0:ℝ) < (5040*x^4 + 756*x^2 + 135)/(60480*x^7) := by positivity
  have hg0 : 0 < Real.log ((2*x+1)/(2*x-1)) - 1/x := lt_of_lt_of_le hL0 hL
  have hNU : (0:ℝ) < 5040*x^6 + 756*x^4 + 135*x^2 + 35 := by positivity
  have hNL : (0:ℝ) < 5040*x^4 + 756*x^2 + 135 := by positivity
  have hx2 : (1:ℝ) ≤ x^2 := by
    have := powmono x hx (show (0:ℕ) ≤ 2 by norm_num)
    simpa using this
  have hx3 : (x:ℝ) ≤ x^3 := by
    calc x = x^1 := by rw [pow_one]
      _ ≤ x^3 := powmono x hx (by norm_num)
  have hx4 : (0:ℝ) ≤ x^4 := by positivity
  have hx6 : (0:ℝ) ≤ x^6 := by positivity
  have hp46 : (x:ℝ)^4 ≤ x^6 := powmono x hx (by norm_num)
  have hp24 : (x:ℝ)^2 ≤ x^4 := powmono x hx (by norm_num)
  refine ⟨?_, ?_⟩
  · have h1 : 1/(Real.log ((2*x+1)/(2*x-1)) - 1/x)
        ≥ (60480*x^9)/(5040*x^6 + 756*x^4 + 135*x^2 + 35) := by
      have hu : (0:ℝ) < (5040*x^6 + 756*x^4 + 135*x^2 + 35)/(60480*x^9) := by positivity
      have : (1:ℝ)/((5040*x^6 + 756*x^4 + 135*x^2 + 35)/(60480*x^9))
          = (60480*x^9)/(5040*x^6 + 756*x^4 + 135*x^2 + 35) := by field_simp
      rw [← this]
      exact one_div_le_one_div_of_le hg0 hU
    have hT : 12*x^3 - (9/5)*x - 1/(10*x) = (120*x^4 - 18*x^2 - 1)/(10*x) := by
      field_simp
      ring
    have h2 : (120*x^4 - 18*x^2 - 1)/(10*x) ≤ (60480*x^9)/(5040*x^6 + 756*x^4 + 135*x^2 + 35) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (60480:ℝ)*x^9*(10*x)
          = (120*x^4 - 18*x^2 - 1)*(5040*x^6 + 756*x^4 + 135*x^2 + 35)
            + (2448*x^6 - 1014*x^4 + 765*x^2 + 35) := by ring
      nlinarith
    rw [hT] at *
    linarith
  · have h1 : 1/(Real.log ((2*x+1)/(2*x-1)) - 1/x)
        ≤ (60480*x^7)/(5040*x^4 + 756*x^2 + 135) := by
      have hL' : (5040*x^4 + 756*x^2 + 135)/(60480*x^7) ≤ Real.log ((2*x+1)/(2*x-1)) - 1/x := hL
      have hl : (0:ℝ) < (5040*x^4 + 756*x^2 + 135)/(60480*x^7) := by positivity
      have : (1:ℝ)/((5040*x^4 + 756*x^2 + 135)/(60480*x^7))
          = (60480*x^7)/(5040*x^4 + 756*x^2 + 135) := by field_simp
      rw [← this]
      exact one_div_le_one_div_of_le hl hL'
    have h2 : (60480*x^7)/(5040*x^4 + 756*x^2 + 135) ≤ 12*x^3 - (9/5)*x := by
      rw [div_le_iff₀ hNL]
      have : (12*x^3 - (9/5)*x)*(5040*x^4 + 756*x^2 + 135)
          = 60480*x^7 + (1296*x^3 - 1215*x)/5 := by ring
      nlinarith
    linarith




private lemma strictMonoQR : StrictMono (algebraMap ℚ ℝ) :=
  fun a b hab => by
    change (a:ℝ) < (b:ℝ)
    exact Rat.cast_lt.mpr hab

lemma round_cast (n : ℕ) :
    ((round (9*(n:ℚ)/5) : ℤ) : ℝ) = round ((9:ℝ)*(n:ℝ)/5) := by
  have h1 : (((9:ℚ)*(n:ℚ)/5 : ℚ) : ℝ) = (9:ℝ)*(n:ℝ)/5 := by push_cast; ring
  rw [← h1]
  have h2 : round ((9:ℚ)*(n:ℚ)/5) = round (((9:ℚ)*(n:ℚ)/5 : ℚ) : ℝ) :=
    (Int.map_round (algebraMap ℚ ℝ) strictMonoQR _).symm
  rw [h2]

lemma round_diff (n : ℕ) (x : ℝ) (hxdef : x = (n : ℝ)) :
    |((9:ℝ)*x/5) - ((round (9*(n:ℚ)/5) : ℤ) : ℝ)| ≤ (2:ℝ)/5 := by
  subst hxdef
  have hmin : (min ((9*n)%5) (5 - (9*n)%5) : ℕ) ≤ 2 := by
    have hm : (9*n) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    omega
  have h := abs_sub_round_div_natCast_eq (m := 9*n) (n := 5) (α := ℝ)
  have h3 : (((min ((9*n)%5) (5 - (9*n)%5) : ℕ) : ℝ)/5) ≤ (2:ℝ)/5 := by
    have : ((min ((9*n)%5) (5 - (9*n)%5) : ℕ) : ℝ) ≤ 2 := by norm_cast
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have key : (9:ℝ)*(n:ℝ)/5 = ((9*n : ℕ) : ℝ)/5 := by push_cast; ring
  rw [key, round_cast, key]
  exact h.trans_le h3

lemma closed_form (n : ℕ) (hn : 1 ≤ n) :
    a n = 12*n^3 - round (9*(n:ℚ)/5) := by
  set x : ℝ := (n : ℝ) with hxdef
  have hx : 1 ≤ x := by rw [hxdef]; exact mod_cast hn
  obtain ⟨hb1, hb2⟩ := key_bound x hx
  have hx10 : (1:ℝ)/(10*x) ≤ (1:ℝ)/10 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hd : |((9:ℝ)*x/5) - ((round (9*(n:ℚ)/5) : ℤ) : ℝ)| ≤ (2:ℝ)/5 := round_diff n x hxdef
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  have hkey : (round (1/(Real.log ((2*x+1)/(2*x-1)) - 1/x)) : ℤ)
      = 12*n^3 - round (9*(n:ℚ)/5) := by
    refine round_eq_iff.mpr (Set.mem_Ico.mpr ⟨?_, ?_⟩)
    · push_cast
      rw [← hxdef]
      linarith
    · push_cast
      rw [← hxdef]
      linarith
  simpa only [a, hxdef] using hkey


private def Ef2 (x : ℚ) : ℚ := round (9*x/5) - 9*x/5

private lemma Ef2_periodic (x : ℚ) : Ef2 (x + 5) = Ef2 x := by
  show round ((9:ℚ)*(x+5)/5) - (9:ℚ)*(x+5)/5 = round (9*x/5) - 9*x/5
  have h1 : ((9:ℚ)*(x+5)/5) = (9*x/5) + 9 := by ring
  have h2 : round ((9*x/5) + 9) = round (9*x/5) + (9 : ℤ) := round_add_intCast _ _
  rw [h1, h2]
  push_cast
  ring

private lemma Ef2_sub5 (x : ℚ) : Ef2 (x - 5) = Ef2 x := by
  rw [← Ef2_periodic (x - 5)]
  congr 1
  ring

private lemma aA (k : ℕ) : a k = 12*k^3 - round (9*(k:ℚ)/5) := by
  cases k with
  | zero =>
      have h0 : a 0 = 0 := by norm_num [a]
      have h1 : ((round (9*((0:ℕ):ℚ)/5) : ℤ) = 0) := by norm_num [round]
      simp [h0, h1]
  | succ k => exact closed_form (k+1) (by omega)

lemma hk (k : ℕ) : (a k : ℚ) = 12*((k : ℚ))^3 - (9:ℚ)*(k:ℚ)/5 - Ef2 (k : ℚ) := by
  rw [aA k]
  show ((12*k^3 - round (9*(k:ℚ)/5) : ℤ) : ℚ) = _
  push_cast
  simp only [Ef2]
  ring

lemma recurrence (n : ℕ) (hn : 9 ≤ n) :
    a n = 3 * a (n-1) - 3 * a (n-2) + a (n-3) + a (n-5) - 3 * a (n-6) + 3 * a (n-7) - a (n-8) := by
  refine (Int.cast_inj (α := ℚ)).mp ?_
  push_cast
  rw [hk n, hk (n-1), hk (n-2), hk (n-3), hk (n-5), hk (n-6), hk (n-7), hk (n-8)]
  have h1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [← Nat.sub_add_cancel (show (1:ℕ) ≤ n by omega)]
    push_cast; ring
  have h2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [← Nat.sub_add_cancel (show (2:ℕ) ≤ n by omega)]
    push_cast; ring
  have h3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
    rw [← Nat.sub_add_cancel (show (3:ℕ) ≤ n by omega)]
    push_cast; ring
  have h5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by
    rw [← Nat.sub_add_cancel (show (5:ℕ) ≤ n by omega)]
    push_cast; ring
  have h6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by
    rw [← Nat.sub_add_cancel (show (6:ℕ) ≤ n by omega)]
    push_cast; ring
  have h7 : ((n - 7 : ℕ) : ℚ) = (n : ℚ) - 7 := by
    rw [← Nat.sub_add_cancel (show (7:ℕ) ≤ n by omega)]
    push_cast; ring
  have h8 : ((n - 8 : ℕ) : ℚ) = (n : ℚ) - 8 := by
    rw [← Nat.sub_add_cancel (show (8:ℕ) ≤ n by omega)]
    push_cast; ring
  rw [h1, h2, h3, h5, h6, h7, h8]
  set x : ℚ := (n : ℚ)
  have hP : 12*x^3 - (9:ℚ)*x/5
      = 3*(12*(x-1)^3 - (9:ℚ)*(x-1)/5) - 3*(12*(x-2)^3 - (9:ℚ)*(x-2)/5)
        + (12*(x-3)^3 - (9:ℚ)*(x-3)/5) + (12*(x-5)^3 - (9:ℚ)*(x-5)/5)
        - 3*(12*(x-6)^3 - (9:ℚ)*(x-6)/5) + 3*(12*(x-7)^3 - (9:ℚ)*(x-7)/5)
        - (12*(x-8)^3 - (9:ℚ)*(x-8)/5) := by ring
  have he5 : Ef2 (x - 5) = Ef2 x := Ef2_sub5 x
  have he6 : Ef2 (x - 6) = Ef2 (x - 1) := by
    rw [show (x - 6 : ℚ) = (x - 1) - 5 by ring, Ef2_sub5]
  have he7 : Ef2 (x - 7) = Ef2 (x - 2) := by
    rw [show (x - 7 : ℚ) = (x - 2) - 5 by ring, Ef2_sub5]
  have he8 : Ef2 (x - 8) = Ef2 (x - 3) := by
    rw [show (x - 8 : ℚ) = (x - 3) - 5 by ring, Ef2_sub5]
  have hE : Ef2 x = 3*Ef2 (x-1) - 3*Ef2 (x-2) + Ef2 (x-3) + Ef2 (x-5) - 3*Ef2 (x-6)
      + 3*Ef2 (x-7) - Ef2 (x-8) := by
    rw [← he5, ← he6, ← he7, ← he8]
    ring
  apply eq_of_sub_eq_zero
  have hgrp : (12*x^3 - (9:ℚ)*x/5 - Ef2 x)
      - (3*(12*(x-1)^3 - (9:ℚ)*(x-1)/5 - Ef2 (x-1))
        - 3*(12*(x-2)^3 - (9:ℚ)*(x-2)/5 - Ef2 (x-2))
        + (12*(x-3)^3 - (9:ℚ)*(x-3)/5 - Ef2 (x-3))
        + (12*(x-5)^3 - (9:ℚ)*(x-5)/5 - Ef2 (x-5))
        - 3*(12*(x-6)^3 - (9:ℚ)*(x-6)/5 - Ef2 (x-6))
        + 3*(12*(x-7)^3 - (9:ℚ)*(x-7)/5 - Ef2 (x-7))
        - (12*(x-8)^3 - (9:ℚ)*(x-8)/5 - Ef2 (x-8)))
      = ((12*x^3 - (9:ℚ)*x/5) - (3*(12*(x-1)^3 - (9:ℚ)*(x-1)/5)
        - 3*(12*(x-2)^3 - (9:ℚ)*(x-2)/5)
        + (12*(x-3)^3 - (9:ℚ)*(x-3)/5)
        + (12*(x-5)^3 - (9:ℚ)*(x-5)/5)
        - 3*(12*(x-6)^3 - (9:ℚ)*(x-6)/5)
        + 3*(12*(x-7)^3 - (9:ℚ)*(x-7)/5)
        - (12*(x-8)^3 - (9:ℚ)*(x-8)/5)))
        - (Ef2 x - (3*Ef2 (x-1) - 3*Ef2 (x-2) + Ef2 (x-3) + Ef2 (x-5) - 3*Ef2 (x-6)
        + 3*Ef2 (x-7) - Ef2 (x-8))) := by ring
  rw [hgrp, hP, hE]
  ring

end Aux

namespace Aux2
open OMA.S_oeis_a227513 PowerSeries
open scoped PowerSeries

noncomputable abbrev BB : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then 0 else a n)
noncomputable abbrev QQ : ℤ⟦X⟧ :=
  ((-1 + X) ^ 4 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : ℤ⟦X⟧)
noncomputable abbrev CC : ℤ⟦X⟧ :=
  X * (10 + 62 * X + 73 * X ^ 2 + 70 * X ^ 3 + 73 * X ^ 4 + 62 * X ^ 5 + 10 * X ^ 6)

private lemma a_zero : a 0 = 0 := by norm_num [a]

private lemma coeff_mul_X_pow'' (f : ℤ⟦X⟧) (k n : ℕ) :
    (f * X ^ k).coeff n = if k ≤ n then f.coeff (n - k) else 0 := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [if_neg (by omega)]
    rw [coeff_mul]
    refine Finset.sum_eq_zero (fun p hp => ?_)
    have hp' : p.1 + p.2 = n := by simpa using hp
    rw [mul_eq_zero]
    right
    rw [coeff_X_pow]
    omega
  · rw [if_pos h, ← Nat.sub_add_cancel h, coeff_mul_X_pow, Nat.sub_add_cancel h]

private lemma coeff_mkl (f : ℕ → ℤ) (n : ℕ) : (PowerSeries.mk f).coeff n = f n := by
  simp [PowerSeries.mk]

private lemma ite_a (k n : ℕ) : (if k ≤ n then a (n - k) else 0) = a (n - k) := by
  split
  · rfl
  · rw [Nat.sub_eq_zero_of_le (by omega), a_zero]

private lemma coeff_BC (f : ℤ⟦X⟧) (c : ℤ) (k n : ℕ) :
    (f * (C c * X ^ k)).coeff n = c * (if k ≤ n then f.coeff (n - k) else 0) := by
  rw [mul_left_comm f (C c) (X ^ k), coeff_C_mul, coeff_mul_X_pow'']

private lemma hqc : QQ = C (1:ℤ) * X ^ 0 - C (3:ℤ) * X ^ 1 + C (3:ℤ) * X ^ 2 - C (1:ℤ) * X ^ 3
    - C (1:ℤ) * X ^ 5 + C (3:ℤ) * X ^ 6 - C (3:ℤ) * X ^ 7
    + C (1:ℤ) * X ^ 8 := by
  have hq : QQ = X ^ 8 - 3 * X ^ 7 + 3 * X ^ 6 - X ^ 5 - X ^ 3 + 3 * X ^ 2 - 3 * X + 1 := by
    ring
  have e3 : (3 : ℤ⟦X⟧) = C (3:ℤ) := by ext k; simp
  have e1 : (1 : ℤ⟦X⟧) = C (1:ℤ) := by ext k; simp
  rw [hq, e3, e1]
  simp only [pow_zero, mul_one, one_mul, map_one]
  ring

private lemma hB : BB = PowerSeries.mk a := by
  apply PowerSeries.ext_iff.mpr
  intro n
  by_cases h : n = 0
  · subst h
    simp [a_zero]
  · simp [h]

private lemma coeff_BBQ (n : ℕ) :
    (BB * QQ).coeff n =
      a n - 3 * a (n - 1) + 3 * a (n - 2) - a (n - 3) - a (n - 5) + 3 * a (n - 6)
        - 3 * a (n - 7) + a (n - 8) := by
  rw [hB, hqc]
  simp only [map_add, map_sub, mul_add, mul_sub, mul_one, coeff_BC, coeff_mkl, ite_a,
    Nat.sub_zero, Nat.zero_le, ite_true]
  ring

private lemma coeff_CC (n : ℕ) :
    CC.coeff n = if n = 0 then 0 else if n = 1 then 10 else if n = 2 then 62
      else if n = 3 then 73 else if n = 4 then 70 else if n = 5 then 73
      else if n = 6 then 62 else if n = 7 then 10 else 0 := by
  have hc : CC = C (10:ℤ) * X ^ 1 + C (62:ℤ) * X ^ 2 + C (73:ℤ) * X ^ 3 + C (70:ℤ) * X ^ 4
      + C (73:ℤ) * X ^ 5 + C (62:ℤ) * X ^ 6 + C (10:ℤ) * X ^ 7 := by
    show X * (10 + 62 * X + 73 * X ^ 2 + 70 * X ^ 3 + 73 * X ^ 4 + 62 * X ^ 5 + 10 * X ^ 6) = _
    have e10 : (10 : ℤ⟦X⟧) = C (10:ℤ) := by ext k; simp
    have e62 : (62 : ℤ⟦X⟧) = C (62:ℤ) := by ext k; simp
    have e73 : (73 : ℤ⟦X⟧) = C (73:ℤ) := by ext k; simp
    have e70 : (70 : ℤ⟦X⟧) = C (70:ℤ) := by ext k; simp
    rw [e10, e62, e73, e70]
    ring
  rw [hc]
  simp only [map_add, coeff_C_mul_X_pow, mul_ite, mul_one, mul_zero]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    have h7 : n ≠ 7 := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma v0 : a 0 = 0 := a_zero
private lemma v1 : a 1 = 10 := by rw [Aux.closed_form 1 (by norm_num)]; norm_num
private lemma v2 : a 2 = 92 := by rw [Aux.closed_form 2 (by norm_num)]; norm_num
private lemma v3 : a 3 = 319 := by rw [Aux.closed_form 3 (by norm_num)]; norm_num
private lemma v4 : a 4 = 761 := by rw [Aux.closed_form 4 (by norm_num)]; norm_num
private lemma v5 : a 5 = 1491 := by rw [Aux.closed_form 5 (by norm_num)]; norm_num
private lemma v6 : a 6 = 2581 := by rw [Aux.closed_form 6 (by norm_num)]; norm_num
private lemma v7 : a 7 = 4103 := by rw [Aux.closed_form 7 (by norm_num)]; norm_num
private lemma v8 : a 8 = 6130 := by rw [Aux.closed_form 8 (by norm_num)]; norm_num

lemma gfun : BB * QQ = CC := by
  apply PowerSeries.ext_iff.mpr
  intro n
  rw [coeff_BBQ, coeff_CC]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n
    all_goals
      norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  · have h1 : n ≠ 0 := by omega
    have h2 : n ≠ 1 := by omega
    have h3 : n ≠ 2 := by omega
    have h4 : n ≠ 3 := by omega
    have h5 : n ≠ 4 := by omega
    have h6 : n ≠ 5 := by omega
    have h7 : n ≠ 6 := by omega
    have h8 : n ≠ 7 := by omega
    rw [Aux.recurrence n (by omega)]
    simp [h1, h2, h3, h4, h5, h6, h7, h8]
    ring

end Aux2

theorem OMA.solution : type_of% @OMA.S_oeis_a227513.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun n hn => Aux.closed_form n hn
  · exact fun n hn => Aux.recurrence n hn
  · exact Aux2.gfun
```
