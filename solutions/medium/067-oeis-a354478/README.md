# 067 · A354478: a(n) is the numerator of Sum_{k=1..n} 1 / Stirling1(n,k).

- **Problem id:** `oeis-a354478` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A354478
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a354478 (open at launch; first solved there 2026-11-27; reference proof 73 lines)
- **Exactly what the model saw:** [`problems/medium/067-oeis-a354478/`](../../../problems/medium/067-oeis-a354478/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: a(n)/A354479(n) tends to 1 as n tends to infinity. For comparison: A112290(n)/A112291(n) tends to 2 as n tends to infinity.

## Lean target

`OMA.S_oeis_a354478.main` in `OMAStatements.S_oeis_a354478`:

```lean
theorem main :
    Filter.Tendsto (fun n : ℕ => ((rowSum n).num : ℝ) / ((rowSum n).den : ℝ))
      Filter.atTop (nhds 1)
```

## Outcome

**Solved** on attempt 1 of 3 (70,479 output tokens, proof).

Totals over all attempts: 1 attempt(s), 70,479 output tokens, 2,306,619 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 70,479 | 113,132 | 2,306,619 | 46 | 46 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a354478
import Mathlib

open scoped BigOperators
open Finset Filter Topology
open OMA.S_oeis_a354478

namespace OMA.Aux

open Nat
open OMA.S_oeis_a354478

/-- Key lower bound: for `n = m + 4` and `1 <= k <= n - 1` one has `2 * s(n,k) >= (n-1)*(n-2)`. -/
theorem stirling_bound : ∀ m k : ℕ, 1 ≤ k → k ≤ m + 3 →
    (m + 3) * (m + 2) ≤ 2 * Nat.stirlingFirst (m + 4) k := by
  intro m
  induction' m with m ih
  · intro k hk1 hk2
    have h : k = 1 ∨ k = 2 ∨ k = 3 := by
      have : k ≤ 3 := by omega
      omega
    rcases h with rfl | rfl | rfl
    · decide
    · decide
    · decide
  · intro k hk1 hk2
    by_cases h : k ≤ m + 3
    · -- case 1 <= k <= m + 3
      have hrec : Nat.stirlingFirst (m + 5) k =
          (m + 4) * Nat.stirlingFirst (m + 4) k + Nat.stirlingFirst (m + 4) (k - 1) :=
        Nat.stirlingFirst_succ_left (m + 4) k (by omega)
      have hge : (m + 3) * (m + 2) ≤ 2 * Nat.stirlingFirst (m + 4) k := ih k hk1 h
      have hmul : (m + 4) * ((m + 3) * (m + 2)) ≤ (m + 4) * (2 * Nat.stirlingFirst (m + 4) k) :=
        Nat.mul_le_mul_left _ hge
      have hnonneg : 0 ≤ 2 * Nat.stirlingFirst (m + 4) (k - 1) := by positivity
      have hrw : 2 * ((m + 4) * Nat.stirlingFirst (m + 4) k + Nat.stirlingFirst (m + 4) (k - 1)) =
          (m + 4) * (2 * Nat.stirlingFirst (m + 4) k) + 2 * Nat.stirlingFirst (m + 4) (k - 1) := by
        ring
      rw [hrec, hrw]
      have h2 : (m + 4) * (m + 3) ≤ (m + 4) * ((m + 3) * (m + 2)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      nlinarith
    · -- case k = m + 4
      have hk : k = m + 4 := by omega
      subst hk
      have hrec : Nat.stirlingFirst (m + 5) (m + 4) =
          (m + 4) * Nat.stirlingFirst (m + 4) (m + 4) + Nat.stirlingFirst (m + 4) (m + 3) :=
        Nat.stirlingFirst_succ_succ (m + 4) (m + 3)
      have hge : (m + 3) * (m + 2) ≤ 2 * Nat.stirlingFirst (m + 4) (m + 3) :=
        ih (m + 3) (by omega) (by omega)
      rw [hrec, Nat.stirlingFirst_self, mul_one]
      have h3 : 2 * ((m + 4) + Nat.stirlingFirst (m + 4) (m + 3)) =
          2 * (m + 4) + 2 * Nat.stirlingFirst (m + 4) (m + 3) := by ring
      rw [h3]
      have h4 : (m + 4) * (m + 3) ≤ 2 * (m + 4) + (m + 3) * (m + 2) := by nlinarith
      nlinarith

theorem stirling_ge (n k : ℕ) (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    (n - 1) * (n - 2) ≤ 2 * Nat.stirlingFirst n k := by
  have h := stirling_bound (n - 4) k (by omega) (by omega)
  rwa [show n - 4 + 4 = n by omega, show (n - 4) + 3 = n - 1 by omega,
    show (n - 4) + 2 = n - 2 by omega] at h

theorem signed_self (n : ℕ) : signedStirling n n = 1 := by
  unfold signedStirling
  rw [Nat.sub_self]
  simp [Nat.stirlingFirst_self]

theorem coe_rowSum_eq (n : ℕ) (hn : 1 ≤ n) :
    (rowSum n : ℝ) =
      1 + ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (signedStirling n k : ℝ) := by
  have himg : Finset.image (fun i : ℕ => i + 1) (Finset.range n) = Finset.Icc 1 n := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hx
      exact ⟨x - 1, by omega, by omega⟩
  have h1 : (rowSum n : ℝ) = ∑ j ∈ Finset.range n, (1 : ℝ) / (signedStirling n (j + 1) : ℝ) := by
    rw [rowSum]
    push_cast
    rfl
  have h2 : ∑ j ∈ Finset.range n, (1 : ℝ) / (signedStirling n (j + 1) : ℝ)
      = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (signedStirling n k : ℝ) := by
    classical
    rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (signedStirling n k : ℝ))
        (s := Finset.range n) (g := fun i : ℕ => i + 1)
        (fun i _ j _ h => by simpa using h)]
    rw [himg]
  have h_erase : (Finset.Icc 1 n).erase n = Finset.Icc 1 (n - 1) := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have h3 : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (signedStirling n k : ℝ)
      = (1 : ℝ) / (signedStirling n n : ℝ) +
          ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (signedStirling n k : ℝ) := by
    classical
    rw [← Finset.sum_erase_add (Finset.Icc 1 n) (fun k => (1 : ℝ) / (signedStirling n k : ℝ))
        (Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩)]
    rw [h_erase, add_comm]
  rw [h1, h2, h3, signed_self n]
  norm_num

theorem term_bound (n k : ℕ) (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    ‖(1 : ℝ) / (signedStirling n k : ℝ)‖ ≤
      (2 : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
  have hbℕ : (n - 1) * (n - 2) ≤ 2 * Nat.stirlingFirst n k := stirling_ge n k hn hk1 hk2
  have hb : (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) ≤ 2 * (Nat.stirlingFirst n k : ℝ) := by
    exact_mod_cast hbℕ
  have h1n : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    norm_cast
    omega
  have h2n : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
    norm_cast
    omega
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by nlinarith
  have hs : (signedStirling n k : ℝ) = (-1 : ℝ) ^ (n - k) * (Nat.stirlingFirst n k : ℝ) := by
    simp only [signedStirling]
    push_cast
    ring
  have hst : (1 : ℕ) ≤ Nat.stirlingFirst n k := by
    by_cases hz : Nat.stirlingFirst n k = 0
    · have h6 : (3 : ℕ) * 2 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul (by omega) (by omega)
      rw [hz, Nat.mul_zero] at hbℕ
      omega
    · exact Nat.pos_of_ne_zero hz
  have hc : (0 : ℝ) < (Nat.stirlingFirst n k : ℝ) := by exact_mod_cast hst
  rw [Real.norm_eq_abs, hs, abs_div, abs_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (le_of_lt hc)]
  have hle : (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / 2 ≤ (Nat.stirlingFirst n k : ℝ) :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ))).mpr (by linarith)
  calc (1 : ℝ) / (Nat.stirlingFirst n k : ℝ)
      ≤ 1 / ((((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / 2) :=
        one_div_le_one_div_of_le (by positivity) hle
    _ = (2 : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by field_simp

theorem norm_bound (n : ℕ) (hn : 4 ≤ n) :
    ‖(rowSum n : ℝ) - 1‖ ≤ (2 : ℝ) / ((n - 2 : ℕ) : ℝ) := by
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hc : (Finset.Icc 1 (n - 1)).card = n - 1 := by
    rw [Nat.card_Icc]
    omega
  have h1n : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    norm_cast
    omega
  have h2n : ((n - 2 : ℕ) : ℝ) ≠ 0 := by
    norm_cast
    omega
  calc ‖(rowSum n : ℝ) - 1‖
      = ‖∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (signedStirling n k : ℝ)‖ := by
        rw [coe_rowSum_eq n hn1]
        simp only [add_sub_cancel_left]
    _ ≤ ∑ k ∈ Finset.Icc 1 (n - 1), ‖(1 : ℝ) / (signedStirling n k : ℝ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 (n - 1), (2 : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) :=
        Finset.sum_le_sum (fun k hk => by
          rw [Finset.mem_Icc] at hk
          exact term_bound n k hn hk.1 hk.2)
    _ = ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) := by
        rw [Finset.sum_const, hc, nsmul_eq_mul]
    _ = (2 : ℝ) / ((n - 2 : ℕ) : ℝ) := by field_simp

theorem tends_coe_rowSum : Tendsto (fun n : ℕ => (rowSum n : ℝ)) atTop (𝓝 1) := by
  have hB : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) - 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine tendsto_atTop_atTop.mpr (fun b => ⟨⌈(b : ℝ)⌉₊ + 3, fun n hn => ?_⟩)
    have h3 : (⌈(b : ℝ)⌉₊ + 3 : ℕ) ≤ n := hn
    have h4 : (⌈(b : ℝ)⌉₊ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast h3
    linarith [Nat.le_ceil (b : ℝ)]
  have hB' : Tendsto (fun n : ℕ => (2 : ℝ) / ((n - 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine hB.congr' (eventually_atTop.2 ⟨2, fun n hn => ?_⟩)
    exact congrArg (fun x : ℝ => (2 : ℝ) / x) (Nat.cast_sub hn).symm
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hgf : ∀ᶠ n in atTop, (0 : ℝ) ≤ ‖(rowSum n : ℝ) - 1‖ := by
    filter_upwards [eventually_ge_atTop 4] with n hn using norm_nonneg _
  have hfh : ∀ᶠ n in atTop, ‖(rowSum n : ℝ) - 1‖ ≤ (2 : ℝ) / ((n - 2 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 4] with n hn using norm_bound n hn
  have hnorm : Tendsto (fun n : ℕ => ‖(rowSum n : ℝ) - 1‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hz hB' hgf hfh
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  exact hnorm

end OMA.Aux

namespace OMA

open S_oeis_a354478
open Finset Filter Topology

theorem coe_num_div_den (q : ℚ) : ((q.num : ℝ) / (q.den : ℝ)) = (q : ℝ) := by
  have := Rat.num_div_den q
  norm_cast at this ⊢

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a354478.main := by
  have hc : (fun n : ℕ => ((rowSum n).num : ℝ) / (rowSum n).den) = fun n : ℕ => (rowSum n : ℝ) := by
    funext n
    exact OMA.coe_num_div_den (rowSum n)
  rw [hc]
  exact OMA.Aux.tends_coe_rowSum
```
