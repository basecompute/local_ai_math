# 071 · A378259: G.f. satisfies A(x) = Sum_{n>=1} A(x^(2*n))/A(x^n), with A(0) = 0 and A'(0) = 1.

- **Problem id:** `oeis-a378259` · **Tier:** hard · **Source:** OEIS conjectures — https://oeis.org/A378259
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a378259 (open at launch; first solved there 2026-11-28; reference proof 181 lines)
- **Exactly what the model saw:** [`problems/hard/071-oeis-a378259/`](../../../problems/hard/071-oeis-a378259/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

Conjecture: a(n) == 2 (mod 4) iff n = 2^k + 1 for some k >= 0; elsewhere, a(n) is divisible by 4 for n > 1.

## Lean target

`OMA.S_oeis_a378259.main` in `OMAStatements.S_oeis_a378259`:

```lean
theorem main : ∀ B : PowerSeries ℤ, constantCoeff B = 0 → coeff 1 B = 1 →
    B * scaledRatio B = scaledSquareSubstitution B → ∀ n : ℕ, 1 < n →
      ((coeff n B ≡ 2 [ZMOD 4]) ↔ specialIndex n) ∧
        (¬ specialIndex n → (4 : ℤ) ∣ coeff n B)
```

## Outcome

**Solved** on attempt 2 of 3 (184,306 output tokens, proof).

Totals over all attempts: 2 attempt(s), 836,451 output tokens, 158,873,788 total tokens, plus 1 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| – | infra_error | 151,969 | 199,069 | 4,964,453 | 62 | 60 | 0 |
| 1 | token_budget | 500,176 | 762,473 | 138,617,145 | 377 | 377 | 1 |
| 2 | solved | 184,306 | 283,180 | 15,292,190 | 122 | 128 | 3 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a378259
import Mathlib
open BigOperators Finset PowerSeries ArithmeticFunction
open OMA.S_oeis_a378259
noncomputable section
namespace Aux

lemma anti_mem (n : ℕ) (x : ℕ × ℕ) :
    x ∈ (HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)) ↔ x.1 + x.2 = n := by simp
lemma anti_eq_image (n : ℕ) :
    (HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)) =
      (Finset.range (n+1)).image (fun k => (k, n-k)) := by
  apply Finset.ext_iff.mpr
  intro x; cases x with | mk a b =>
  simp only [mem_image, anti_mem, mem_range]
  constructor
  · intro h; exact ⟨a, by omega, Prod.ext rfl (by omega : n - a = b)⟩
  · rintro ⟨k, hk, h⟩; cases h; omega
lemma coeff_mul_range (p q : PowerSeries ℤ) (n : ℕ) :
    coeff n (p * q) = ∑ k ∈ Finset.range (n+1), coeff k p * coeff (n-k) q := by
  rw [coeff_mul, anti_eq_image, Finset.sum_image (g := fun k => (k, n-k))]
  intro a _ b _ h; cases h; omega

lemma sum_range_split (f : ℕ → ℤ) (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (n+2), f k
      = f 0 + f 1 + (∑ k ∈ Finset.Icc 2 (n-1), f k) + f n + f (n+1) := by
  have ha : ∑ k ∈ Finset.range (n+2), f k = ∑ k ∈ Finset.range (n+1), f k + f (n+1) := by
    rw [Finset.sum_range_succ]
  have hb : ∑ k ∈ Finset.range (n+1), f k = ∑ k ∈ Finset.range n, f k + f n := by
    rw [Finset.sum_range_succ]
  have hc : Finset.range n = (Finset.range 2) ∪ Finset.Icc 2 (n-1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hd : Disjoint (Finset.range 2) (Finset.Icc 2 (n-1)) := by
    rw [Finset.disjoint_left]
    intro k hk; simp only [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  have he : ∑ k ∈ Finset.range 2, f k = f 0 + f 1 := by
    simp [Finset.sum_range_succ, Finset.sum_range_one]
  rw [ha, hb, hc, Finset.sum_union hd, he]
  try omega

lemma mob_one : moebius 1 = (1:ℤ) := by
  have hs : Squarefree (1:ℕ) := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num : (1:ℕ) ≠ 0)]; simp
  have hc : cardFactors 1 = 0 := by
    change (Nat.primeFactorsList 1).length = 0; simp
  simpa [moebius, hs, hc]
lemma mob_two : moebius 2 = (-1:ℤ) := by
  have hs : Squarefree (2:ℕ) := Nat.squarefree_two
  have hc : cardFactors 2 = 1 := by
    change (Nat.primeFactorsList 2).length = 1; rw [Nat.primeFactorsList_two]; rfl
  simpa [moebius, hs, hc]
lemma mob_three : moebius 3 = (-1:ℤ) := by
  have h : (3:ℕ).Prime := by norm_num
  have hs : Squarefree (3:ℕ) := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num : (3:ℕ) ≠ 0)]
    rw [Nat.primeFactorsList_prime h]; simp
  have hc : cardFactors 3 = 1 := by
    change (Nat.primeFactorsList 3).length = 1; rw [Nat.primeFactorsList_prime h]; rfl
  simpa [moebius, hs, hc]

def UU (B : PowerSeries ℤ) (m : ℕ) : ℤ :=
  ∑ d ∈ (Nat.divisors m).erase m, (4:ℤ)^(m-d) * moebius (m/d) * coeff d B

lemma rr_eq (B : PowerSeries ℤ) (m : ℕ) (hm : 1 ≤ m) :
    coeff m (scaledRatio B) = coeff m B + UU B m := by
  have hm' : m ∈ Nat.divisors m := by rw [Nat.mem_divisors]; exact ⟨Nat.dvd_refl m, by omega⟩
  have hco : coeff m (scaledRatio B) =
      ∑ d ∈ Nat.divisors m, (4:ℤ)^(m-d) * moebius (m/d) * coeff d B := by
    simp [scaledRatio]
  have h2 : coeff m (scaledRatio B) = UU B m + coeff m B := by
    have ht : (4:ℤ)^(m-m) * moebius (m/m) * coeff m B = coeff m B := by
      rw [Nat.sub_self, Nat.div_self (by omega : 0 < m), pow_zero, one_mul, mob_one, one_mul]
    rw [hco, ← Finset.sum_erase_add _ _ hm', ht]
    rfl
  rw [h2, add_comm]

lemma rr0 (B : PowerSeries ℤ) : coeff 0 (scaledRatio B) = 0 := by
  simp [scaledRatio, Nat.divisors_zero]
lemma rr1 (B : PowerSeries ℤ) (h1 : coeff 1 B = 1) : coeff 1 (scaledRatio B) = 1 := by
  simp [scaledRatio, Nat.divisors_one, h1]

lemma keyEq (B : PowerSeries ℤ) (h0 : coeff 0 B = 0) (h1 : coeff 1 B = 1)
    (hE : B * scaledRatio B = scaledSquareSubstitution B) (n : ℕ) (hn : 2 ≤ n) :
    2 * coeff n B + UU B n
      + ∑ k ∈ Finset.Icc 2 (n-1), coeff k B * coeff (n+1-k) (scaledRatio B)
      = coeff (n+1) (scaledSquareSubstitution B) := by
  have h1n : coeff (n+1) (B * scaledRatio B) = coeff (n+1) (scaledSquareSubstitution B) := by
    rw [hE]
  have e0 : n + 1 - 0 = n + 1 := by omega
  have e1 : n + 1 - 1 = n := by omega
  have e2 : n + 1 - n = 1 := by omega
  have e3 : n + 1 - (n+1) = 0 := by omega
  rw [← h1n, coeff_mul_range,
      sum_range_split (fun k => coeff k B * coeff (n+1-k) (scaledRatio B)) n (by omega : 2 ≤ n)]
  rw [e0, e1, e2, e3, h0, zero_mul, rr1 B h1, mul_one, rr_eq B n (by omega : 1 ≤ n),
      rr0 B, mul_zero, h1, one_mul]
  ring


lemma ss_val (B : PowerSeries ℤ) (m : ℕ) :
    coeff m (scaledSquareSubstitution B)
      = if 0 < m ∧ (2:ℕ) ∣ m then (4:ℤ)^(m/2 - 1) * coeff (m/2) B else 0 := by
  show (PowerSeries.coeff m) (PowerSeries.mk
    (fun n => if 0 < n ∧ 2 ∣ n then (4:ℤ)^(n/2 - 1) * coeff (n/2) B else 0)) = _
  rw [coeff_mk]

lemma uu2 (B : PowerSeries ℤ) (h1 : coeff 1 B = 1) : UU B 2 = -4 := by
  have h : (Nat.divisors 2).erase 2 = ({1} : Finset ℕ) := rfl
  rw [show UU B 2 = ∑ d ∈ (Nat.divisors 2).erase 2, (4:ℤ)^(2-d) * moebius (2/d) * coeff d B from rfl,
    h, Finset.sum_singleton]
  have h2 : moebius (2/1) = (-1:ℤ) := by rw [Nat.div_one]; exact mob_two
  rw [h2, show (4:ℤ)^(2-1) = (4:ℤ) from rfl, h1]
  ring

lemma uu3 (B : PowerSeries ℤ) (h1 : coeff 1 B = 1) : UU B 3 = -16 := by
  have h : (Nat.divisors 3).erase 3 = ({1} : Finset ℕ) := rfl
  rw [show UU B 3 = ∑ d ∈ (Nat.divisors 3).erase 3, (4:ℤ)^(3-d) * moebius (3/d) * coeff d B from rfl,
    h, Finset.sum_singleton]
  have h2 : moebius (3/1) = (-1:ℤ) := by rw [Nat.div_one]; exact mob_three
  rw [h2, show (4:ℤ)^(3-1) = (16:ℤ) from rfl, h1]
  ring

lemma bb2 (B : PowerSeries ℤ) (h0 : coeff 0 B = 0) (h1 : coeff 1 B = 1)
    (hE : B * scaledRatio B = scaledSquareSubstitution B) : coeff 2 B = 2 := by
  have hk := keyEq B h0 h1 hE 2 (by norm_num)
  have hsum : ∑ k ∈ Finset.Icc 2 (2-1 : ℕ), coeff k B * coeff (2+1-k) (scaledRatio B) = 0 := by
    rw [show (Finset.Icc 2 (1:ℕ) : Finset ℕ) = ∅ by decide]; simp
  rw [uu2 B h1, ss_val, if_neg (by simp : ¬(0 < (3:ℕ) ∧ (2:ℕ) ∣ 3)), hsum] at hk
  omega

lemma bb3 (B : PowerSeries ℤ) (h0 : coeff 0 B = 0) (h1 : coeff 1 B = 1)
    (h2 : coeff 2 B = 2) (hE : B * scaledRatio B = scaledSquareSubstitution B) :
    coeff 3 B = 14 := by
  have hk := keyEq B h0 h1 hE 3 (by norm_num)
  have hsum : ∑ k ∈ Finset.Icc 2 (3-1 : ℕ), coeff k B * coeff (3+1-k) (scaledRatio B)
      = coeff 2 B * coeff 2 (scaledRatio B) := by
    rw [show (Finset.Icc 2 (2:ℕ) : Finset ℕ) = {2} by decide, Finset.sum_singleton]
  have hs4 : coeff (3+1) (scaledSquareSubstitution B) = (4:ℤ) * coeff 2 B := by
    rw [show (3:ℕ)+1 = 4 from rfl, ss_val]; norm_num
  rw [uu3 B h1, hsum, rr_eq B 2 (by norm_num), uu2 B h1, hs4, h2] at hk
  omega

lemma pow4_div8 (j : ℕ) (hj : 2 ≤ j) : (8:ℤ) ∣ (4:ℤ)^j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  rw [pow_add]
  refine dvd_mul_of_dvd_right (by decide : (8:ℤ) ∣ (4:ℤ)^2) _

lemma sub_ge_two {d m : ℕ} (hdv : d ∣ m) (hd1 : 1 ≤ d) (hdm : d < m) (hm3 : 3 ≤ m) :
    2 ≤ m - d := by
  have h2d : 2 * d ≤ m := by
    obtain ⟨q, rq⟩ := hdv
    have hq : 2 ≤ q := by
      by_contra h
      have hq1 : q ≤ 1 := by omega
      have h3 : d * q ≤ d := by nlinarith
      omega
    nlinarith
  by_cases hd1' : d = 1
  · subst hd1'; omega
  · have hd2 : 2 ≤ d := by omega
    omega

lemma uu_div8 (B : PowerSeries ℤ) (m : ℕ) (hm : 3 ≤ m) : (8:ℤ) ∣ UU B m := by
  apply Finset.dvd_sum
  intro d hd
  have h1 : d ∈ Nat.divisors m := (Finset.mem_erase.mp hd).2
  have hdv : d ∣ m := (Nat.mem_divisors.mp h1).1
  have hne : d ≠ m := (Finset.mem_erase.mp hd).1
  have hdl : d < m := by
    have hle : d ≤ m := Nat.le_of_dvd (by omega : 0 < m) hdv
    omega
  have h2 : 2 ≤ m - d := sub_ge_two hdv (Nat.pos_of_ne_zero (by
    intro hz; subst hz; simp at h1)) hdl hm
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow4_div8 _ h2) _) _

lemma ss_div8 (B : PowerSeries ℤ) (m : ℕ) (hm : 5 ≤ m) :
    (8:ℤ) ∣ coeff m (scaledSquareSubstitution B) := by
  rw [ss_val]
  by_cases hd : (2:ℕ) ∣ m
  · rw [if_pos ⟨by omega, hd⟩]
    have h2 : 2 ≤ m/2 - 1 := by
      have : 4 ≤ m := by omega
      have h3 : 3 ≤ m/2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : (0:ℕ) < 2)]
        omega
      omega
    exact (pow4_div8 _ h2).mul_right _
  · rw [if_neg (by simp [hd])]
    exact dvd_zero _

lemma sum_symm (n : ℕ) (hn : 4 ≤ n) (f : ℕ → ℤ)
    (hf : ∀ k ∈ Finset.Icc 2 (n-1), f k = f (n+1-k))
    (h4 : ∀ k ∈ Finset.Icc 2 (n-1), (4:ℤ) ∣ f k) :
    (8:ℤ) ∣ (∑ k ∈ Finset.Icc 2 (n-1), f k)
        - (if (2:ℕ) ∣ n+1 then f ((n+1)/2) else 0) := by
  classical
  have hI : Finset.Icc 2 (n-1) =
      (Finset.Icc 2 (n-1)).filter (fun k => 2*k < n+1)
        ∪ (Finset.Icc 2 (n-1)).filter (fun k => 2*k = n+1)
        ∪ (Finset.Icc 2 (n-1)).filter (fun k => 2*k > n+1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    omega
  have hd1 : Disjoint ((Finset.Icc 2 (n-1)).filter (fun k => 2*k < n+1))
                      ((Finset.Icc 2 (n-1)).filter (fun k => 2*k = n+1)) := by
    rw [Finset.disjoint_left]
    intro k hk hnka
    have h2 : (2:ℕ) * k < n + 1 := (Finset.mem_filter.mp hk).2
    have h3 : (2:ℕ) * k = n + 1 := (Finset.mem_filter.mp hnka).2
    omega
  have hd2 : Disjoint ((Finset.Icc 2 (n-1)).filter (fun k => 2*k < n+1)
      ∪ (Finset.Icc 2 (n-1)).filter (fun k => 2*k = n+1))
      ((Finset.Icc 2 (n-1)).filter (fun k => 2*k > n+1)) := by
    rw [Finset.disjoint_left]
    intro k hk hnka
    have h3 : (2:ℕ) * k > n + 1 := (Finset.mem_filter.mp hnka).2
    rcases Finset.mem_union.mp hk with h | h
    · have h2 : (2:ℕ) * k < n + 1 := (Finset.mem_filter.mp h).2
      omega
    · have h2 : (2:ℕ) * k = n + 1 := (Finset.mem_filter.mp h).2
      omega
  have hR : (Finset.Icc 2 (n-1)).filter (fun k => 2*k > n+1)
      = ((Finset.Icc 2 (n-1)).filter (fun k => 2*k < n+1)).image (fun k => n+1-k) := by
    apply Finset.ext_iff.mpr
    intro k
    constructor
    · intro hk
      have h1 : k ∈ Finset.Icc 2 (n-1) := (Finset.mem_filter.mp hk).1
      have h2 : (2:ℕ) * k > n + 1 := (Finset.mem_filter.mp hk).2
      have hb : 2 ≤ k ∧ k ≤ n - 1 := Finset.mem_Icc.mp h1
      refine Finset.mem_image.mpr ⟨n+1-k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · omega
      · omega
      · show (2:ℕ) * (n + 1 - k) < n + 1
        omega
      · omega
    · intro hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have h1 : j ∈ Finset.Icc 2 (n-1) := (Finset.mem_filter.mp hj).1
      have h2 : (2:ℕ) * j < n + 1 := (Finset.mem_filter.mp hj).2
      have hb : 2 ≤ j ∧ j ≤ n - 1 := Finset.mem_Icc.mp h1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · show (2:ℕ) * (n + 1 - j) > n + 1
        omega
  have hsumR : ∑ k ∈ (Finset.Icc 2 (n-1)).filter (fun k => 2*k > n+1), f k
      = ∑ k ∈ (Finset.Icc 2 (n-1)).filter (fun k => 2*k < n+1), f k := by
    rw [hR, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [hf k ((Finset.mem_filter.mp hk).1)]
    · intro a ha b hb h
      have h1 : (2:ℕ) ≤ a ∧ a ≤ n-1 := Finset.mem_Icc.mp ((Finset.mem_filter.mp ha).1)
      have h2 : (2:ℕ) ≤ b ∧ b ≤ n-1 := Finset.mem_Icc.mp ((Finset.mem_filter.mp hb).1)
      have h3 : n + 1 - a = n + 1 - b := h
      omega
  have hsumM : ∑ k ∈ (Finset.Icc 2 (n-1)).filter (fun k => 2*k = n+1), f k
      = if (2:ℕ) ∣ n+1 then f ((n+1)/2) else 0 := by
    by_cases hd : (2:ℕ) ∣ n+1
    · rw [if_pos hd]
      have h5 : 5 ≤ n := by omega
      have hmeq : (Finset.Icc 2 (n-1)).filter (fun k => 2*k = n+1) = {(n+1)/2} := by
        apply Finset.ext_iff.mpr
        intro k
        constructor
        · intro hk
          have hb : 2 ≤ k ∧ k ≤ n - 1 := Finset.mem_Icc.mp ((Finset.mem_filter.mp hk).1)
          have h2 : (2:ℕ) * k = n + 1 := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_singleton]
          omega
        · intro hk
          rw [Finset.mem_singleton] at hk
          subst hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
          · omega
          · omega
          · show (2:ℕ) * ((n+1)/2) = n + 1
            exact Nat.mul_div_cancel' hd
      rw [hmeq, Finset.sum_singleton]
    · rw [if_neg hd, Finset.sum_eq_zero]
      intro k hk
      have h2 : (2:ℕ) * k = n + 1 := (Finset.mem_filter.mp hk).2
      omega
  have h4L : (4:ℤ) ∣ ∑ k ∈ (Finset.Icc 2 (n-1)).filter (fun k => 2*k < n+1), f k := by
    refine Finset.dvd_sum ?_
    intro k hk
    exact h4 k ((Finset.mem_filter.mp hk).1)
  rw [hI, Finset.sum_union hd2, Finset.sum_union hd1, hsumR, hsumM]
  obtain ⟨t, ht⟩ := h4L
  rw [ht]
  exact ⟨t, by ring⟩

lemma sum_uu_dvd8 (B : PowerSeries ℤ) (h1 : coeff 1 B = 1) (n : ℕ) (hn : 4 ≤ n)
    (he : ∀ k ∈ Finset.Icc 2 (n-1), (2:ℤ) ∣ coeff k B) :
    (8:ℤ) ∣ ∑ k ∈ Finset.Icc 2 (n-1), coeff k B * UU B (n+1-k) := by
  have hsplit : Finset.Icc 2 (n-1) = Finset.Icc 2 (n-2) ∪ ({n-1} : Finset ℕ) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdis : Disjoint (Finset.Icc 2 (n-2)) ({n-1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro k hk hnka
    have h1' := Finset.mem_Icc.mp hk
    rw [Finset.mem_singleton] at hnka
    omega
  rw [hsplit, Finset.sum_union hdis]
  have hg : (8:ℤ) ∣ ∑ k ∈ Finset.Icc 2 (n-2), coeff k B * UU B (n+1-k) := by
    refine Finset.dvd_sum (fun k hk => ?_)
    have h2 : (2:ℕ) ≤ k ∧ k ≤ n-2 := Finset.mem_Icc.mp hk
    exact dvd_mul_of_dvd_right (uu_div8 B (n+1-k) (by omega : 3 ≤ n+1-k)) _
  have hd : (8:ℤ) ∣ ∑ k ∈ ({n-1} : Finset ℕ), coeff k B * UU B (n+1-k) := by
    rw [Finset.sum_singleton]
    have hn1 : (n-1 : ℕ) ∈ Finset.Icc 2 (n-1) := Finset.mem_Icc.mpr (by omega)
    have he' : (2:ℤ) ∣ coeff (n-1) B := he (n-1) hn1
    have hsub : n + 1 - (n-1) = 2 := by omega
    rw [hsub, uu2 B h1]
    obtain ⟨t, ht⟩ := he'
    exact ⟨-t, by rw [ht]; ring⟩
  exact dvd_add hg hd

lemma sum_rr_dvd8 (B : PowerSeries ℤ) (h1 : coeff 1 B = 1) (n : ℕ) (hn : 4 ≤ n)
    (he : ∀ k ∈ Finset.Icc 2 (n-1), (2:ℤ) ∣ coeff k B) :
    (8:ℤ) ∣ (∑ k ∈ Finset.Icc 2 (n-1), coeff k B * coeff (n+1-k) (scaledRatio B))
        - ∑ k ∈ Finset.Icc 2 (n-1), coeff k B * coeff (n+1-k) B := by
  have hh : ∑ k ∈ Finset.Icc 2 (n-1), coeff k B * coeff (n+1-k) (scaledRatio B)
      = (∑ k ∈ Finset.Icc 2 (n-1), (coeff k B * coeff (n+1-k) B))
        + ∑ k ∈ Finset.Icc 2 (n-1), coeff k B * UU B (n+1-k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [rr_eq B (n+1-k) (by
      have h2 : (2:ℕ) ≤ k ∧ k ≤ n-1 := Finset.mem_Icc.mp hk
      omega : 1 ≤ n+1-k), mul_add]
  rw [hh]
  obtain ⟨t, ht⟩ := sum_uu_dvd8 B h1 n hn he
  exact ⟨t, by omega⟩

lemma cong8 (B : PowerSeries ℤ) (h0 : coeff 0 B = 0) (h1 : coeff 1 B = 1)
    (hE : B * scaledRatio B = scaledSquareSubstitution B) (n : ℕ) (hn : 4 ≤ n)
    (he : ∀ k ∈ Finset.Icc 2 (n-1), (2:ℤ) ∣ coeff k B) :
    (8:ℤ) ∣ 2 * coeff n B + (if (2:ℕ) ∣ n+1
        then coeff ((n+1)/2) B * coeff ((n+1)/2) B else 0) := by
  classical
  have hk := keyEq B h0 h1 hE n (by omega : 2 ≤ n)
  obtain ⟨a, ha⟩ := ss_div8 B (n+1) (by omega : 5 ≤ n+1)
  obtain ⟨b, hb⟩ := uu_div8 B n (by omega : 3 ≤ n)
  obtain ⟨c, hc⟩ := sum_rr_dvd8 B h1 n hn he
  have hf : ∀ k ∈ Finset.Icc 2 (n-1),
      (fun k => coeff k B * coeff (n+1-k) B) k
        = (fun k => coeff k B * coeff (n+1-k) B) (n+1-k) := by
    intro k hk
    have h2 : (2:ℕ) ≤ k ∧ k ≤ n-1 := Finset.mem_Icc.mp hk
    show coeff k B * coeff (n+1-k) B = coeff (n+1-k) B * coeff (n+1-(n+1-k)) B
    have : n + 1 - (n + 1 - k) = k := by omega
    rw [this, mul_comm]
  have h4 : ∀ k ∈ Finset.Icc 2 (n-1),
      (4:ℤ) ∣ (fun k => coeff k B * coeff (n+1-k) B) k := by
    intro k hk
    show (4:ℤ) ∣ coeff k B * coeff (n+1-k) B
    have h3 : (2:ℤ) ∣ coeff k B := he k hk
    have h4' : (2:ℤ) ∣ coeff (n+1-k) B :=
      he (n+1-k) (Finset.mem_Icc.mpr (by
        have h2 : (2:ℕ) ≤ k ∧ k ≤ n-1 := Finset.mem_Icc.mp hk
        omega))
    obtain ⟨s, hs⟩ := h3
    obtain ⟨t, ht⟩ := h4'
    exact ⟨s*t, by rw [hs, ht]; ring⟩
  obtain ⟨d, hd⟩ := sum_symm n hn (fun k => coeff k B * coeff (n+1-k) B) hf h4
  have hX : ∑ k ∈ Finset.Icc 2 (n-1), (coeff k B * coeff (n+1-k) B)
      = ∑ k ∈ Finset.Icc 2 (n-1), (fun k => coeff k B * coeff (n+1-k) B) k := rfl
  rw [hX] at hd
  have hc' : ∑ k ∈ Finset.Icc 2 (n-1), coeff k B * coeff (n+1-k) (scaledRatio B)
      = ∑ k ∈ Finset.Icc 2 (n-1), (coeff k B * coeff (n+1-k) B) + 8*c := by omega
  by_cases hdd : (2:ℕ) ∣ n+1
  · rw [if_pos hdd] at hd ⊢
    have h2 : (2:ℕ) * ((n+1)/2) = n+1 := Nat.mul_div_cancel' hdd
    have hsub : n + 1 - (n+1)/2 = (n+1)/2 := by omega
    rw [hsub] at hd
    rw [ha, hb, hc'] at hk
    exact ⟨a - b - c - d, by omega⟩
  · rw [if_neg hdd] at hd ⊢
    rw [ha, hb, hc'] at hk
    exact ⟨a - b - c - d, by omega⟩

lemma int_case (x y : ℤ) (h : (8:ℤ) ∣ 2*x + y*y) (hy : (2:ℤ) ∣ y) :
    ((x ≡ 2 [ZMOD 4]) ↔ (y ≡ 2 [ZMOD 4])) ∧ ((4:ℤ) ∣ y → (4:ℤ) ∣ x) := by
  obtain ⟨k, rfl⟩ := hy
  have hk2 : (∃ j, k = 2*j) ∨ (∃ j, k = 2*j + 1) := by
    by_cases hme : (2:ℤ) ∣ k
    · exact Or.inl ⟨k/2, by omega⟩
    · exact Or.inr ⟨k/2, by omega⟩
  rcases hk2 with ⟨j, hj⟩ | ⟨j, hj⟩
  · subst hj
    obtain ⟨c, hc⟩ := h
    have hA : (2:ℤ) * (2*j) * (2 * (2*j)) = 16*(j*j) := by ring
    have hx : x = 4*c - 8*(j*j) := by omega
    refine ⟨⟨fun h2 => absurd (Int.modEq_iff_dvd.mp h2) (by omega),
        fun h2 => absurd (Int.modEq_iff_dvd.mp h2) (by omega)⟩,
      fun _ => ⟨c - 2*(j*j), by rw [hx]; ring⟩⟩
  · subst hj
    obtain ⟨c, hc⟩ := h
    have hA : (2:ℤ) * (2*j+1) * (2 * (2*j+1)) = 16*(j*j) + 16*j + 4 := by ring
    have hx : x = 4*c - 8*(j*j) - 8*j - 2 := by omega
    refine ⟨⟨fun _ => Int.modEq_iff_dvd.mpr ⟨-j, by ring⟩,
        fun _ => Int.modEq_iff_dvd.mpr ⟨-(c - 2*(j*j) - 2*j - 1), by rw [hx]; ring⟩⟩,
      fun h2 => absurd h2 (by omega)⟩

lemma pow_two_pred (k : ℕ) (hge : 1 ≤ k) : (2:ℕ)^k = 2^(k-1) * 2 := by
  have h2 : (2:ℕ)^(k-1) * 2 = 2^((k-1)+1) := (Nat.pow_succ (2:ℕ) (k-1)).symm
  rw [h2]
  congr
  omega

lemma sp_half (n : ℕ) (hn : 4 ≤ n) (h2 : (2:ℕ) ∣ n+1) :
    specialIndex ((n+1)/2) ↔ specialIndex n := by
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (2:ℕ) * ((n+1)/2) = n+1 := Nat.mul_div_cancel' h2
    rw [hk] at hmul
    have hpow : (2:ℕ)^(k+1) = 2 * 2^k := by
      rw [pow_add, pow_one]; ring
    refine ⟨k+1, ?_⟩
    omega
  · rintro ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra h
      have hle : k ≤ 1 := by omega
      have h2p : (2:ℕ)^k ≤ 2 := Nat.pow_le_pow_right (by norm_num) hle
      omega
    have h1 : k = (k-1) + 1 := by omega
    have heq : (2:ℕ)^k = 2^(k-1) * 2 := pow_two_pred k (by omega)
    have hpow : (2:ℕ)^k + 2 = 2 * (2^(k-1) + 1) := by
      rw [heq]; ring
    have hmul : (2:ℕ) * ((n+1)/2) = n+1 := Nat.mul_div_cancel' h2
    rw [hk] at hmul
    exact ⟨k-1, by omega⟩

lemma sp_even (n : ℕ) (hn : 4 ≤ n) (he : (2:ℕ) ∣ n) : ¬ specialIndex n := by
  rintro ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz] at hk
    omega
  have h1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hp : (2:ℕ)^k % 2 = 0 := by
    rw [pow_two_pred k h1]
    omega
  omega


lemma est_all (B : PowerSeries ℤ) (h0 : coeff 0 B = 0) (h1 : coeff 1 B = 1)
    (hE : B * scaledRatio B = scaledSquareSubstitution B) :
    ∀ N : ℕ, ∀ m : ℕ, 2 ≤ m → m ≤ N →
      (2:ℤ) ∣ coeff m B ∧ ((coeff m B ≡ 2 [ZMOD 4]) ↔ specialIndex m) ∧
        (¬specialIndex m → (4:ℤ) ∣ coeff m B) := by
  intro N
  induction N with
  | zero => intro m hm hN; omega
  | succ N ih =>
    intro m hm hN
    rcases Nat.eq_or_lt_of_le hN with heq | hlt
    · rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m from by omega) with h2 | h3 | hmn
      · -- base case m = 2
        subst h2
        have hb2 := bb2 B h0 h1 hE
        refine ⟨by omega, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by rw [hb2]⟩,
          fun hn => absurd (⟨0, by norm_num⟩ : specialIndex 2) hn⟩
      · subst h3
        -- base case m = 3
        have hb2 := bb2 B h0 h1 hE
        have hb3 := bb3 B h0 h1 hb2 hE
        refine ⟨by omega, ⟨fun _ => ⟨1, by norm_num⟩,
            fun _ => by rw [hb3]; rw [Int.ModEq]; norm_num⟩,
          fun hn => absurd (⟨1, by norm_num⟩ : specialIndex 3) hn⟩
      · -- inductive step, m ≥ 4
        have heven : ∀ k ∈ Finset.Icc 2 (m-1), (2:ℤ) ∣ coeff k B := by
          intro k hk
          have h2 : (2:ℕ) ≤ k ∧ k ≤ m-1 := Finset.mem_Icc.mp hk
          exact (ih k (by omega) (by omega)).1
        by_cases hd : (2:ℕ) ∣ m+1
        · have hc := cong8 B h0 h1 hE m hmn heven
          rw [if_pos hd] at hc
          have hIHM := ih ((m+1)/2) (by omega) (by omega)
          have hsp := sp_half m hmn hd
          obtain ⟨hstep1, hstep2⟩ := int_case (coeff m B) (coeff ((m+1)/2) B) hc hIHM.1
          have h1d : (4:ℤ) ∣ 2 - coeff m B ↔ (4:ℤ) ∣ 2 - coeff ((m+1)/2) B := by
            constructor
            · intro h; exact Int.modEq_iff_dvd.mp (hstep1.mp (Int.modEq_iff_dvd.mpr h))
            · intro h; exact Int.modEq_iff_dvd.mp (hstep1.mpr (Int.modEq_iff_dvd.mpr h))
          refine ⟨by omega,
            ⟨fun hx => hsp.mp (hIHM.2.1.mp (hstep1.mp hx)),
              fun hs => hstep1.mpr (hIHM.2.1.mpr (hsp.mpr hs))⟩,
            fun hn => hstep2 (hIHM.2.2 (fun hh => hn (hsp.mp hh)))⟩
        · have hc := cong8 B h0 h1 hE m hmn heven
          rw [if_neg hd] at hc
          have hodd : (2:ℕ) ∣ m := by omega
          have h4 : (4:ℤ) ∣ coeff m B := by omega
          refine ⟨by omega,
            ⟨fun hx => absurd (Int.modEq_iff_dvd.mp hx) (by omega),
              fun hs => absurd hs (sp_even m hmn hodd)⟩,
            fun _ => h4⟩
    · exact ih m hm (by omega)

lemma est_final (B : PowerSeries ℤ) (h0 : coeff 0 B = 0) (h1 : coeff 1 B = 1)
    (hE : B * scaledRatio B = scaledSquareSubstitution B) (n : ℕ) (hn : 1 < n) :
    ((coeff n B ≡ 2 [ZMOD 4]) ↔ specialIndex n) ∧
      (¬specialIndex n → (4:ℤ) ∣ coeff n B) := by
  have h := est_all B h0 h1 hE n n (by omega) (by omega)
  exact ⟨h.2.1, h.2.2⟩

end Aux
end

theorem OMA.solution : type_of% @OMA.S_oeis_a378259.main := by
  intro B hc0 hc1 hE n hn
  have h0 : coeff 0 B = 0 := by simpa using hc0
  exact Aux.est_final B h0 hc1 hE n hn
```
