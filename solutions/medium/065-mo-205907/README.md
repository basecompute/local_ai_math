# 065 · Degree of Chebyshev polynomial necessary

- **Problem id:** `mo-205907` · **Tier:** medium · **Source:** MathOverflow — https://mathoverflow.net/questions/205907
- **lefttosolve.com:** https://lefttosolve.com/p/mo-205907 (open at launch; first solved there 2026-11-28; reference proof 73 lines)
- **Exactly what the model saw:** [`problems/medium/065-mo-205907/`](../../../problems/medium/065-mo-205907/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

In general, given $0<a<1$, I want to find a polynomial $f(x)\in\Bbb R[x]$ such that $f(x)\in[1-\frac{a}2,1+\frac{a}2]$ at every $x\in[1-a,1+a]$ and $f(0)=0$. What is minimum degree that is needed and maximum degree that will suffice?

## Lean target

`OMA.S_mo_205907.main` in `OMAStatements.S_mo_205907`:

```lean
theorem main : ∀ a : ℝ, 0<a → a<1 → ∀ d : ℕ,
    (∃ f : ℝ[X], f.natDegree ≤ d ∧ f.eval 0 = 0 ∧
      ∀ x ∈ Set.Icc (1-a) (1+a), f.eval x ∈ Set.Icc (1-a/2) (1+a/2)) ↔
    ⌈Real.arcosh (2/a) / Real.arcosh (1/a)⌉₊ ≤ d
```

## Outcome

**Solved** on attempt 1 of 3 (137,756 output tokens, proof).

Totals over all attempts: 1 attempt(s), 137,756 output tokens, 10,746,855 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 137,756 | 244,171 | 10,746,855 | 89 | 89 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_205907

namespace OMA.Aux
open Polynomial Polynomial.Chebyshev Real Set

/-- `T m` is positive on `[1, ∞)`. -/
lemma T_eval_cosh_pos {m : ℤ} {y : ℝ} (hy : 1 ≤ y) : 0 < (T ℝ m).eval y := by
  have h : y = cosh (arcosh y) := (cosh_arcosh hy).symm
  rw [h, T_real_cosh]
  exact cosh_pos _

/-- `|T m x| ≤ 1` for `x ∈ [-1,1]`. -/
lemma abs_T_le_one {m : ℤ} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |(T ℝ m).eval x| ≤ 1 := by
  have h : x = cos (arccos x) := (cos_arccos hx.1 hx.2).symm
  rw [h, T_real_cos]
  exact abs_cos_le_one _

lemma neg_one_pow_even {m : ℕ} (h : Even m) : ((-1 : ℝ) ^ m) = 1 := by
  obtain ⟨j, rfl⟩ := h
  norm_num

lemma neg_one_pow_odd {m : ℕ} (h : Odd m) : ((-1 : ℝ) ^ m) = -1 := by
  obtain ⟨j, rfl⟩ := h
  simp [pow_add, pow_mul]

/-- Chebyshev's bound: if `p` has degree `≤ n` and `|p| ≤ 1` on `[-1,1]`, then for `y > 1`
one has `p y ≤ T n y`. -/
theorem cheb_bound {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hbd : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) {y : ℝ} (hy : (1 : ℝ) < y) :
    p.eval y ≤ (T ℝ n).eval y := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_refl 1⟩
    obtain ⟨a, rfl⟩ := show ∃ c, p = C c from ⟨p.coeff 0, eq_C_of_natDegree_le_zero hp⟩
    have ha : -1 ≤ a ∧ a ≤ 1 := by
      have hz := hbd 1 h1
      simp only [abs_le, eval_C] at hz ⊢
      exact hz
    have hT : (T ℝ (0 : ℕ)) = (1 : ℝ[X]) := by simpa using T_zero ℝ
    simp only [eval_C, hT, eval_one]
    linarith
  · have hy1 : (1 : ℝ) ≤ y := le_of_lt hy
    have hTy : 0 < (T ℝ n).eval y := T_eval_cosh_pos hy1
    by_contra hc
    push Not at hc
    set c0 := p.eval y / (T ℝ n).eval y with hc0e
    have hc0 : 1 < c0 := by
      rw [hc0e]
      exact (one_lt_div hTy).mpr hc
    have hc0n : c0 ≠ 0 := ne_of_gt (lt_trans zero_lt_one hc0)
    set xx : ℕ → ℝ := fun k => cos ((k : ℝ) * π / (n : ℝ)) with hxxe
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hxxr : ∀ k : ℕ, xx k = cos ((k : ℝ) * π / (n : ℝ)) := fun _ => rfl
    have hTT : ∀ k : ℕ, k ≤ n → (T ℝ n).eval (xx k) = (-1 : ℝ) ^ k := by
      intro k hkn
      have hmul : (n : ℝ) * ((k : ℝ) * π / (n : ℝ)) = (k : ℝ) * π := by field_simp
      have hc : (T ℝ n).eval (cos ((k : ℝ) * π / (n : ℝ))) =
          cos ((n : ℝ) * ((k : ℝ) * π / (n : ℝ))) := by
        simpa using T_real_cos (θ := (k : ℝ) * π / (n : ℝ)) (n := (n : ℤ))
      rw [hxxr k, hc, hmul, cos_nat_mul_pi]
    have hxxIcc : ∀ k : ℕ, xx k ∈ Icc (-1 : ℝ) 1 := fun k =>
      ⟨neg_one_le_cos _, cos_le_one _⟩
    have hpx : ∀ k : ℕ, k ≤ n → |p.eval (xx k)| ≤ 1 := fun k hkn => hbd _ (hxxIcc k)
    set g := (C c0) * T ℝ n - p with hge
    have hgfun : ∀ x : ℝ, g.eval x = c0 * (T ℝ n).eval x - p.eval x := by
      intro x
      rw [hge, eval_sub, eval_mul, eval_C]
    have hgy : g.eval y = 0 := by
      rw [hgfun, hc0e, div_mul_cancel₀ _ hTy.ne']
      ring
    have hgs : ∀ k : ℕ, k ≤ n → g.eval (xx k) = c0 * ((-1 : ℝ) ^ k) - p.eval (xx k) := by
      intro k hkn
      rw [hgfun, hTT k hkn]
    have hgnz : g ≠ 0 := by
      intro h0
      have h1 := congr_arg (fun q : ℝ[X] => q.eval (xx 0)) h0
      rw [hgs 0 (by linarith)] at h1
      have hb := abs_le.mp (hpx 0 (by linarith))
      norm_num at h1
      linarith [hc0]
    have hth : ∀ k : ℕ, k ≤ n → ((k : ℝ) * π / (n : ℝ)) ∈ Icc (0 : ℝ) π := by
      intro k hkn
      constructor
      · refine div_nonneg (mul_nonneg (by positivity) (le_of_lt pi_pos)) (le_of_lt hnR)
      · rw [div_le_iff₀ hnR]
        have hkk : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        nlinarith [pi_pos]
    have hdec : ∀ (k l : ℕ), k ≤ n → l ≤ n → k < l → xx l < xx k := by
      intro k l hkn hll hkl
      have h1 := hth k hkn
      have h2 := hth l hll
      have hlt : ((k : ℝ) * π / (n : ℝ)) < ((l : ℝ) * π / (n : ℝ)) := by
        rw [div_lt_div_iff₀ hnR hnR]
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hkl) pi_pos)
          hnR
      exact strictAntiOn_cos h1 h2 hlt
    have hant : ∀ (k l : ℕ), k ≤ n → l ≤ n → k ≤ l → xx l ≤ xx k := by
      intro k l hkn hll hkl
      by_cases h : k = l
      · subst h
        exact le_refl _
      · exact (hdec k l hkn hll (Nat.lt_of_le_of_ne hkl h)).le
    have hsign : ∀ (k : ℕ), k < n →
        (0 < g.eval (xx k) ∧ g.eval (xx (k + 1)) < 0) ∨
          (g.eval (xx k) < 0 ∧ 0 < g.eval (xx (k + 1))) := by
      intro k hkn
      have hk1 : (k + 1 : ℕ) ≤ n := by omega
      have hkn : k ≤ n := by omega
      have h1 := hgs k hkn
      have h2 : g.eval (xx (k + 1)) = c0 * ((-1 : ℝ) ^ (k + 1)) - p.eval (xx (k + 1)) :=
        hgs (k + 1) hk1
      have hb1 := abs_le.mp (hpx k hkn)
      have hb2 := abs_le.mp (hpx (k + 1) hk1)
      rcases Nat.even_or_odd k with he | ho
      · left
        have hpk : (-1 : ℝ) ^ k = 1 := neg_one_pow_even he
        have hnp : (-1 : ℝ) ^ (k + 1) = -1 := by
          rw [pow_succ, hpk]
          norm_num
        rw [h1, hpk, mul_one, h2, hnp, mul_neg, mul_one]
        constructor <;> linarith
      · right
        have hpk : (-1 : ℝ) ^ k = -1 := neg_one_pow_odd ho
        have hnp : (-1 : ℝ) ^ (k + 1) = 1 := by
          rw [pow_succ, hpk]
          norm_num
        rw [h1, hpk, mul_neg, mul_one, h2, hnp, mul_one]
        constructor <;> linarith
    have hroot : ∀ k : ℕ, k < n → ∃ t ∈ Ioo (xx (k + 1)) (xx k), g.eval t = 0 := by
      intro k hkn
      have hkn' : k ≤ n := by linarith
      have hxlt : xx (k + 1) < xx k := hdec k (k + 1) hkn' (by omega) (by omega)
      have hcont : ContinuousOn (fun x : ℝ => g.eval x) (Icc (xx (k + 1)) (xx k)) :=
        (Polynomial.continuous g).continuousOn
      rcases hsign k hkn with ⟨hp1, hn1⟩ | ⟨hn1, hp1⟩
      · obtain ⟨t, ht, h3⟩ := intermediate_value_Ioo hxlt.le hcont ⟨hn1, hp1⟩
        exact ⟨t, ht, h3⟩
      · obtain ⟨t, ht, h3⟩ := intermediate_value_Ioo' hxlt.le hcont ⟨hn1, hp1⟩
        exact ⟨t, ht, h3⟩
    set t : Fin (n + 1) → ℝ :=
      fun k => if h : k.val < n then Classical.choose (hroot k.val h) else y with htdef
    have hloc : ∀ (k : Fin (n + 1)), k.val < n →
        xx (k.val + 1) < t k ∧ t k < xx k.val ∧ g.eval (t k) = 0 := by
      intro k hk
      have h1 : t k = Classical.choose (hroot k.val hk) := dif_pos hk
      have h2 := Classical.choose_spec (hroot k.val hk)
      have h3 : xx (k.val + 1) < Classical.choose (hroot k.val hk) ∧
          Classical.choose (hroot k.val hk) < xx k.val ∧
            g.eval (Classical.choose (hroot k.val hk)) = 0 :=
        ⟨(Set.mem_Ioo.mp h2.1).1, (Set.mem_Ioo.mp h2.1).2, h2.2⟩
      rw [← h1] at h3
      exact h3
    have htne : ∀ (k : Fin (n + 1)), ¬ (k.val < n) → t k = y := fun k hk => dif_neg hk
    have ht0 : ∀ (k : Fin (n + 1)), g.eval (t k) = 0 := by
      intro k
      by_cases hk : k.val < n
      · exact (hloc k hk).2.2
      · rw [htne k hk, hgy]
    have ht_lt : ∀ (k : Fin (n + 1)), k.val < n → t k < y := by
      intro k hk
      have h1 := (hloc k hk).2.1
      have h2 : xx k.val ≤ (1 : ℝ) := (hxxIcc k.val).2
      linarith
    have hval : ∀ (k : Fin (n + 1)), k.val < n → xx (k.val + 1) < t k := fun k hk => (hloc k hk).1
    have hval2 : ∀ (k : Fin (n + 1)), k.val < n → t k < xx k.val := fun k hk => (hloc k hk).2.1
    have ht_inj : Function.Injective t := by
      intro k l hl
      by_contra hne
      rcases lt_or_gt_of_ne hne with hkl | hkl
      · have hv : k.val < l.val := Fin.lt_iff_val_lt_val.mp hkl
        by_cases hl' : l.val < n
        · have h1 := hval2 l hl'
          have h2 := hval k (lt_trans hv hl')
          have h3 : xx l.val ≤ xx (k.val + 1) :=
            hant (k.val + 1) l.val (by omega) (by omega) (by omega)
          linarith
        · have hv2 : l.val = n := by
            have h2 : l.val ≤ n := by omega
            omega
          rw [htne l (by omega : ¬ (l.val < n))] at hl
          linarith [ht_lt k (by omega : k.val < n)]
      · have hv : l.val < k.val := Fin.lt_iff_val_lt_val.mp hkl
        by_cases hk' : k.val < n
        · have h1 := hval2 k hk'
          have h2 := hval l (lt_trans hv hk')
          have h3 : xx k.val ≤ xx (l.val + 1) :=
            hant (l.val + 1) k.val (by omega) (by omega) (by omega)
          linarith
        · have hv2 : k.val = n := by
            have h2 : k.val ≤ n := by omega
            omega
          rw [htne k (by omega : ¬ (k.val < n))] at hl
          linarith [ht_lt l (by omega : l.val < n)]
    have hgdeg : g.natDegree ≤ n := by
      rw [hge]
      have h1 : ((C c0) * T ℝ n).natDegree = n := by
        rw [natDegree_C_mul hc0n, natDegree_T]
        simp
      refine le_trans (natDegree_sub_le _ _) ?_
      rw [h1]
      exact Nat.max_le.mpr ⟨le_refl n, hp⟩
    have hcard : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin _
    have hz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero g ht_inj ht0
      (by rw [hcard]; omega)
    exact absurd hz hgnz

end OMA.Aux

open Polynomial Polynomial.Chebyshev Real Set
open OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_205907.main := by
  intro a ha0 ha1 d
  have h1a : (1 : ℝ) < 1 / a := (one_lt_div ha0).mpr ha1
  have h2ap : (0 : ℝ) < 2 / a := div_pos (by norm_num) ha0
  have h12a : (1 : ℝ) < 2 / a := by
    have h : (2 : ℝ) / a = 2 * (1 / a) := by ring
    rw [h]
    nlinarith [h1a]
  have h2a1 : (1 : ℝ) ≤ 2 / a := le_of_lt h12a
  have h1a1 : (1 : ℝ) ≤ 1 / a := le_of_lt h1a
  have haN : (a : ℝ) ≠ 0 := ne_of_gt ha0
  constructor
  · -- necessity
    rintro ⟨f, hfd, hf0, hf⟩
    have hu_deg : (C a * X + C (1 : ℝ)).natDegree ≤ 1 := by
      refine Nat.le_trans (natDegree_add_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
      · exact (natDegree_C_mul_X a haN).le
      · simp
    have hq1 : (f.comp (C a * X + C 1) - C 1).natDegree ≤ d := by
      refine Nat.le_trans (natDegree_sub_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
      · refine Nat.le_trans natDegree_comp_le ?_
        have hz := Nat.mul_le_mul_left (natDegree f) hu_deg
        rw [Nat.mul_one] at hz
        exact Nat.le_trans hz hfd
      · simp
    set q : ℝ[X] := C (2 / a) * (f.comp (C a * X + C 1) - C 1) with hqe
    have hq_deg : q.natDegree ≤ d := by
      rw [hqe, natDegree_C_mul h2ap.ne']
      exact hq1
    have hq_eval : ∀ s : ℝ, q.eval s = (2 / a) * (f.eval (a * s + 1) - 1) := by
      intro s
      have h1 : ((C a * X + C (1 : ℝ)) : ℝ[X]).eval s = a * s + 1 := by
        simp only [eval_add, eval_mul, eval_X, eval_C]
      rw [hqe, eval_mul, eval_sub, eval_comp, h1, eval_C, eval_C]
      try ring
    have hq_bound : ∀ s ∈ Icc (-1 : ℝ) 1, |q.eval s| ≤ 1 := by
      intro s hs
      have hI : (a * s + 1 : ℝ) ∈ Icc (1 - a) (1 + a) := by
        constructor
        · have : (-a : ℝ) ≤ a * s := by
            simpa using mul_le_mul_of_nonneg_left hs.1 ha0.le
          linarith
        · have : (a * s : ℝ) ≤ a := by
            simpa using mul_le_mul_of_nonneg_left hs.2 ha0.le
          linarith
      obtain ⟨hb1, hb2⟩ := hf _ hI
      have hz : |f.eval (a * s + 1) - 1| ≤ a / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hq_eval, abs_mul, abs_of_pos h2ap]
      have hc : (2 : ℝ) / a * (a / 2) = 1 := by field_simp
      have hle : (2 : ℝ) / a * |f.eval (a * s + 1) - 1| ≤ (2 : ℝ) / a * (a / 2) :=
        mul_le_mul_of_nonneg_left hz (le_of_lt h2ap)
      linarith
    set q2 : ℝ[X] := -q.comp (-X) with hq2e
    have hq2_eval : ∀ s : ℝ, q2.eval s = -q.eval (-s) := by
      intro s
      show (-q.comp (-X)).eval s = -q.eval (-s)
      rw [eval_neg, eval_comp, eval_neg, eval_X]
    have hq2_bound : ∀ s ∈ Icc (-1 : ℝ) 1, |q2.eval s| ≤ 1 := by
      intro s hs
      have hs' : ((-s : ℝ)) ∈ Icc (-1 : ℝ) 1 := by
        simp only [Set.mem_Icc] at hs ⊢
        constructor <;> linarith
      rw [hq2_eval, abs_neg]
      exact hq_bound _ hs'
    have hq2_deg : q2.natDegree ≤ d := by
      rw [hq2e]
      refine Nat.le_trans (natDegree_neg _).le (Nat.le_trans natDegree_comp_le ?_)
      have hnX : ((-X : ℝ[X])).natDegree ≤ 1 := by
        rw [natDegree_neg, natDegree_X]
      have hz := Nat.mul_le_mul_left (natDegree q) hnX
      rw [Nat.mul_one] at hz
      exact Nat.le_trans hz hq_deg
    have hq2v : q2.eval (1 / a) = 2 / a := by
      rw [hq2_eval, hq_eval]
      have h : (a : ℝ) * -(1 / a) + 1 = 0 := by
        have h2 : (a : ℝ) * (1 / a) = 1 := by field_simp
        linarith
      rw [h, hf0]
      ring
    have hbound : (2 : ℝ) / a ≤ (T ℝ d).eval (1 / a) :=
      le_trans (le_of_eq hq2v.symm) (cheb_bound hq2_deg hq2_bound h1a)
    have hcosh : (T ℝ d).eval (1 / a) = cosh ((d : ℝ) * arcosh (1 / a)) :=
      calc (T ℝ d).eval (1 / a)
        _ = (T ℝ d).eval (cosh (arcosh (1 / a))) := by rw [cosh_arcosh h1a1]
        _ = cosh ((d : ℝ) * arcosh (1 / a)) :=
          T_real_cosh (θ := arcosh (1 / a)) (n := (d : ℤ))
    have hd0 : (0 : ℝ) ≤ (d : ℝ) * arcosh (1 / a) :=
      mul_nonneg (Nat.cast_nonneg d) (arcosh_nonneg h1a1)
    have hrho : arcosh (2 / a) / arcosh (1 / a) ≤ (d : ℝ) := by
      rw [div_le_iff₀ (arcosh_pos h1a)]
      have h1 : arcosh (2 / a) ≤ arcosh (cosh ((d : ℝ) * arcosh (1 / a))) :=
        (arcosh_le_arcosh (by positivity : (0 : ℝ) < 2 / a) (cosh_pos _)).mpr
          (hcosh ▸ hbound)
      rwa [arcosh_cosh hd0] at h1
    exact Nat.ceil_le.mpr hrho
  · -- sufficiency
    intro hcd
    have hrho : arcosh (2 / a) / arcosh (1 / a) ≤ (d : ℝ) := Nat.ceil_le.mp hcd
    have hpos1 : (0 : ℝ) < arcosh (1 / a) := arcosh_pos h1a
    have hle2 : arcosh (2 / a) ≤ (d : ℝ) * arcosh (1 / a) := (div_le_iff₀ hpos1).mp hrho
    set cT : ℝ := (T ℝ d).eval (1 / a) with hcTe
    have hcT2 : (2 : ℝ) / a ≤ cT := by
      have h2 : (T ℝ d).eval (cosh (arcosh (1 / a))) = cosh ((d : ℝ) * arcosh (1 / a)) :=
        T_real_cosh (θ := arcosh (1 / a)) (n := (d : ℤ))
      have h3 : cosh (arcosh (2 / a)) ≤ cosh ((d : ℝ) * arcosh (1 / a)) := by
        refine cosh_le_cosh.mpr ?_
        rw [abs_of_nonneg (arcosh_nonneg h2a1),
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) hpos1.le)]
        exact hle2
      calc (2 : ℝ) / a = cosh (arcosh (2 / a)) := (cosh_arcosh h2a1).symm
        _ ≤ cosh ((d : ℝ) * arcosh (1 / a)) := h3
        _ = (T ℝ d).eval (cosh (arcosh (1 / a))) := h2.symm
        _ = cT := by rw [hcTe, cosh_arcosh h1a1]
    have hcT0 : (0 : ℝ) < cT := lt_of_lt_of_le h2ap hcT2
    set u : ℝ[X] := C (-(1 / a)) * X + C (1 / a) with hue
    have hu_eval : ∀ x : ℝ, u.eval x = (1 - x) / a := by
      intro x
      show (C (-(1 / a)) * X + C (1 / a)).eval x = (1 - x) / a
      rw [eval_add, eval_mul, eval_X, eval_C, eval_C]
      ring
    have h1ap : (0 : ℝ) < 1 / a := div_pos zero_lt_one ha0
    have hu_deg : u.natDegree ≤ 1 := by
      rw [hue]
      refine Nat.le_trans (natDegree_add_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
      · exact (natDegree_C_mul_X (-(1 / a)) (neg_ne_zero.mpr h1ap.ne')).le
      · simp
    set f : ℝ[X] := (1 : ℝ[X]) - C cT⁻¹ * (T ℝ d).comp u with hfe
    have hf_eval : ∀ x : ℝ, f.eval x = 1 - (T ℝ d).eval (u.eval x) * cT⁻¹ := by
      intro x
      rw [hfe, eval_sub, eval_one, eval_mul, eval_C, eval_comp]
      try ring
    have hf_deg : f.natDegree ≤ d := by
      rw [hfe]
      refine Nat.le_trans (natDegree_sub_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
      · simp
      · have h9 : (C cT⁻¹ * (T ℝ d).comp u).natDegree = ((T ℝ d).comp u).natDegree :=
          natDegree_C_mul (show (cT⁻¹ : ℝ) ≠ 0 from inv_ne_zero hcT0.ne')
        rw [h9]
        refine Nat.le_trans natDegree_comp_le ?_
        have hz : (T ℝ d).natDegree = d := by
          rw [natDegree_T]
          simp
        calc ((T ℝ d).natDegree : ℕ) * u.natDegree = d * u.natDegree := by rw [hz]
          _ ≤ d * 1 := Nat.mul_le_mul_left d hu_deg
          _ = d := Nat.mul_one d
    have hf0 : f.eval 0 = 0 := by
      have h1 : u.eval 0 = (1 : ℝ) / a := by
        rw [hu_eval, sub_zero]
      have h2 : (T ℝ d).eval ((1 : ℝ) / a) = cT := rfl
      rw [hf_eval, h1, h2]
      rw [mul_inv_cancel₀ hcT0.ne']
      norm_num
    have hdiv : cT⁻¹ ≤ a / 2 := by
      have h1 : cT⁻¹ ≤ (2 / a)⁻¹ := (inv_le_inv₀ hcT0 h2ap).mpr hcT2
      have h2 : (2 / a : ℝ)⁻¹ = a / 2 := by field_simp
      rw [h2] at h1
      exact h1
    have hf_bound : ∀ x ∈ Icc (1 - a) (1 + a),
        f.eval x ∈ Icc (1 - a / 2) (1 + a / 2) := by
      intro x hx
      have hTb : |(T ℝ d).eval (u.eval x)| ≤ 1 := by
        have hx' : (u.eval x : ℝ) ∈ Icc (-1 : ℝ) 1 := by
          rw [hu_eval]
          have ha3 : |(1 - x : ℝ)| ≤ a := by
            simp only [Set.mem_Icc] at hx
            exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have h4 : |(1 - x : ℝ) / a| ≤ 1 := by
            rw [abs_div, abs_of_pos ha0, div_le_one ha0]
            exact ha3
          exact Set.mem_Icc.mpr (abs_le.mp h4)
        exact abs_T_le_one hx'
      have h8 : |(T ℝ d).eval (u.eval x) * cT⁻¹| ≤ a / 2 := by
        have h7 : |(T ℝ d).eval (u.eval x) * cT⁻¹| ≤ 1 * cT⁻¹ := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hcT0)]
          exact mul_le_mul_of_nonneg_right hTb (le_of_lt (inv_pos.mpr hcT0))
        have h9 : (1 : ℝ) * cT⁻¹ ≤ a / 2 := by
          rw [one_mul]
          exact hdiv
        exact h7.trans h9
      rw [hf_eval]
      obtain ⟨p1, p2⟩ := abs_le.mp h8
      simp only [Set.mem_Icc]
      constructor <;> linarith
    exact ⟨f, hf_deg, hf0, hf_bound⟩
```
