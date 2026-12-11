# 066 · Are there any conditions on the moments that make a measure a probability measure?

- **Problem id:** `mo-319396` · **Tier:** medium · **Source:** MathOverflow — https://mathoverflow.net/questions/319396
- **lefttosolve.com:** https://lefttosolve.com/p/mo-319396 (open at launch; first solved there 2026-11-28; reference proof 73 lines)
- **Exactly what the model saw:** [`problems/medium/066-mo-319396/`](../../../problems/medium/066-mo-319396/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

For a positive Borel measure $\mu$ on the real line interval $[-1, 1]$, let $\displaystyle{m_n = \int_{-\infty}^\infty x^n d\mu(x)}$, i.e. the $n$th moments of the measure. Are there any conditions on $m_n$, $n \ge 1$, for when $\mu$ can be made into a probability measure, i.e. $\mu(\mathbb{R}) < \infty$? Recall that the moments of a uniform distribution on $[-1,1]$ are $1/(n+1)$ for even $n$. The measure given by density $p(x)= 1/(2|x|)$ for $x \in [-1,1]$ has moments $1/n$ for even $n$. So it seems that two moment sequences with very similar asymptotic behavior can give different answers to this question.

Edit:
Actually, consider the additional example of the densities $1/(4\sqrt{x})$ and $1/4(1/x-1/\sqrt{x})$ in $[-1,1]$ which have even moments $1/(2n+1)$ and $1/(2n(2n+1))$ respectively. So some sort of upper bound condition on the moments is certainly out of the question. In fact, are there two measures $\mu$ with and $\nu$ that both have the moment sequence $m_1,m_2,...$ where one is finite and the other is infinite?

## Lean target

`OMA.S_mo_319396.main` in `OMAStatements.S_mo_319396`:

```lean
theorem main :
    (∀ μ : Measure I, (∀ n : ℕ, 0<n → Integrable (fun x:I => x.val^n) μ) →
      μ univ = μ {origin} + ∑' j : ℕ, ENNReal.ofReal (term (moment μ) j)) ∧
    (∃ μ ν : Measure I, μ univ = 1 ∧ ν univ = ⊤ ∧ ∀ n : ℕ, 0<n →
      Integrable (fun x : I => x.val^n) μ ∧ Integrable (fun x : I => x.val^n) ν ∧
      moment μ n = moment ν n)
```

## Outcome

**Solved** on attempt 1 of 3 (94,129 output tokens, proof).

Totals over all attempts: 1 attempt(s), 94,129 output tokens, 6,181,820 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 94,129 | 168,971 | 6,181,820 | 82 | 84 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_319396

open MeasureTheory Set BigOperators
open scoped ENNReal
open OMA.S_mo_319396

namespace OMA.Aux

theorem part1 :
    ∀ μ : Measure I, (∀ n : ℕ, 0 < n → Integrable (fun x : I => x.val ^ n) μ) →
      μ univ = μ {origin} + ∑' j : ℕ, ENNReal.ofReal (term (moment μ) j) := by
  intro μ hint
  have heqsum (x : I) (j : ℕ) :
      x.val ^ 2 * (1 - x.val ^ 2) ^ j =
        ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * x.val ^ (2 * i + 2) := by
    have h : (1 - x.val ^ 2) ^ j =
        ∑ i ∈ Finset.range (j + 1), (-x.val ^ 2) ^ i * (1 : ℝ) ^ (j - i) * (j.choose i : ℝ) := by
      rw [show (1 - x.val ^ 2 : ℝ) = (-(x.val ^ 2) + 1) by ring, add_pow]
    calc x.val ^ 2 * (1 - x.val ^ 2) ^ j
        = ∑ i ∈ Finset.range (j + 1),
            x.val ^ 2 * ((-x.val ^ 2) ^ i * (1 : ℝ) ^ (j - i) * (j.choose i : ℝ)) := by
          rw [h, Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * x.val ^ (2 * i + 2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hp : (-x.val ^ 2 : ℝ) ^ i = (-1 : ℝ) ^ i * x.val ^ (2 * i) := by
            rw [show (-(x.val ^ 2) : ℝ) = (-1 : ℝ) * x.val ^ 2 by ring, mul_pow, pow_mul]
          rw [hp, one_pow, pow_add]
          ring
  have hterm (j : ℕ) :
      (∫ x : I, x.val ^ 2 * (1 - x.val ^ 2) ^ j ∂μ) = term (moment μ) j := by
    have hf : (fun x : I => x.val ^ 2 * (1 - x.val ^ 2) ^ j) =
        (fun x : I => ∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (j.choose i : ℝ) * x.val ^ (2 * i + 2)) := by
      funext x; exact heqsum x j
    have he : term (moment μ) j =
        ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * moment μ (2 * i + 2) := rfl
    rw [hf, he]
    have hintg (i : ℕ) :
        Integrable (fun x : I => (-1 : ℝ) ^ i * (j.choose i : ℝ) * x.val ^ (2 * i + 2)) μ :=
      (hint (2 * i + 2) (by omega)).const_mul _
    refine (integral_finsetSum (Finset.range (j + 1)) (fun i _ => hintg i)).trans
      (Finset.sum_congr rfl (fun i _ => ?_))
    · rw [integral_const_mul]
      rfl
  have hfi (j : ℕ) : Integrable (fun x : I => x.val ^ 2 * (1 - x.val ^ 2) ^ j) μ := by
    have hfj : (fun x : I => ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ i * (j.choose i : ℝ) * x.val ^ (2 * i + 2))
        = (fun x : I => x.val ^ 2 * (1 - x.val ^ 2) ^ j) := by
      funext x; exact (heqsum x j).symm
    have h : Integrable (fun x : I => ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ i * (j.choose i : ℝ) * x.val ^ (2 * i + 2)) μ :=
      integrable_finsetSum (Finset.range (j + 1))
        (fun i _ => (hint (2 * i + 2) (by omega)).const_mul ((-1 : ℝ) ^ i * (j.choose i : ℝ)))
    rw [hfj] at h
    exact h
  have hsq_le (x : I) : x.val ^ 2 ≤ 1 := by
    have h := sq_le_sq₀ (abs_nonneg (x.val)) zero_le_one |>.mpr (abs_le.mpr ⟨x.2.1, x.2.2⟩)
    rwa [sq_abs, one_pow] at h
  have hnn (j : ℕ) : 0 ≤ᵐ[μ] (fun x : I => x.val ^ 2 * (1 - x.val ^ 2) ^ j) :=
    Filter.Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _)
      (pow_nonneg (sub_nonneg.mpr (hsq_le x)) j))
  have hzero :
      (∑' j : ℕ, ENNReal.ofReal ((origin : I).val ^ 2 * (1 - (origin : I).val ^ 2) ^ j)) = 0 := by
    have hv : (origin : I).val = (0 : ℝ) := rfl
    rw [hv]
    simp
  have hne (x : I) (hx0 : x.val ≠ 0) :
      (∑' j : ℕ, ENNReal.ofReal (x.val ^ 2 * (1 - x.val ^ 2) ^ j)) = 1 := by
    have hb : 0 ≤ x.val ^ 2 := sq_nonneg _
    have h1 : x.val ^ 2 ≤ 1 := hsq_le x
    have hg : 0 ≤ 1 - x.val ^ 2 := sub_nonneg.mpr h1
    have hp : 0 < x.val ^ 2 := by
      have hpos : 0 < |x.val| := abs_pos.mpr hx0
      have h2 : 0 < |x.val| ^ 2 := pow_pos hpos 2
      rwa [sq_abs] at h2
    have hl : 1 - x.val ^ 2 < 1 := by linarith
    have hsum : Summable (fun j : ℕ => x.val ^ 2 * (1 - x.val ^ 2) ^ j) :=
      Summable.mul_left _ (hasSum_geometric_of_lt_one hg hl).summable
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun j : ℕ => x.val ^ 2 * (1 - x.val ^ 2) ^ j)
      (fun j => mul_nonneg hb (pow_nonneg hg j)) hsum]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hg hl]
    rw [show (1 : ℝ) - (1 - x.val ^ 2) = x.val ^ 2 by ring]
    rw [mul_inv_cancel₀ (pow_ne_zero 2 hx0)]
    exact ENNReal.ofReal_one
  have hmeas : MeasurableSet ({origin}ᶜ : Set I) :=
    (isClosed_singleton.measurableSet).compl
  have hpoint (x : I) :
      (∑' j : ℕ, ENNReal.ofReal (x.val ^ 2 * (1 - x.val ^ 2) ^ j)) =
        Set.indicator {origin}ᶜ (fun _ : I => (1 : ENNReal)) x := by
    by_cases hx : x = origin
    · subst hx
      have hmem : ¬ origin ∈ ({origin}ᶜ : Set I) := by simp
      rw [hzero, Set.indicator_apply, if_neg hmem]
    · have hval0 : x.val ≠ 0 := by
        intro hval
        apply hx
        exact Subtype.ext hval
      rw [hne x hval0, Set.indicator_apply, if_pos (by simpa using hx)]
  have hseries :
      (∑' j : ℕ, ENNReal.ofReal (term (moment μ) j)) =
        ∫⁻ x : I, ∑' j : ℕ, ENNReal.ofReal (x.val ^ 2 * (1 - x.val ^ 2) ^ j) ∂μ := by
    rw [lintegral_tsum (fun j => (by fun_prop :
      AEMeasurable (fun x : I => ENNReal.ofReal (x.val ^ 2 * (1 - x.val ^ 2) ^ j)) μ))]
    refine tsum_congr (fun j => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi j) (hnn j), hterm j]
  have hcompl : μ {origin}ᶜ = ∑' j : ℕ, ENNReal.ofReal (term (moment μ) j) := by
    rw [hseries, lintegral_congr_ae (Filter.Eventually.of_forall hpoint)]
    exact (lintegral_indicator_one hmeas).symm
  have hun : μ univ = μ {origin} + μ {origin}ᶜ := by
    have h : ({origin} : Set I) ∪ {origin}ᶜ = univ := Set.union_compl_self _
    have hdis : Disjoint ({origin} : Set I) {origin}ᶜ := by
      rw [Set.disjoint_left]; intro a h1 h2; exact h2 h1
    rw [← h, measure_union hdis hmeas]
  exact hun.trans (congr_arg (μ {origin} + ·) hcompl)

theorem part2 :
    ∃ μ ν : Measure I, μ univ = 1 ∧ ν univ = ⊤ ∧ ∀ n : ℕ, 0 < n →
      Integrable (fun x : I => x.val ^ n) μ ∧ Integrable (fun x : I => x.val ^ n) ν ∧
      moment μ n = moment ν n := by
  refine ⟨Measure.dirac origin, (⊤ : ENNReal) • Measure.dirac origin, ?_, ?_, ?_⟩
  · simp [Measure.dirac_apply]
  · rw [Measure.smul_apply]
    have h : Measure.dirac origin univ = (1 : ENNReal) := by simp
    rw [h]
    simp
  · intro n hn
    have hzeroPow : (origin : I).val ^ n = (0 : ℝ) := by
      have hv : (origin : I).val = 0 := rfl
      rw [hv, zero_pow (by omega : n ≠ 0)]
    refine ⟨integrable_dirac (by simp [hzeroPow]), ?_, ?_⟩
    · have aes : AEStronglyMeasurable (fun x : I => x.val ^ n) (Measure.dirac origin) := by fun_prop
      refine ⟨aes.smul_measure (⊤ : ENNReal), ?_⟩
      show ∫⁻ x, ‖(x.val : ℝ) ^ n‖ₑ ∂((⊤ : ENNReal) • Measure.dirac origin) < ∞
      rw [lintegral_smul_measure, lintegral_dirac, hzeroPow]
      simp
    · show (∫ x : I, x.val ^ n ∂Measure.dirac origin) =
          ∫ x : I, x.val ^ n ∂((⊤ : ENNReal) • Measure.dirac origin)
      rw [integral_smul_measure, integral_dirac, hzeroPow]
      simp

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_319396.main :=
  ⟨OMA.Aux.part1, OMA.Aux.part2⟩
```
