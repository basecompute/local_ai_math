# 059 · Derivative of characteristic polynomial of a graph and derivative of characteristic polynomial of a vertex-deleted subgraph have a common root

- **Problem id:** `mo-421810` · **Tier:** medium · **Source:** MathOverflow — https://mathoverflow.net/questions/421810
- **lefttosolve.com:** https://lefttosolve.com/p/mo-421810 (open at launch; first solved there 2026-11-28; reference proof 64 lines)
- **Exactly what the model saw:** [`problems/medium/059-mo-421810/`](../../../problems/medium/059-mo-421810/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Let $G$ be a simple graph and $G-i$ be one of its vertex-deleted subgraphs. Let $\phi(G,x)$ and $\phi(G-i,x)$ be the characteristic polynomials of $G$ and of $G-i$ respectively, with respect to their 0-1 adjacency matrices.

Suppose $\phi^\prime(G,x)$ and $\phi^\prime(G-i,x)$ have a common root $\lambda$. ($f^\prime(x)$ is the derivative of $f(x)$ with respect to $x$.) Does it follow that $\lambda$ is also a root of $\phi(G,x)$? In other words, must $\lambda$ be a multiple eigenvalue of $G$?

## Lean target

`OMA.S_mo_421810.main` in `OMAStatements.S_mo_421810`:

```lean
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))) (i : Fin (n+1)) (z : ℂ),
    Polynomial.aeval z (adj G).charpoly.derivative = 0 →
    Polynomial.aeval z ((adj G).submatrix i.succAbove i.succAbove).charpoly.derivative = 0 →
    Polynomial.aeval z (adj G).charpoly = 0
```

## Outcome

**Solved** on attempt 3 of 3 (145,052 output tokens, proof).

Totals over all attempts: 3 attempt(s), 401,264 output tokens, 27,708,202 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | timeout | 174,902 | 277,738 | 13,671,022 | 116 | 116 | 0 |
| 2 | gave_up | 81,310 | 89,262 | 1,557,068 | 39 | 38 | 0 |
| 3 | solved | 145,052 | 248,532 | 12,480,112 | 106 | 110 | 4 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_421810
import Mathlib

namespace OMA.Aux
open Polynomial Matrix Finset Classical Complex


/-- Reality lemma: a complex root of the derivative of a real polynomial splitting into real
linear factors is real. -/
lemma exists_real_of_derivative_aeval_eq_zero {n : ℕ} (v : Fin (n+1) → ℝ) {z : ℂ}
    (hz : Polynomial.aeval z
      ((∏ i : Fin (n+1), ((X : Polynomial ℝ) - C (v i)))).derivative = 0) : ∃ r : ℝ, (r : ℂ) = z := by
  refine ⟨z.re, Complex.ext_iff.mpr ⟨rfl, ?_⟩⟩
  by_contra h
  have hz_im : z.im ≠ 0 := fun h' => h (h'.symm)
  have key : ((∏ i : Fin (n+1), ((X : Polynomial ℝ) - C (v i)))).derivative
      = ∑ k : Fin (n+1), ∏ i ∈ Finset.univ.erase k, ((X : Polynomial ℝ) - C (v i)) := by
    rw [Polynomial.derivative_prod_finset]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one]
  rw [key] at hz
  simp only [Polynomial.aeval_def, Polynomial.eval₂_finsetSum, Polynomial.eval₂_finsetProd,
    Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at hz
  set w : Fin (n+1) → ℂ := fun i => z - (v i : ℂ) with hw
  have hzw : (∑ k : Fin (n+1), ∏ i ∈ Finset.univ.erase k, w i) = 0 := hz
  have hne : ∀ i : Fin (n+1), w i ≠ 0 := by
    intro i hi
    have := congrArg Complex.im hi
    simp only [hw, sub_im, ofReal_im, sub_zero, zero_im] at this
    exact hz_im this
  have hΔ0 : (∏ i : Fin (n+1), w i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne i
  have hpow : ∀ k : Fin (n+1),
      (∏ i ∈ Finset.univ.erase k, w i) = (∏ i : Fin (n+1), w i) * (w k)⁻¹ := by
    intro k
    have he : (∏ i ∈ Finset.univ.erase k, w i) * w k = ∏ i : Fin (n+1), w i :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ k)
    rw [← div_eq_mul_inv, eq_div_iff (hne k)]
    exact he
  have hz3' : (∏ i : Fin (n+1), w i) * ∑ k : Fin (n+1), (w k)⁻¹
      = ∑ k : Fin (n+1), ∏ i ∈ Finset.univ.erase k, w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (hpow k).symm
  have hz3 : (∏ i : Fin (n+1), w i) * ∑ k : Fin (n+1), (w k)⁻¹ = 0 := hz3'.trans hzw
  have hsum : ∑ k : Fin (n+1), (w k)⁻¹ = 0 :=
    (mul_eq_zero.mp hz3).resolve_left hΔ0
  have h2 : (∑ k : Fin (n+1), (w k)⁻¹).im = 0 := by rw [hsum]; simp
  simp only [Complex.im_sum] at h2
  simp only [Complex.inv_im, hw, sub_im, ofReal_im, sub_zero] at h2
  have hpos : 0 < ∑ k : Fin (n+1), (1 : ℝ) / Complex.normSq (w k) :=
    Finset.sum_pos (fun k _ => one_div_pos.mpr (Complex.normSq_pos.mpr (hne k)))
      (Finset.univ_nonempty (α := Fin (n+1)))
  have hfact : ∑ k : Fin (n+1), (-z.im) / Complex.normSq (w k)
      = (-z.im) * ∑ k : Fin (n+1), (1 : ℝ) / Complex.normSq (w k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [div_eq_mul_inv, one_div]
  rw [hfact] at h2
  exact absurd h2 (mul_ne_zero (neg_ne_zero.mpr hz_im) (ne_of_gt hpos))



lemma charmatrix_submatrix_succAbove {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) :
    (charmatrix A).submatrix i.succAbove i.succAbove = charmatrix (A.submatrix i.succAbove i.succAbove) := by
  classical
  refine Matrix.ext fun a b => ?_
  obtain rfl | hab := eq_or_ne a b
  · rw [submatrix_apply, charmatrix_apply_eq, charmatrix_apply_eq]
    rfl
  · rw [submatrix_apply,
      charmatrix_apply_ne _ (i.succAbove a) (i.succAbove b) (fun h => hab (Fin.succAbove_right_injective h)),
      charmatrix_apply_ne _ _ _ hab]
    rfl

lemma adjugate_charmatrix_diag {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) :
    (charmatrix A).adjugate i i = (charmatrix (A.submatrix i.succAbove i.succAbove)).det := by
  classical
  rw [adjugate_fin_succ_eq_det_submatrix]
  have he1 : ((i : ℕ) + (i : ℕ) : ℕ) = 2 * i.val := by simp [two_mul]
  have he : (-1 : Polynomial ℝ) ^ (↑i + ↑i : ℕ) = 1 := by
    rw [he1, pow_mul, pow_two]
    simp
  rw [he, one_mul, charmatrix_submatrix_succAbove]

lemma adjugate_charmatrix_symm {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hA : Aᵀ = A) :
    ((charmatrix A).adjugate)ᵀ = (charmatrix A).adjugate := by
  classical
  rw [adjugate_transpose, ← charmatrix_transpose, hA]

lemma map_derivative_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α (Polynomial ℝ)) :
    (A * B).map Polynomial.derivative
      = A.map Polynomial.derivative * B + A * B.map Polynomial.derivative := by
  refine Matrix.ext fun a b => ?_
  simp only [map_apply, mul_apply, Matrix.add_apply]
  rw [Polynomial.derivative_sum, Finset.sum_congr rfl (fun k _ => Polynomial.derivative_mul),
    Finset.sum_add_distrib]

lemma adjugate_charmatrix_identity {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : Aᵀ = A) (i : Fin (n+1)) :
    (∑ k : Fin (n+1), ((charmatrix A).adjugate i k) ^ 2)
      + (charmatrix A).det * (charmatrix (A.submatrix i.succAbove i.succAbove)).det.derivative
    = (charmatrix A).det.derivative * (charmatrix (A.submatrix i.succAbove i.succAbove)).det := by
  classical
  have hCt : ∀ a b : Fin (n+1), (charmatrix A).adjugate b a = (charmatrix A).adjugate a b := by
    intro a b
    have h := congrArg (fun X : Matrix (Fin (n+1)) (Fin (n+1)) (Polynomial ℝ) => X a b)
      (adjugate_charmatrix_symm A hA)
    simpa using h
  have hMd : (charmatrix A).map Polynomial.derivative
      = (1 : Matrix (Fin (n+1)) (Fin (n+1)) (Polynomial ℝ)) := by
    refine Matrix.ext fun a b => ?_
    obtain rfl | hab := eq_or_ne a b
    · rw [map_apply, charmatrix_apply_eq]
      simp
    · rw [map_apply, charmatrix_apply_ne _ _ _ hab]
      simp [hab]
  have h3 : (charmatrix A).map Polynomial.derivative * (charmatrix A).adjugate
      + charmatrix A * (charmatrix A).adjugate.map Polynomial.derivative
      = (charmatrix A).det.derivative • (1 : Matrix (Fin (n+1)) (Fin (n+1)) (Polynomial ℝ)) := by
    rw [← map_derivative_mul, Matrix.mul_adjugate]
    refine Matrix.ext fun a b => ?_
    simp only [map_apply, Pi.smul_apply, Matrix.one_apply]
    by_cases hab : a = b <;> simp [hab]
  have h4 : (charmatrix A).adjugate + charmatrix A * (charmatrix A).adjugate.map Polynomial.derivative
      = (charmatrix A).det.derivative • (1 : Matrix (Fin (n+1)) (Fin (n+1)) (Polynomial ℝ)) := by
    rw [← h3, hMd, one_mul]
  have h5 : (charmatrix A).adjugate * (charmatrix A).adjugate
      + (charmatrix A).det • (charmatrix A).adjugate.map Polynomial.derivative
      = (charmatrix A).det.derivative • (charmatrix A).adjugate := by
    have h := congrArg (fun X : Matrix (Fin (n+1)) (Fin (n+1)) (Polynomial ℝ) =>
      (charmatrix A).adjugate * X) h4
    rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at h
    exact h
  have h6 := congrArg (fun X : Matrix (Fin (n+1)) (Fin (n+1)) (Polynomial ℝ) => X i i) h5
  simp only [Matrix.mul_apply, Matrix.add_apply, Pi.smul_apply, Matrix.one_apply, mul_one] at h6
  have hsum : ∑ k : Fin (n+1), (charmatrix A).adjugate i k * (charmatrix A).adjugate k i
      = ∑ k : Fin (n+1), ((charmatrix A).adjugate i k) ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by rw [hCt k i, pow_two])
  simp only [hsum, Matrix.smul_apply, Matrix.map_apply, adjugate_charmatrix_diag, smul_eq_mul] at h6
  exact h6

end OMA.Aux

open Polynomial Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_421810.main := by
  intro n G i z h1 h2
  classical
  set A := OMA.S_mo_421810.adj G with hAdef
  have hAeq : A = G.adjMatrix ℝ := rfl
  have hAt : Aᵀ = A := by rw [hAeq]; exact SimpleGraph.transpose_adjMatrix G
  by_contra hne
  -- Step 1: z is real
  have hherm : A.IsHermitian := by show Aᴴ = A; exact hAt
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : ℂ) = z := by
    have hv : A.charpoly = ∏ t : Fin (n+1), ((X : Polynomial ℝ) - C (hherm.eigenvalues t)) := by
      simpa using hherm.charpoly_eq
    refine OMA.Aux.exists_real_of_derivative_aeval_eq_zero (hherm.eigenvalues) ?_
    rw [hv] at h1
    exact h1
  -- Step 2: the polynomial identity, evaluated at z
  have hid := OMA.Aux.adjugate_charmatrix_identity (A := A) hAt i
  have h1m : Polynomial.aeval z ((Matrix.charmatrix A).det).derivative = 0 := h1
  have h2m :
      Polynomial.aeval z ((Matrix.charmatrix (A.submatrix i.succAbove i.succAbove)).det).derivative = 0 := h2
  have hz : ∑ k : Fin (n+1), (Polynomial.aeval z ((Matrix.charmatrix A).adjugate i k)) ^ 2 = 0 := by
    have h := congrArg (Polynomial.aeval z) hid
    simp only [map_add, map_sum, map_mul, map_pow] at h
    rw [h1m, h2m] at h
    simpa using h
  -- Step 3: the values are real, so the sum of squares vanishing kills them
  have ht : ∀ k : Fin (n+1), ∃ t : ℝ, Polynomial.aeval z ((Matrix.charmatrix A).adjugate i k) = (t : ℂ) := by
    intro k
    refine ⟨((Matrix.charmatrix A).adjugate i k).eval r, ?_⟩
    rw [← hr, Polynomial.aeval_def]
    exact Polynomial.eval₂_hom (algebraMap ℝ ℂ) r
  choose t ht using ht
  have hz' : ∑ k : Fin (n+1), ((t k : ℝ) : ℂ) ^ 2 = 0 :=
    (Finset.sum_congr rfl (fun k _ => congrArg (fun x : ℂ => x ^ 2) ((ht k).symm))).trans hz
  have h6 : (∑ k : Fin (n+1), (t k : ℝ) ^ 2) = 0 := by
    apply_fun (algebraMap ℝ ℂ) using Complex.ofReal_injective
    simp only [map_sum, map_pow, map_zero]
    exact hz'
  have h7 : ∀ k : Fin (n+1), t k = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => pow_two_nonneg (t k))).mp h6
    intro k
    have h2' := h k (Finset.mem_univ k)
    nlinarith
  have ht0 : ∀ k : Fin (n+1), Polynomial.aeval z ((Matrix.charmatrix A).adjugate i k) = 0 := by
    intro k
    rw [ht k, h7 k]
    simp
  -- Step 4: contradiction
  have h9 : ∑ k : Fin (n+1), ((Matrix.charmatrix A).adjugate i k) * (Matrix.charmatrix A k i)
      = (Matrix.charmatrix A).det := by
    have hc := congrArg (fun X : Matrix (Fin (n+1)) (Fin (n+1)) (Polynomial ℝ) => X i i)
      (Matrix.adjugate_mul (Matrix.charmatrix A))
    have h1 : (Matrix.adjugate (Matrix.charmatrix A) * Matrix.charmatrix A) i i
        = ∑ k : Fin (n+1), (Matrix.charmatrix A).adjugate i k * Matrix.charmatrix A k i := rfl
    have h2 : ((Matrix.charmatrix A).det • (1 : Matrix (Fin (n+1)) (Fin (n+1)) (Polynomial ℝ))) i i
        = (Matrix.charmatrix A).det := by
      simp [Matrix.one_apply, Pi.smul_apply]
    rw [← h1, ← h2]
    exact hc
  have h10 : Polynomial.aeval z (Matrix.charmatrix A).det = 0 := by
    have hc := congrArg (Polynomial.aeval z) h9
    simp only [map_sum, map_mul] at hc
    rw [Finset.sum_congr rfl (fun k _ => by rw [ht0 k, zero_mul])] at hc
    simp only [Finset.sum_const_zero] at hc
    exact hc.symm
  exact hne h10
```
