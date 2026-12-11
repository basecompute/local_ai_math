# 069 · Distance between unitary and anti-unitary matrices

- **Problem id:** `mo-442655` · **Tier:** hard · **Source:** MathOverflow — https://mathoverflow.net/questions/442655
- **lefttosolve.com:** https://lefttosolve.com/p/mo-442655 (open at launch; first solved there 2026-11-28; reference proof 148 lines)
- **Exactly what the model saw:** [`problems/hard/069-mo-442655/`](../../../problems/hard/069-mo-442655/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

This question is related to the previous post, "A question about unitary and anti-unitary matrices". Following the suggestion of LSpice, I am posting it as a separate question, as it might be of independent interest.

Let $\mathcal{U}(n)$ and $\tilde{\mathcal{U}}(n)$ denote the subspaces of $\mathbf{C}^{n\times n}$ formed by the unitary and the anti-unitary matrices, respectively.

The question is: how separated are $\mathcal{U}(n)$
and $\tilde{\mathcal{U}}(n)$, when seen as subspaces of $O(2n)$?

More precisely, what is the value of

$$d({\mathcal U}(n),\tilde{\mathcal U}(n))=\inf{\lVert U-\tilde{U}\rVert},$$

where the infimum is taken over $U\in \mathcal{U}(n)$ and $\tilde U\in \tilde{\mathcal{U}}(n)$, denoting by $\lVert U\rVert$ the operator norm of $U$ for the euclidean norm in $\mathbf R^{2n}$?

It is shown below that $d({\mathcal U}(n),\tilde{\mathcal U}(n))\ge \sqrt{2}$. It would be interesting to know if an exact determination is known or can be obtained, and how it depends on $n$.

## Lean target

`OMA.S_mo_442655.main` in `OMAStatements.S_mo_442655`:

```lean
theorem main : ∀ n : ℕ, 0 < n →
    IsLeast (radii n) (if Even n then Real.sqrt 2 else 2)
```

## Outcome

**Solved** on attempt 1 of 3 (355,701 output tokens, proof).

Totals over all attempts: 1 attempt(s), 452,255 output tokens, 49,751,766 total tokens, plus 1 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| – | infra_error | 96,554 | 125,872 | 2,151,451 | 35 | 34 | 0 |
| 1 | solved | 355,701 | 543,302 | 47,600,315 | 187 | 187 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_442655
open BigOperators Matrix Finset ComplexConjugate
namespace OMA.Aux
noncomputable section
open OMA S_mo_442655
variable {n : ℕ}

theorem euclid_sqrt (x : Fin n → ℂ) : euclid x = Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
  unfold euclid; rw [EuclideanSpace.norm_eq]

theorem euclid_sq (x : Fin n → ℂ) : euclid x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  unfold euclid; rw [EuclideanSpace.norm_sq_eq]

theorem euclid_nonneg (x : Fin n → ℂ) : 0 ≤ euclid x := norm_nonneg _

theorem euclid_pos {x : Fin n → ℂ} (hx : ∃ i, x i ≠ 0) : 0 < euclid x := by
  obtain ⟨i, hi⟩ := hx
  rw [euclid_sqrt, Real.sqrt_pos]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  positivity

theorem euclid_star (x : Fin n → ℂ) : euclid (star x) = euclid x := by
  rw [euclid_sqrt, euclid_sqrt, Finset.sum_congr rfl (fun i _ => ?_)]
  simp

theorem euclid_I_smul (x : Fin n → ℂ) : euclid (Complex.I • x) = euclid x := by
  rw [euclid_sqrt, euclid_sqrt, Finset.sum_congr rfl (fun i _ => ?_)]
  rw [Pi.smul_apply, norm_smul, Complex.norm_I, one_mul]

theorem euclid_neg (x : Fin n → ℂ) : euclid (-x) = euclid x := by
  rw [euclid_sqrt, euclid_sqrt, Finset.sum_congr rfl (fun i _ => ?_)]
  simp [norm_neg]

theorem norm_sq_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  have h : (‖z‖ ^ 2 : ℝ) = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [h, Complex.mul_re]
  simp

theorem real_inner_eq (z w : ℂ) : inner ℝ z w = (z * star w).re := by
  rw [show inner ℝ z w = (star z * w).re from by simp; ring]
  simp [mul_comm]

theorem norm_sub_sq_conj (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
  rw [norm_sub_sq_real, real_inner_eq]
  ring

theorem norm_add_sq_conj (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * star w).re := by
  rw [norm_add_sq_real, real_inner_eq]
  ring

theorem euclid_parallelogram (x y : Fin n → ℂ) :
    euclid (x + y) ^ 2 + euclid (x - y) ^ 2 = 2 * (euclid x ^ 2 + euclid y ^ 2) := by
  have h : ∀ i : Fin n, ‖(x + y) i‖ ^ 2 + ‖(x - y) i‖ ^ 2 = 2 * (‖x i‖ ^ 2 + ‖y i‖ ^ 2) := by
    intro i
    show ‖x i + y i‖ ^ 2 + ‖x i - y i‖ ^ 2 = 2 * (‖x i‖ ^ 2 + ‖y i‖ ^ 2)
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [euclid_sq, euclid_sq, euclid_sq, euclid_sq]
  rw [show (∑ i, ‖(x + y) i‖ ^ 2) + ∑ i, ‖(x - y) i‖ ^ 2 =
      ∑ i, (‖(x + y) i‖ ^ 2 + ‖(x - y) i‖ ^ 2) from (Finset.sum_add_distrib).symm]
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.mul_sum, Finset.sum_add_distrib,
    ← euclid_sq, ← euclid_sq]

theorem euclid_sub_sq (a b : Fin n → ℂ) :
    euclid (a - b) ^ 2 = euclid a ^ 2 + euclid b ^ 2 - 2 * (a ⬝ᵥ star b).re := by
  have h : ∀ i : Fin n, ‖(a - b) i‖ ^ 2 =
      ‖a i‖ ^ 2 + ‖b i‖ ^ 2 - 2 * (a i * star (b i)).re := by
    intro i; show ‖a i - b i‖ ^ 2 = _; exact norm_sub_sq_conj _ _
  rw [euclid_sq, euclid_sq, euclid_sq]
  conv_lhs => rw [Finset.sum_congr rfl (fun i _ => h i)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    ← euclid_sq, ← euclid_sq]
  rfl

theorem euclid_add_sq (a b : Fin n → ℂ) :
    euclid (a + b) ^ 2 = euclid a ^ 2 + euclid b ^ 2 + 2 * (a ⬝ᵥ star b).re := by
  have h : ∀ i : Fin n, ‖(a + b) i‖ ^ 2 =
      ‖a i‖ ^ 2 + ‖b i‖ ^ 2 + 2 * (a i * star (b i)).re := by
    intro i; show ‖a i + b i‖ ^ 2 = _; exact norm_add_sq_conj _ _
  rw [euclid_sq, euclid_sq, euclid_sq]
  conv_lhs => rw [Finset.sum_congr rfl (fun i _ => h i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    ← euclid_sq, ← euclid_sq]
  rfl

theorem dotProduct_mulVec_left (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A.transpose *ᵥ y) := by
  simp only [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]

theorem sum_mulVec_mul (A B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    ∑ i, (A *ᵥ x) i * (B *ᵥ y) i = ∑ i, x i * ((A.transpose * B) *ᵥ y) i := by
  show (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((A.transpose * B) *ᵥ y)
  rw [dotProduct_mulVec_left, ← Matrix.mulVec_mulVec]

theorem star_mulVec (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star (A *ᵥ x) = (A.map star) *ᵥ star x := by
  rw [Matrix.star_mulVec, ← Matrix.mulVec_transpose]
  congr 1

theorem euclid_mulVec_of_star_mul (A : Matrix (Fin n) (Fin n) ℂ) (hA : star A * A = 1)
    (x : Fin n → ℂ) : euclid (A *ᵥ x) = euclid x := by
  have key : euclid (A *ᵥ x) ^ 2 = euclid x ^ 2 := by
    rw [euclid_sq, euclid_sq]
    have h1 : (∑ i, ‖(A *ᵥ x) i‖ ^ 2) = ((A *ᵥ x) ⬝ᵥ star (A *ᵥ x)).re := by
      rw [dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => norm_sq_re _
    have h2 : (∑ i, ‖x i‖ ^ 2) = (x ⬝ᵥ star x).re := by
      rw [dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => norm_sq_re _
    rw [h1, h2]
    congr 1
    rw [star_mulVec, dotProduct_mulVec_left, Matrix.mulVec_mulVec]
    have h3 : A.transpose * A.map star = (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have h5 : A.map star = (star A).transpose := rfl
      rw [h5, ← Matrix.transpose_mul, hA, Matrix.transpose_one]
    rw [h3, one_mulVec]
  have h1 : euclid (A *ᵥ x) = Real.sqrt (euclid (A *ᵥ x) ^ 2) :=
    (Real.sqrt_sq (euclid_nonneg _)).symm
  have h2 : euclid x = Real.sqrt (euclid x ^ 2) := (Real.sqrt_sq (euclid_nonneg _)).symm
  rw [h1, h2, key]

theorem euclid_mulVec_unitary (U : Matrix.unitaryGroup (Fin n) ℂ) (x : Fin n → ℂ) :
    euclid ((↑U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = euclid x :=
  euclid_mulVec_of_star_mul _ (Matrix.mem_unitaryGroup_iff'.mp U.property) x

theorem euclid_mulVec_star_unitary (U : Matrix.unitaryGroup (Fin n) ℂ) (x : Fin n → ℂ) :
    euclid (star (↑U : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = euclid x :=
  euclid_mulVec_of_star_mul (star (↑U : Matrix (Fin n) (Fin n) ℂ))
    (show star (star (↑U : Matrix (Fin n) (Fin n) ℂ)) * star ↑U = 1 from
      by rw [star_star]; exact Matrix.mem_unitaryGroup_iff.mp U.property) x

theorem sq_le_sq_of_le
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := le_trans ha hab
  calc a ^ 2 = a * a := by ring
    _ ≤ b * b := mul_le_mul hab hab ha hb
    _ = b ^ 2 := by ring

theorem sq_le_sq_le {x y : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : euclid y ^ 2 ≤ r ^ 2 * euclid x ^ 2) : euclid y ≤ r * euclid x := by
  calc euclid y = Real.sqrt (euclid y ^ 2) := (Real.sqrt_sq (euclid_nonneg _)).symm
    _ ≤ Real.sqrt (r ^ 2 * euclid x ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (r ^ 2) * Real.sqrt (euclid x ^ 2) :=
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ r ^ 2) (euclid x ^ 2)
    _ = r * euclid x := by rw [Real.sqrt_sq hr, Real.sqrt_sq (euclid_nonneg _)]

theorem mem_radii_iff {n : ℕ} {r : ℝ} :
    r ∈ radii n ↔
      (0 ≤ r ∧ ∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
        ∀ x : Fin n → ℂ, euclid ((U : Mat n) *ᵥ x - (V : Mat n) *ᵥ star x) ≤ r * euclid x) :=
  Iff.rfl

theorem star_I_smul {x : Fin n → ℂ} : star (Complex.I • x) = (-Complex.I) • star x := by
  ext i
  show star (Complex.I * x i) = -Complex.I * star (x i)
  rw [star_mul, mul_comm (star (x i)) (star Complex.I)]
  congr 1
  apply Complex.ext <;> simp [Complex.I_re, Complex.I_im]

theorem euclid_parallelogram' (x y : Fin n → ℂ) :
    euclid (x - y) ^ 2 + euclid (x + y) ^ 2 = 2 * (euclid x ^ 2 + euclid y ^ 2) := by
  have h1 : x - y = -(y - x) := by simp [neg_sub]
  have h2 : euclid (x - y) ^ 2 = euclid (y - x) ^ 2 := by rw [h1, euclid_neg]
  have h3 := euclid_parallelogram y x
  rw [add_comm (y : Fin n → ℂ) x] at h3
  linarith

/-- The universal lower bound `sqrt 2` for every radius. -/
theorem le_sqrt_two {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ∈ radii n) : Real.sqrt 2 ≤ r := by
  obtain ⟨hr0, U, V, h⟩ := mem_radii_iff.mp hr
  have hx : 0 < euclid (1 : Fin n → ℂ) := by
    refine euclid_pos ⟨⟨0, hn⟩, ?_⟩
    simp
  have h1 : euclid ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ) - (↑V : Mat n) *ᵥ star (1 : Fin n → ℂ))
      ≤ r * euclid (1 : Fin n → ℂ) := h 1
  have h2 : euclid ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ) + (↑V : Mat n) *ᵥ star (1 : Fin n → ℂ))
      ≤ r * euclid (1 : Fin n → ℂ) := by
    have h3 := h (Complex.I • (1 : Fin n → ℂ))
    have h4 : (↑U : Mat n) *ᵥ (Complex.I • (1 : Fin n → ℂ))
        - (↑V : Mat n) *ᵥ star (Complex.I • (1 : Fin n → ℂ))
        = Complex.I • ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ)
          + (↑V : Mat n) *ᵥ star (1 : Fin n → ℂ)) := by
      have h5 : (↑V : Mat n) *ᵥ star (Complex.I • (1 : Fin n → ℂ))
          = -(Complex.I • ((↑V : Mat n) *ᵥ star (1 : Fin n → ℂ))) := by
        rw [star_I_smul, Matrix.mulVec_smul, neg_smul]
      rw [Matrix.mulVec_smul, h5, sub_eq_add_neg, neg_neg, ← smul_add]
    rw [h4, euclid_I_smul, euclid_I_smul] at h3
    exact h3
  have e1 : euclid ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ)) = euclid (1 : Fin n → ℂ) :=
    euclid_mulVec_unitary U 1
  have e2 : euclid ((↑V : Mat n) *ᵥ star (1 : Fin n → ℂ)) = euclid (1 : Fin n → ℂ) :=
    (euclid_mulVec_unitary V (star 1)).trans (euclid_star 1)
  have hpar : euclid ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ) - (↑V : Mat n) *ᵥ star (1 : Fin n → ℂ)) ^ 2
      + euclid ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ) + (↑V : Mat n) *ᵥ star (1 : Fin n → ℂ)) ^ 2
      = 2 * (euclid ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ)) ^ 2
        + euclid ((↑V : Mat n) *ᵥ star (1 : Fin n → ℂ)) ^ 2) :=
    euclid_parallelogram' ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ))
      ((↑V : Mat n) *ᵥ star (1 : Fin n → ℂ))
  have h4 : (4 : ℝ) * euclid (1 : Fin n → ℂ) ^ 2 ≤ 2 * r ^ 2 * euclid (1 : Fin n → ℂ) ^ 2 := by
    calc (4 : ℝ) * euclid (1 : Fin n → ℂ) ^ 2
        = 2 * (euclid (1 : Fin n → ℂ) ^ 2 + euclid (1 : Fin n → ℂ) ^ 2) := by ring
      _ = 2 * (euclid ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ)) ^ 2
          + euclid ((↑V : Mat n) *ᵥ star (1 : Fin n → ℂ)) ^ 2) := by rw [e1, e2]
      _ = euclid ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ) - (↑V : Mat n) *ᵥ star (1 : Fin n → ℂ)) ^ 2
          + euclid ((↑U : Mat n) *ᵥ (1 : Fin n → ℂ) + (↑V : Mat n) *ᵥ star (1 : Fin n → ℂ)) ^ 2 :=
        hpar.symm
      _ ≤ (r * euclid (1 : Fin n → ℂ)) ^ 2 + (r * euclid (1 : Fin n → ℂ)) ^ 2 :=
        add_le_add (sq_le_sq_of_le _ _ (euclid_nonneg _) h1)
          (sq_le_sq_of_le _ _ (euclid_nonneg _) h2)
      _ = 2 * r ^ 2 * euclid (1 : Fin n → ℂ) ^ 2 := by ring
  have hs : (0 : ℝ) < euclid (1 : Fin n → ℂ) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hx)
  have h5 : (2 : ℝ) ≤ r ^ 2 := by
    have h6 : (2 : ℝ) * euclid (1 : Fin n → ℂ) ^ 2 ≤ r ^ 2 * euclid (1 : Fin n → ℂ) ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right h6 hs
  exact (Real.sqrt_le_left hr0).mpr h5

/-- In odd dimensions every radius is at least `2`. -/
theorem le_two {n : ℕ} (ho : Odd n) {r : ℝ} (hr : r ∈ radii n) : (2 : ℝ) ≤ r := by
  obtain ⟨k, rfl⟩ := ho
  obtain ⟨hr0, U, V, h⟩ := mem_radii_iff.mp hr
  set W : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ :=
    star (↑V : Mat (2 * k + 1)) * (↑U : Mat (2 * k + 1)) with hWdef
  have hV1 : (↑V : Mat (2 * k + 1)) * star (↑V : Mat (2 * k + 1)) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp V.property
  have hU1 : star (↑U : Mat (2 * k + 1)) * (↑U : Mat (2 * k + 1)) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  have hV2 : star (↑V : Mat (2 * k + 1)) * (↑V : Mat (2 * k + 1)) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.property
  have euclidW : ∀ x : Fin (2 * k + 1) → ℂ, euclid (W *ᵥ x) = euclid x := by
    intro x
    rw [hWdef, ← Matrix.mulVec_mulVec]
    exact (euclid_mulVec_star_unitary V ((↑U : Mat (2 * k + 1)) *ᵥ x)).trans
      (euclid_mulVec_unitary U x)
  have hWb : ∀ x : Fin (2 * k + 1) → ℂ, euclid (W *ᵥ x - star x) ≤ r * euclid x := by
    intro x
    have h1 : W *ᵥ x = star (↑V : Mat (2 * k + 1)) *ᵥ ((↑U : Mat (2 * k + 1)) *ᵥ x) := by
      rw [hWdef, Matrix.mulVec_mulVec]
    have h2 : star (↑V : Mat (2 * k + 1)) *ᵥ ((↑V : Mat (2 * k + 1)) *ᵥ star x) = star x := by
      rw [Matrix.mulVec_mulVec, hV2, one_mulVec]
    have key : W *ᵥ x - star x
        = star (↑V : Mat (2 * k + 1)) *ᵥ
          ((↑U : Mat (2 * k + 1)) *ᵥ x - (↑V : Mat (2 * k + 1)) *ᵥ star x) := by
      rw [h1, Matrix.mulVec_sub, h2]
    calc euclid (W *ᵥ x - star x)
        = euclid (star (↑V : Mat (2 * k + 1)) *ᵥ
            ((↑U : Mat (2 * k + 1)) *ᵥ x - (↑V : Mat (2 * k + 1)) *ᵥ star x)) :=
        congrArg euclid key
      _ = euclid ((↑U : Mat (2 * k + 1)) *ᵥ x - (↑V : Mat (2 * k + 1)) *ᵥ star x) :=
        euclid_mulVec_star_unitary V ((↑U : Mat (2 * k + 1)) *ᵥ x
          - (↑V : Mat (2 * k + 1)) *ᵥ star x)
      _ ≤ r * euclid x := h x
  have hsq : (2 : ℝ) ≤ r ^ 2 := by
    have t := le_sqrt_two (by omega : (0 : ℕ) < 2 * k + 1) hr
    rwa [Real.sqrt_le_left hr0] at t
  set c : ℝ := (r ^ 2 - 2) / 2 with hcdef
  have hc : (0 : ℝ) ≤ c := by
    rw [hcdef]
    positivity
  have hb : ∀ x : Fin (2 * k + 1) → ℂ,
      |(∑ i, (W *ᵥ x) i * x i).re| ≤ c * euclid x ^ 2 := by
    intro x
    have e1 : euclid (W *ᵥ x) = euclid x := euclidW x
    have t1 : 2 * euclid x ^ 2 - 2 * (∑ i, (W *ᵥ x) i * x i).re ≤ r ^ 2 * euclid x ^ 2 := by
      have t := sq_le_sq_of_le _ _ (euclid_nonneg _) (hWb x)
      rw [euclid_sub_sq, e1, euclid_star, mul_pow,
        show (W *ᵥ x) ⬝ᵥ star (star x) = ∑ i, (W *ᵥ x) i * x i from
          by rw [show star (star x) = x by simp]; rfl] at t
      linarith
    have t2 : 2 * euclid x ^ 2 + 2 * (∑ i, (W *ᵥ x) i * x i).re ≤ r ^ 2 * euclid x ^ 2 := by
      have hz := hWb (Complex.I • x)
      have h4 : W *ᵥ (Complex.I • x) - star (Complex.I • x)
          = Complex.I • (W *ᵥ x + star x) := by
        rw [Matrix.mulVec_smul, star_I_smul, neg_smul, sub_eq_add_neg, neg_neg, ← smul_add]
      rw [h4, euclid_I_smul, euclid_I_smul] at hz
      have t := sq_le_sq_of_le _ _ (euclid_nonneg _) hz
      rw [euclid_add_sq, e1, euclid_star, mul_pow,
        show (W *ᵥ x) ⬝ᵥ star (star x) = ∑ i, (W *ᵥ x) i * x i from
          by rw [show star (star x) = x by simp]; rfl] at t
      linarith
    have hce : c * euclid x ^ 2 = (r ^ 2 * euclid x ^ 2 - 2 * euclid x ^ 2) / 2 := by
      rw [hcdef]
      ring
    refine abs_le.mpr ⟨by rw [hce]; linarith, by rw [hce]; linarith⟩
  have hpol : ∀ p q : Fin (2 * k + 1) → ℂ,
      (∑ i, (W *ᵥ p) i * q i).re + (∑ i, (W *ᵥ q) i * p i).re
        ≤ c * (euclid p ^ 2 + euclid q ^ 2) := by
    intro p q
    have k1 : ∑ i, (W *ᵥ (p + q)) i * (p + q) i
        = ∑ i, (W *ᵥ p) i * p i + ((∑ i, (W *ᵥ p) i * q i) + ∑ i, (W *ᵥ q) i * p i)
          + ∑ i, (W *ᵥ q) i * q i := by
      show (W *ᵥ (p + q)) ⬝ᵥ (p + q) = _
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      abel
    have k2 : ∑ i, (W *ᵥ (p - q)) i * (p - q) i
        = ∑ i, (W *ᵥ p) i * p i - ((∑ i, (W *ᵥ p) i * q i) + ∑ i, (W *ᵥ q) i * p i)
          + ∑ i, (W *ᵥ q) i * q i := by
      show (W *ᵥ (p - q)) ⬝ᵥ (p - q) = _
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      abel
    have g1 : (∑ i, (W *ᵥ (p + q)) i * (p + q) i).re
        = (∑ i, (W *ᵥ p) i * p i).re
          + ((∑ i, (W *ᵥ p) i * q i).re + (∑ i, (W *ᵥ q) i * p i).re)
          + (∑ i, (W *ᵥ q) i * q i).re := by
      rw [k1]
      simp only [Complex.add_re]
    have g2 : (∑ i, (W *ᵥ (p - q)) i * (p - q) i).re
        = (∑ i, (W *ᵥ p) i * p i).re
          - ((∑ i, (W *ᵥ p) i * q i).re + (∑ i, (W *ᵥ q) i * p i).re)
          + (∑ i, (W *ᵥ q) i * q i).re := by
      rw [k2]
      simp only [Complex.add_re, Complex.sub_re]
    have h1 : 2 * ((∑ i, (W *ᵥ p) i * q i).re + (∑ i, (W *ᵥ q) i * p i).re)
        = (∑ i, (W *ᵥ (p + q)) i * (p + q) i).re - (∑ i, (W *ᵥ (p - q)) i * (p - q) i).re := by
      rw [g1, g2]
      ring
    have u1 : (∑ i, (W *ᵥ (p + q)) i * (p + q) i).re ≤ c * euclid (p + q) ^ 2 :=
      (abs_le.mp (hb (p + q))).2
    have u2 : -(∑ i, (W *ᵥ (p - q)) i * (p - q) i).re ≤ c * euclid (p - q) ^ 2 := by
      have := (abs_le.mp (hb (p - q))).1
      linarith
    have h2 : c * euclid (p + q) ^ 2 + c * euclid (p - q) ^ 2
        = c * (2 * (euclid p ^ 2 + euclid q ^ 2)) := by
      rw [← mul_add, euclid_parallelogram p q]
    have h3 : (∑ i, (W *ᵥ p) i * q i).re + (∑ i, (W *ᵥ q) i * p i).re
        ≤ (c * euclid (p + q) ^ 2 + c * euclid (p - q) ^ 2) / 2 := by
      linarith
    linarith
  have hskew : (W - W.transpose).transpose = -(W - W.transpose) := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  have hdet : (W - W.transpose).det = 0 := by
    have h1 : ((W - W.transpose).transpose).det = (W - W.transpose).det := Matrix.det_transpose _
    rw [hskew, Matrix.det_neg] at h1
    have h2 : ((-1 : ℂ) ^ Fintype.card (Fin (2 * k + 1)) : ℂ) = -1 := by
      rw [Fintype.card_fin, pow_add, pow_mul, pow_two, pow_one, neg_mul_neg, mul_one,
          one_pow, one_mul]
    rw [h2, neg_one_mul] at h1
    have h4 : (2 : ℂ) * (W - W.transpose).det = 0 := by
      linear_combination -h1
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have hnb : ¬Function.Injective (fun x : Fin (2 * k + 1) → ℂ => (W - W.transpose) *ᵥ x) := by
    intro hinj
    have hunit : IsUnit (W - W.transpose) := Matrix.mulVec_injective_iff_isUnit.mp hinj
    have h6 : IsUnit (0 : ℂ) := by
      rw [← hdet]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
    exact not_isUnit_zero h6
  obtain ⟨u, hu, hu0⟩ : ∃ u : Fin (2 * k + 1) → ℂ, u ≠ 0 ∧ (W - W.transpose) *ᵥ u = 0 := by
    classical
    by_contra! hcon
    have hinj : Function.Injective (fun t : Fin (2 * k + 1) → ℂ => (W - W.transpose) *ᵥ t) := by
      intro x y hxy
      by_cases h5 : x = y
      · exact h5
      · have h7 : (W - W.transpose) *ᵥ (x - y) ≠ 0 :=
          hcon (x - y) (sub_ne_zero.mpr h5)
        have hxy' : (W - W.transpose) *ᵥ x = (W - W.transpose) *ᵥ y := hxy
        have h8 : (W - W.transpose) *ᵥ (x - y) = 0 := by
          rw [Matrix.mulVec_sub, hxy', sub_self]
        exact absurd h8 h7
    exact hnb hinj
  have hup : 0 < euclid u := by
    have h1 : ∃ i : Fin (2 * k + 1), u i ≠ 0 := by
      by_contra! hcon
      exact hu (by ext i; exact hcon i)
    obtain ⟨i, hi⟩ := h1
    exact euclid_pos ⟨i, hi⟩
  have hwu : W.transpose *ᵥ u = W *ᵥ u := by
    rw [eq_comm, ← sub_eq_zero, ← Matrix.sub_mulVec, hu0]
  have h1 : (∑ i, (W *ᵥ u) i * star (W *ᵥ u) i).re = euclid (W *ᵥ u) ^ 2 := by
    rw [euclid_sq, Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => (norm_sq_re _).symm)
  have h2 : (∑ i, (W *ᵥ star (W *ᵥ u)) i * u i).re = euclid (W *ᵥ u) ^ 2 := by
    have h3 : ∑ i, (W *ᵥ star (W *ᵥ u)) i * u i = ∑ i, star (W *ᵥ u) i * (W *ᵥ u) i := by
      show (W *ᵥ star (W *ᵥ u)) ⬝ᵥ u = ∑ i, star (W *ᵥ u) i * (W *ᵥ u) i
      rw [dotProduct_mulVec_left, hwu, dotProduct]
    rw [h3, Finset.sum_congr rfl (fun i _ => mul_comm _ _), euclid_sq, Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => (norm_sq_re _).symm)
  have hwu2 : euclid (W *ᵥ u) = euclid u := euclidW u
  have h10 : (∑ i, (W *ᵥ u) i * star (W *ᵥ u) i).re
      + (∑ i, (W *ᵥ star (W *ᵥ u)) i * u i).re
      ≤ c * (euclid u ^ 2 + euclid (star (W *ᵥ u)) ^ 2) := hpol u (star (W *ᵥ u))
  have h11 : euclid (star (W *ᵥ u)) = euclid u := (euclid_star (W *ᵥ u)).trans hwu2
  have h12 : (∑ i, (W *ᵥ u) i * star (W *ᵥ u) i).re = euclid u ^ 2 := (h1).trans (congrArg (· ^ 2) hwu2)
  have h13 : (∑ i, (W *ᵥ star (W *ᵥ u)) i * u i).re = euclid u ^ 2 := (h2).trans (congrArg (· ^ 2) hwu2)
  rw [h12, h13, h11] at h10
  have h9 : (2 : ℝ) * euclid u ^ 2 ≤ c * (2 * euclid u ^ 2) := by
    rw [show (2 : ℝ) * euclid u ^ 2 = euclid u ^ 2 + euclid u ^ 2 from by ring]
    exact h10
  have hs2 : (0 : ℝ) < euclid u ^ 2 := sq_pos_of_ne_zero (ne_of_gt hup)
  have h9' : (2 : ℝ) * euclid u ^ 2 ≤ (2 * c) * euclid u ^ 2 := by
    calc (2 : ℝ) * euclid u ^ 2 ≤ c * (2 * euclid u ^ 2) := h9
      _ = (2 * c) * euclid u ^ 2 := by ring
  have h2c : (2 : ℝ) ≤ 2 * c := le_of_mul_le_mul_right h9' hs2
  have hc2 : (1 : ℝ) ≤ c := by linarith
  have hr4 : (4 : ℝ) ≤ r ^ 2 := by
    rw [hcdef] at hc2
    linarith
  nlinarith [sq_nonneg (r - 2), sq_nonneg (r + 2)]

/-- Swaps the two halves of `Fin (2 * k)`. -/
def shiftHalf (k : ℕ) (i : Fin (2 * k)) : Fin (2 * k) :=
  if h : i.val < k then ⟨i.val + k, by omega⟩ else ⟨i.val - k, by omega⟩

theorem shiftHalf_val_lt (k : ℕ) (i : Fin (2 * k)) (h : i.val < k) :
    (shiftHalf k i).val = i.val + k := by
  unfold shiftHalf
  rw [dif_pos h]

theorem shiftHalf_val_ge (k : ℕ) (i : Fin (2 * k)) (h : ¬ i.val < k) :
    (shiftHalf k i).val = i.val - k := by
  unfold shiftHalf
  rw [dif_neg h]

theorem shiftHalf_shift (k : ℕ) (i : Fin (2 * k)) : shiftHalf k (shiftHalf k i) = i := by
  by_cases h : i.val < k
  · have h1 : (shiftHalf k i).val = i.val + k := shiftHalf_val_lt k i h
    have h3 : (shiftHalf k (shiftHalf k i)).val = (shiftHalf k i).val - k :=
      shiftHalf_val_ge k (shiftHalf k i) (by omega)
    apply Fin.ext
    rw [h3, h1]
    omega
  · have h1 : (shiftHalf k i).val = i.val - k := shiftHalf_val_ge k i h
    have h3 : (shiftHalf k (shiftHalf k i)).val = (shiftHalf k i).val + k :=
      shiftHalf_val_lt k (shiftHalf k i) (by omega)
    apply Fin.ext
    rw [h3, h1]
    omega

theorem not_shiftHalf_lt (k : ℕ) (i : Fin (2 * k)) :
    ((shiftHalf k i).val < k) ↔ ¬ (i.val < k) := by
  by_cases h : i.val < k
  · rw [shiftHalf_val_lt k i h]
    omega
  · rw [shiftHalf_val_ge k i h]
    omega

/-- `1` on the first half of `Fin (2 * k)`, `-1` on the second half. -/
def halfSign (k : ℕ) (i : Fin (2 * k)) : ℂ := if i.val < k then 1 else -1

theorem halfSign_shift (k : ℕ) (i : Fin (2 * k)) : halfSign k (shiftHalf k i) = -halfSign k i := by
  by_cases h : i.val < k
  · rw [halfSign, halfSign, if_neg (by
      have h1 : (shiftHalf k i).val = i.val + k := shiftHalf_val_lt k i h
      omega), if_pos h]
  · rw [halfSign, halfSign, if_pos (by
      have h1 : (shiftHalf k i).val = i.val - k := shiftHalf_val_ge k i h
      omega), if_neg h]
    ring

/-- The standard skew-symmetric unitary matrix of size `2 * k`. -/
def skewU (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ :=
  fun i j => if j = shiftHalf k i then halfSign k i else 0

theorem skewU_apply (k : ℕ) (i j : Fin (2 * k)) :
    skewU k i j = if j = shiftHalf k i then halfSign k i else 0 := rfl

theorem skewU_mulVec (k : ℕ) (x : Fin (2 * k) → ℂ) (i : Fin (2 * k)) :
    (skewU k *ᵥ x) i = halfSign k i * x (shiftHalf k i) := by
  classical
  show (∑ j, skewU k i j * x j) = _
  rw [Finset.sum_congr rfl (fun j _ => by rw [skewU_apply, ite_mul, zero_mul])]
  rw [Finset.sum_ite_eq' Finset.univ (shiftHalf k i) (fun j => halfSign k i * x j)]
  simp

theorem star_halfSign (k : ℕ) (i : Fin (2 * k)) : star (halfSign k i) = halfSign k i := by
  unfold halfSign
  by_cases h : i.val < k <;> simp [h]

theorem shiftHalf_inj (k : ℕ) {a b : Fin (2 * k)} (h : shiftHalf k a = shiftHalf k b) : a = b := by
  have h1 := congrArg (shiftHalf k) h
  rwa [shiftHalf_shift k a, shiftHalf_shift k b] at h1

theorem skewU_star (k : ℕ) : skewU k * star (skewU k) = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  show ∑ m, skewU k i m * star (skewU k j m) = (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) i j
  have hsum : ∑ m, skewU k i m * star (skewU k j m)
      = skewU k i (shiftHalf k i) * star (skewU k j (shiftHalf k i)) := by
    refine Finset.sum_eq_single (shiftHalf k i) ?_ ?_
    · intro m hm hne
      rw [skewU_apply, if_neg hne, zero_mul]
    · intro hh
      exact absurd (Finset.mem_univ (shiftHalf k i)) hh
  have e1 : skewU k i (shiftHalf k i) = halfSign k i := by
    rw [skewU_apply]
    simp
  have e2 : star (skewU k j (shiftHalf k i))
      = star (if shiftHalf k i = shiftHalf k j then halfSign k j else 0) := by
    rw [skewU_apply]
  rw [hsum, e1, e2]
  by_cases h : shiftHalf k i = shiftHalf k j
  · rw [if_pos h, show star (halfSign k j) = halfSign k j from star_halfSign k j]
    have hi : i = j := shiftHalf_inj k h
    subst hi
    have h2 : halfSign k i * halfSign k i = 1 := by
      by_cases h3 : i.val < k
      · rw [halfSign, if_pos h3]
        norm_num
      · rw [halfSign, if_neg h3]
        ring
    simpa using h2
  · rw [if_neg h, star_zero, mul_zero]
    have hi : i ≠ j := fun hh => h (hh ▸ rfl)
    show (0 : ℂ) = (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) i j
    simp [hi]

theorem sum_halfSign_zero (k : ℕ) (x : Fin (2 * k) → ℂ) :
    ∑ i, halfSign k i * x (shiftHalf k i) * x i = 0 := by
  classical
  set f : Fin (2 * k) → ℂ := fun i => halfSign k i * x (shiftHalf k i) * x i with hfdef
  have inj : Function.Injective (shiftHalf k) := fun a b h => shiftHalf_inj k h
  have h2 : Finset.map ⟨shiftHalf k, inj⟩ Finset.univ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    refine Finset.mem_map.mpr ⟨shiftHalf k y, Finset.mem_univ _, shiftHalf_shift k y⟩
  have h4 : ∑ i : Fin (2 * k), f i = ∑ i : Fin (2 * k), f (shiftHalf k i) := by
    have h5 : Finset.sum (Finset.map ⟨shiftHalf k, inj⟩ Finset.univ) f
        = ∑ i : Fin (2 * k), f (shiftHalf k i) :=
      (Finset.sum_map Finset.univ ⟨shiftHalf k, inj⟩ f)
    rw [h2] at h5
    exact h5
  have h6 : ∑ i : Fin (2 * k), f (shiftHalf k i) = ∑ i : Fin (2 * k), -f i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    show halfSign k (shiftHalf k i) * x (shiftHalf k (shiftHalf k i)) * x (shiftHalf k i) = _
    rw [halfSign_shift k i, shiftHalf_shift k i]
    ring
  have h8 : ∑ i : Fin (2 * k), f i = -∑ i : Fin (2 * k), f i :=
    (h4.trans h6).trans (Finset.sum_neg_distrib f)
  have h9 : (2 : ℂ) * ∑ i : Fin (2 * k), f i = 0 := by
    linear_combination h8
  exact (mul_eq_zero.mp h9).resolve_left (by norm_num)

/-- `sqrt 2` is a radius as soon as the dimension is even and positive. -/
theorem mem_even {k : ℕ} (hk : 0 < k) : Real.sqrt 2 ∈ radii (2 * k) := by
  have hU : skewU k ∈ Matrix.unitaryGroup (Fin (2 * k)) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (skewU_star k)
  refine ⟨Real.sqrt_nonneg _, ⟨skewU k, hU⟩, 1, fun x =>
    sq_le_sq_le (Real.sqrt_nonneg _) ?_⟩
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc : (↑(⟨skewU k, hU⟩ : Matrix.unitaryGroup (Fin (2 * k)) ℂ) :
      Mat (2 * k)) = skewU k := rfl
  have hd : ((1 : Matrix.unitaryGroup (Fin (2 * k)) ℂ) : Mat (2 * k)) = 1 := rfl
  rw [hc, hd, Matrix.one_mulVec, euclid_sub_sq]
  have h2 : ((skewU k *ᵥ x) ⬝ᵥ star (star x)).re = 0 := by
    have h3 : (skewU k *ᵥ x) ⬝ᵥ star (star x) =
        ∑ i, halfSign k i * x (shiftHalf k i) * x i := by
      rw [show skewU k *ᵥ x = fun i => halfSign k i * x (shiftHalf k i) from
        funext (skewU_mulVec k x), dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [h3, sum_halfSign_zero k x]
    simp
  have h3 : euclid (skewU k *ᵥ x) = euclid x := euclid_mulVec_unitary ⟨skewU k, hU⟩ x
  have h4 : euclid (star x) = euclid x := euclid_star x
  rw [h3, h4, h2]
  linarith

/-- `2` is a radius in every dimension. -/
theorem mem_odd {n : ℕ} : (2 : ℝ) ∈ radii n := by
  refine ⟨by norm_num, 1, 1, fun x => sq_le_sq_le (by norm_num) ?_⟩
  rw [show ((1 : Matrix.unitaryGroup (Fin n) ℂ) : Mat n) = 1 from rfl]
  simp only [Matrix.one_mulVec]
  have h : ∀ i : Fin n, ‖x i - star (x i)‖ ^ 2 ≤ (2 : ℝ) ^ 2 * ‖x i‖ ^ 2 := by
    intro i
    have h1 : ‖x i - star (x i)‖ ≤ ‖x i‖ + ‖star (x i)‖ := norm_sub_le _ _
    calc ‖x i - star (x i)‖ ^ 2 ≤ (‖x i‖ + ‖star (x i)‖) ^ 2 := by gcongr
      _ = (2 * ‖x i‖) ^ 2 := by simp; ring
      _ = (2 : ℝ) ^ 2 * ‖x i‖ ^ 2 := by ring
  calc euclid (x - star x) ^ 2 = ∑ i, ‖(x - star x) i‖ ^ 2 := euclid_sq (x - star x)
    _ ≤ ∑ i, (2 : ℝ) ^ 2 * ‖x i‖ ^ 2 := Finset.sum_le_sum (fun i _ => h i)
    _ = (2 : ℝ) ^ 2 * euclid x ^ 2 := by rw [euclid_sq, ← Finset.mul_sum]

end
end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_442655.main := by
  intro n hn
  cases' Nat.even_or_odd n with hEven hOdd
  · constructor
    · rw [if_pos hEven]
      obtain ⟨k, rfl⟩ := hEven
      rw [← two_mul]
      exact OMA.Aux.mem_even (by omega : 0 < k)
    · rw [if_pos hEven]
      intro r hr
      exact OMA.Aux.le_sqrt_two hn hr
  · constructor
    · rw [if_neg (Nat.not_even_iff_odd.mpr hOdd)]
      exact OMA.Aux.mem_odd
    · rw [if_neg (Nat.not_even_iff_odd.mpr hOdd)]
      intro r hr
      exact OMA.Aux.le_two hOdd hr
```
