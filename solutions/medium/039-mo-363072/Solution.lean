import OMAStatements.S_mo_363072
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Real.Basic

open Finset Matrix

namespace OMA.Aux

/-- If `E ≥ 0` has equal row and column sums, `f` is zero on the diagonal and has
nonnegative sum along every permutation, then `∑ i k, E i k * f i k ≥ 0`. -/
theorem pad_ineq {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → Fin n → ℝ)
    (hE0 : ∀ i k, 0 ≤ E i k)
    (hEq : ∀ i, ∑ k, E i k = ∑ k, E k i)
    (hf0 : ∀ i, f i i = 0)
    (hf : ∀ π : Equiv.Perm (Fin n), 0 ≤ ∑ i, f i (π i)) :
    0 ≤ ∑ i, ∑ k, E i k * f i k := by
  classical
  let g : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => ∑ i, ∑ k, X i k * f i k
  have hg_add : ∀ X Y, g (X + Y) = g X + g Y := by
    intro X Y
    simp only [g, Matrix.add_apply, Finset.sum_add_distrib, add_mul]
  have hg_smul : ∀ (c : ℝ) X, g (c • X) = c * g X := by
    intro c X
    dsimp only [g]
    have h2 : ∀ i, ∑ k, (c • X) i k * f i k = c * ∑ k, X i k * f i k := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [Finset.sum_congr rfl (fun i _ => h2 i), ← Finset.mul_sum]
  have hperm : ∀ π : Equiv.Perm (Fin n), g (π.permMatrix ℝ) = ∑ i, f i (π i) := by
    intro π
    dsimp only [g]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∑ k, (π.permMatrix ℝ) i k * f i k = ∑ k, (if π i = k then f i k else 0) :=
      Finset.sum_congr rfl fun k _ => by
        have h3 : (π.permMatrix ℝ) i k = (if π i = k then (1 : ℝ) else 0) := by
          simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
        rcases eq_or_ne (π i) k with h | h
        · rw [h3, if_pos h, if_pos h, one_mul]
        · rw [h3, if_neg h, if_neg h, zero_mul]
    rw [h2, Finset.sum_ite_eq Finset.univ (π i) (fun k => f i k)]
    simp only [Finset.mem_univ, if_true]
  have hK : Convex ℝ {X | 0 ≤ g X} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [hg_add, hg_smul, hg_smul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hch : convexHull ℝ {X | ∃ π : Equiv.Perm (Fin n), π.permMatrix ℝ = X} ≤ {X | 0 ≤ g X} :=
    convexHull_min (fun X hX => by
      obtain ⟨π, rfl⟩ := hX
      simp only [Set.mem_setOf_eq, hperm]
      exact hf π) hK
  -- padding E by a diagonal matrix to make it a scalar multiple of a doubly stochastic matrix
  let r : Fin n → ℝ := fun i => ∑ k, E i k
  have hr0 : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun k _ => hE0 i k
  let C : ℝ := ∑ i, r i
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => hr0 i
  have hrle : ∀ i, r i ≤ C :=
    fun i => Finset.single_le_sum (fun k _ => hr0 k) (Finset.mem_univ i)
  let Ê : Matrix (Fin n) (Fin n) ℝ := fun i k => E i k + (if k = i then C - r i else 0)
  have hÊ0 : ∀ i k, 0 ≤ Ê i k := by
    intro i k
    simp only [Ê]
    rcases eq_or_ne k i with h | h
    · rw [if_pos h]
      exact add_nonneg (hE0 i k) (sub_nonneg.mpr (hrle i))
    · rw [if_neg h, add_zero]
      exact hE0 i k
  have hÊrow : ∀ i, ∑ k, Ê i k = C := by
    intro i
    have h1 : ∑ k : Fin n, (if k = i then C - r i else (0 : ℝ)) = C - r i := by
      rw [Finset.sum_ite_eq' Finset.univ i (fun _ => C - r i)]
      simp only [Finset.mem_univ, if_true]
    calc ∑ k, Ê i k = ∑ k, E i k + ∑ k, (if k = i then C - r i else 0) := Finset.sum_add_distrib
      _ = r i + (C - r i) := by rw [h1]
      _ = C := by linarith [hrle i]
  have hÊcol : ∀ k, ∑ i, Ê i k = C := by
    intro k
    have h1 : ∑ i : Fin n, (if k = i then C - r i else (0 : ℝ)) = C - r k := by
      rw [Finset.sum_ite_eq Finset.univ k (fun i => C - r i)]
      simp only [Finset.mem_univ, if_true]
    have h2 : ∑ i, E i k = r k := by
      have h3 := hEq k
      simpa only [r] using h3.symm
    calc ∑ i, Ê i k = ∑ i, E i k + ∑ i, (if k = i then C - r i else 0) := Finset.sum_add_distrib
      _ = r k + (C - r k) := by rw [h1, h2]
      _ = C := by linarith [hrle k]
  obtain ⟨M', hM', hME⟩ : ∃ M' ∈ doublyStochastic ℝ (Fin n), Ê = C • M' :=
    (exists_mem_doublyStochastic_eq_smul_iff hC0).mpr ⟨hÊ0, hÊrow, hÊcol⟩
  have h2 : 0 ≤ g M' := by
    have h3 : M' ∈ convexHull ℝ {X | ∃ π : Equiv.Perm (Fin n), π.permMatrix ℝ = X} := by
      rw [← doublyStochastic_eq_convexHull_permMatrix]
      exact hM'
    exact hch h3
  have h5 : 0 ≤ g Ê := by
    rw [hME, hg_smul]
    exact mul_nonneg hC0 h2
  let D : Matrix (Fin n) (Fin n) ℝ := fun i k => if k = i then C - r i else 0
  have hÊEq : Ê = E + D := by
    ext i k
    exact rfl
  have hgD : g D = 0 := by
    have h1 : ∀ i k, D i k * f i k = 0 := by
      intro i k
      simp only [D]
      rcases eq_or_ne k i with h | h
      · rw [if_pos h]
        have hk : f i k = 0 := by rw [h]; exact hf0 i
        rw [hk, mul_zero]
      · rw [if_neg h, zero_mul]
    simp only [g, h1, Finset.sum_const_zero]
  have h6 : g Ê = g E := by
    rw [hÊEq, hg_add, hgD, add_zero]
  show 0 ≤ g E
  rw [← h6]
  exact h5

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_363072.main := by
  intro n A B hrow hcol hB σ hon hoff hmax
  classical
  let f : Fin n → Fin n → ℝ := fun i k => B i (σ i) - B i (σ k)
  have hf0 : ∀ i, f i i = 0 := fun i => sub_self (B i (σ i))
  have hf : ∀ π : Equiv.Perm (Fin n), 0 ≤ ∑ i, f i (π i) := by
    intro π
    have h1 : ∑ i, f i (π i) = (∑ i, B i (σ i)) - ∑ i, B i (σ (π i)) := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => rfl) ?_
      rw [Finset.sum_sub_distrib]
    rw [h1, sub_nonneg]
    simpa only [Equiv.trans_apply] using hmax (π.trans σ)
  -- the off-diagonal (with respect to σ) part of -A, reindexed through σ
  let E : Matrix (Fin n) (Fin n) ℝ :=
    fun i k => -A i (σ k) + (if k = i then A i (σ i) else 0)
  have hEdef (i k : Fin n) : E i k = -A i (σ k) + (if k = i then A i (σ i) else 0) := rfl
  have hE0 : ∀ i k, 0 ≤ E i k := by
    intro i k
    rw [hEdef]
    rcases eq_or_ne k i with h | h
    · rw [if_pos h, ← h]
      linarith
    · rw [if_neg h, add_zero]
      exact neg_nonneg.mpr (hoff i (σ k) fun he => h (σ.injective he))
  have hErow : ∀ i, ∑ k, E i k = A i (σ i) := by
    intro i
    calc ∑ k, E i k
        = (∑ k, -A i (σ k)) + ∑ k, (if k = i then A i (σ i) else 0) := by
            rw [Finset.sum_congr rfl fun k _ => hEdef i k, Finset.sum_add_distrib]
      _ = -(∑ k, A i (σ k)) + A i (σ i) := by
            rw [Finset.sum_neg_distrib,
              Finset.sum_ite_eq' Finset.univ i (fun k => A i (σ i))]
            simp only [Finset.mem_univ, if_true]
      _ = -(∑ k, A i k) + A i (σ i) := by rw [Equiv.sum_comp σ (fun k => A i k)]
      _ = A i (σ i) := by rw [hrow i, neg_zero, zero_add]
  have hEcol : ∀ i, ∑ k, E k i = A i (σ i) := by
    intro i
    calc ∑ k, E k i
        = (∑ k, -A k (σ i)) + ∑ k, (if i = k then A k (σ k) else 0) := by
            rw [Finset.sum_congr rfl fun k _ => hEdef k i, Finset.sum_add_distrib]
      _ = -(∑ k, A k (σ i)) + A i (σ i) := by
            rw [Finset.sum_neg_distrib, Finset.sum_ite_eq Finset.univ i (fun k => A k (σ k))]
            simp only [Finset.mem_univ, if_true]
      _ = A i (σ i) := by rw [hcol (σ i), neg_zero, zero_add]
  have hEq : ∀ i, ∑ k, E i k = ∑ k, E k i := fun i => by rw [hErow, hEcol]
  have hsum (i : Fin n) : ∑ k, A i (σ k) = 0 := by
    have h2 : ∑ k, A i (σ k) = ∑ k, A i k := Equiv.sum_comp σ (A i)
    rw [h2, hrow i]
  have hA (i k : Fin n) : E i k * f i k = -A i (σ k) * f i k := by
    rw [hEdef, add_mul]
    rcases eq_or_ne k i with h | h
    · rw [if_pos h]
      have hk : f i k = 0 := by
        show B i (σ i) - B i (σ k) = 0
        rw [h, sub_self]
      rw [hk, mul_zero, mul_zero, add_zero]
    · rw [if_neg h, zero_mul, add_zero]
  have hT : ∑ i, ∑ k, A i (σ k) * f i k = -(∑ i, ∑ j, A i j * B i j) := by
    calc ∑ i, ∑ k, A i (σ k) * f i k
        = ∑ i, ((∑ k, A i (σ k)) * B i (σ i) - ∑ k, A i (σ k) * B i (σ k)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h2 : ∑ k, A i (σ k) * f i k = ∑ k, A i (σ k) * (B i (σ i) - B i (σ k)) :=
              Finset.sum_congr rfl fun k _ => rfl
            simp only [h2, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ i, (0 - ∑ k, A i (σ k) * B i (σ k)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsum i, zero_mul]
      _ = ∑ i, -(∑ k, A i (σ k) * B i (σ k)) := Finset.sum_congr rfl fun i _ => zero_sub _
      _ = -(∑ i, ∑ k, A i (σ k) * B i (σ k)) := by rw [Finset.sum_neg_distrib]
      _ = -(∑ i, ∑ j, A i j * B i j) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Equiv.sum_comp σ (fun j => A i j * B i j)
  have hmain : ∑ i, ∑ k, E i k * f i k = ∑ i, ∑ j, A i j * B i j := by
    calc ∑ i, ∑ k, E i k * f i k
        = ∑ i, ∑ k, -A i (σ k) * f i k :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hA i k
      _ = ∑ i, ∑ k, -(A i (σ k) * f i k) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => neg_mul _ _
      _ = -(∑ i, ∑ k, A i (σ k) * f i k) := by simp only [Finset.sum_neg_distrib]
      _ = -(-(∑ i, ∑ j, A i j * B i j)) := by rw [hT]
      _ = ∑ i, ∑ j, A i j * B i j := neg_neg _
  have hres : 0 ≤ ∑ i, ∑ k, E i k * f i k :=
    OMA.Aux.pad_ineq E f hE0 hEq hf0 hf
  rw [hmain] at hres
  exact hres
