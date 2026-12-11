# 039 · Frobenius inner product of a zero line-sum matrix and a doubly stochastic matrix

- **Problem id:** `mo-363072` · **Tier:** medium · **Source:** MathOverflow — https://mathoverflow.net/questions/363072
- **lefttosolve.com:** https://lefttosolve.com/p/mo-363072 (open at launch; first solved there 2026-11-27; reference proof 24 lines)
- **Exactly what the model saw:** [`problems/medium/039-mo-363072/`](../../../problems/medium/039-mo-363072/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Let $A$, $B$ be two $n\times n$ real matrices.

Let $A$ be a zero line-sum matrix where each row sum and each column sum equals zero, i.e., $$\sum_{i=1}^{n}a_{ij}=\sum_{j=1}^{n}a_{ij}=0 $$ (it seems there is no name for such matrix, see Name for matrices with vanishing row and column sums).

Let $B$ be a matrix where every entry is non-negative and each row sum and each column sum equals 1, i.e.,
$$\sum_{i=1}^{n}b_{ij}=\sum_{j=1}^{n}b_{ij}=1, b_{ij}\geq 0 $$ ($B$ is a doubly stochastic matrix).

An index set $S\subset[n]\times[n]$ is a permutation set if $S$ has $n$ elements and if for every $(i,j),(i'j')\in S$, $(i,j)\neq(i',j')$ then $i\neq i;$ and $j\neq j'$.

Now suppose there exists a permutation set $S$ such that $a_{ij}\geq 0$ for every $(i,j)\in S$, $a_{ij}\leq 0$ for every $(i,j)\notin S$ and $\sum_{(i,j)\in S} b_{ij}\geq \sum_{(i,j)\in S'} b_{ij}$ for every permuation set $S'$. Is it true that $\langle A,B\rangle_F\geq 0$?

Note this is obviously true if $B$ is a permutation matrix or if $b_{ij}=1/n$ for every $(i,j)$. These seems like the two extreme cases. But how to prove it in general?

## Lean target

`OMA.S_mo_363072.main` in `OMAStatements.S_mo_363072`:

```lean
theorem main :
    ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    (hB : B ∈ doublyStochastic ℝ (Fin n)) (σ : Equiv.Perm (Fin n))
    (hon : ∀ i, 0 ≤ A i (σ i)) (hoff : ∀ i j, j ≠ σ i → A i j ≤ 0)
    (hmax : ∀ τ : Equiv.Perm (Fin n), ∑ i, B i (τ i) ≤ ∑ i, B i (σ i)),
    0 ≤ ∑ i, ∑ j, A i j * B i j
```

## Outcome

**Solved** on attempt 3 of 3 (118,187 output tokens, proof).

Totals over all attempts: 3 attempt(s), 518,287 output tokens, 33,403,189 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 200,085 | 307,120 | 18,295,109 | 108 | 115 | 0 |
| 2 | token_budget | 200,015 | 273,860 | 8,185,786 | 56 | 64 | 0 |
| 3 | solved | 118,187 | 183,179 | 6,922,294 | 69 | 70 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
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
```
