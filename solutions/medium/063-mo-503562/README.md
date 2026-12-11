# 063 · Determinant related to a union-closed family of sets

- **Problem id:** `mo-503562` · **Tier:** medium · **Source:** MathOverflow — https://mathoverflow.net/questions/503562
- **lefttosolve.com:** https://lefttosolve.com/p/mo-503562 (open at launch; first solved there 2026-11-28; reference proof 69 lines)
- **Exactly what the model saw:** [`problems/medium/063-mo-503562/`](../../../problems/medium/063-mo-503562/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Let $\mathcal{F} = \{A_1, \ldots, A_n\}$ be a union-closed family of sets with universe $\bigcup_{i=1}^n A_i = [q] = \{1, \ldots, q\}$.

Let $M = [m_{ij}]$ be the $n \times n$ matrix with $m_{ij} = \prod_{k \in A_i \cup A_j} x_k$.

For $k \in [q]$ let $f(k)$ be the frequency in $\mathcal{F}$ of $k$, i.e. the number of sets in $\mathcal{F}$ that contain $k$.

Experimentally, it seems that:

$$\det(M) = P(x_1, \ldots, x_q) \prod_{k = 1}^q x_k^{f(k)}$$

and $x_1, \ldots, x_q$ do not divide $P(x_1, \ldots, x_q)$.

For example if $\mathcal{F} = \mathcal{P}([3])$ then:

$$\det(M) = x_1^4x_2^4x_3^4(x_1 - 1)^4(x_2 - 1)^4(x_3 - 1)^4$$

if $\mathcal{F} = \{\{1\},\{1,2\},\{1,2,3\}\}$ then:

$$\det(M) = x_1^3x_2^2x_3(x_2 - 1)(x_3 - 1)$$

if $\mathcal{F} = \{\emptyset,\{1,2\},\{1,3\},\{2,3\},\{1,2,3\}\}$ then:

$$\det(M) = -x_1^3x_2^3x_3^3(x_1 - 1)(x_2 - 1)(x_3 - 1)(2x_1x_2x_3 - x_1x_2 - x_1x_3 - x_2x_3 + 1)$$

I suppose that the determinant formula could be derivable from the Dedekind-Frobenius determinant, Lindström–Wilf formula (see e.g. Theorem 3.1 in GCD MATRICES, POSETS, AND NONINTERSECTING PATHS by ERCAN ALTINISIK, BRUCE E. SAGAN, AND NAIM TUGLU) or some related theorems.

I would like …

## Lean target

`OMA.S_mo_503562.main` in `OMAStatements.S_mo_503562`:

```lean
theorem main :
    ∀ (n q : ℕ) (A : Fin n → Finset (Fin q)),
    Function.Injective A →
    (∀ i j, ∃ t, A t = A i ∪ A j) →
    (∀ k : Fin q, ∃ i, k ∈ A i) →
    ∃ P : MvPolynomial (Fin q) ℤ,
      (unionMatrix A).det = P * (∏ k, MvPolynomial.X k ^ frequency A k) ∧
      ∀ k : Fin q, ¬ MvPolynomial.X k ∣ P
```

## Outcome

**Solved** on attempt 1 of 3 (143,673 output tokens, proof).

Totals over all attempts: 1 attempt(s), 143,673 output tokens, 4,996,460 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 143,673 | 186,675 | 4,996,460 | 53 | 53 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_503562

open scoped BigOperators
open MvPolynomial Matrix Finset

namespace OMA.Aux
variable {n q : ℕ}

noncomputable def N (A : Fin n → Finset (Fin q)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin q) ℤ) :=
  fun i j => ∏ k ∈ A j \ A i, X k

theorem prod_union_sdiff {α : Type*} [DecidableEq α] {M : Type*} [CommMonoid M]
    (s t : Finset α) (f : α → M) :
    (∏ k ∈ s ∪ t, f k) = (∏ k ∈ s, f k) * ∏ k ∈ t \ s, f k := by
  rw [← Finset.prod_union (Finset.disjoint_sdiff : Disjoint s (t \ s))]
  congr 1
  ext k
  simp

theorem det_unionMatrix_eq (A : Fin n → Finset (Fin q)) :
    (S_mo_503562.unionMatrix A).det =
      (∏ i : Fin n, ∏ k ∈ A i, X k) * (N A).det := by
  classical
  have hM : S_mo_503562.unionMatrix A =
      Matrix.diagonal (fun i => ∏ k ∈ A i, X k) * N A := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul, S_mo_503562.unionMatrix, N]
    exact prod_union_sdiff (A i) (A j) (fun k => (X k : MvPolynomial (Fin q) ℤ))
  rw [hM, Matrix.det_mul, Matrix.det_diagonal]

theorem prod_frequency_eq (A : Fin n → Finset (Fin q)) :
    (∏ i : Fin n, ∏ k ∈ A i, (X k : MvPolynomial (Fin q) ℤ)) =
      ∏ k : Fin q, X k ^ S_mo_503562.frequency A k := by
  classical
  calc (∏ i : Fin n, ∏ k ∈ A i, (X k : MvPolynomial (Fin q) ℤ))
      _ = ∏ i : Fin n, ∏ k ∈ (univ : Finset (Fin q)),
          (if k ∈ A i then (X k : MvPolynomial (Fin q) ℤ) else 1) := by
        apply Finset.prod_congr rfl
        intro i _
        have hf : Finset.univ.filter (fun k : Fin q => k ∈ A i) = A i := by
          apply Finset.ext
          intro k
          simp
        rw [← Finset.prod_filter, hf]
      _ = ∏ k : Fin q, ∏ i : Fin n,
          (if k ∈ A i then (X k : MvPolynomial (Fin q) ℤ) else 1) := by
        rw [Finset.prod_comm]
      _ = ∏ k : Fin q, ∏ i ∈ (univ : Finset (Fin n)).filter (fun i => k ∈ A i),
          (X k : MvPolynomial (Fin q) ℤ) := by
        apply Finset.prod_congr rfl
        intro k _
        show (∏ i ∈ (univ : Finset (Fin n)), (if k ∈ A i then (X k : MvPolynomial (Fin q) ℤ) else 1)) = _
        rw [Finset.prod_filter]
      _ = ∏ k : Fin q, X k ^ (Finset.univ.filter (fun i => k ∈ A i)).card := by
        apply Finset.prod_congr rfl
        intro k _
        rw [Finset.prod_const]
      _ = ∏ k : Fin q, X k ^ S_mo_503562.frequency A k := rfl

noncomputable def Z (A : Fin n → Finset (Fin q)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if A j ⊆ A i then 1 else 0

theorem ct_prod_X (s : Finset (Fin q)) :
    constantCoeff (∏ k ∈ s, (X k : MvPolynomial (Fin q) ℤ)) = if s = ∅ then (1 : ℤ) else 0 := by
  classical
  by_cases h : s = ∅
  · rw [h, map_prod, Finset.prod_empty, if_pos rfl]
  · rw [if_neg h, map_prod]
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact Finset.prod_eq_zero hk (constantCoeff_X ℤ k)

theorem map_N_eq_Z (A : Fin n → Finset (Fin q)) : constantCoeff.mapMatrix (N A) = Z A := by
  classical
  apply Matrix.ext
  intro i j
  show constantCoeff (∏ k ∈ A j \ A i, (X k : MvPolynomial (Fin q) ℤ)) =
    (if A j ⊆ A i then (1 : ℤ) else 0)
  rw [ct_prod_X]
  simp [Finset.sdiff_eq_empty_iff_subset]

theorem only_one_perm (A : Fin n → Finset (Fin q)) (hA : Function.Injective A)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, A i ⊆ A (σ i)) : σ = 1 := by
  classical
  have hcard : ∀ i : Fin n, (A i).card = (A (σ i)).card := by
    intro i
    by_contra hc
    have hlt : (A i).card < (A (σ i)).card :=
      Nat.lt_of_le_of_ne (Finset.card_le_card (h i)) hc
    have hsum : ∑ j : Fin n, (A j).card < ∑ j : Fin n, (A (σ j)).card :=
      Finset.sum_lt_sum (fun j _ => Finset.card_le_card (h j)) ⟨i, Finset.mem_univ i, hlt⟩
    have heq : ∑ j : Fin n, (A (σ j)).card = ∑ j : Fin n, (A j).card := by
      apply Finset.sum_bij' (fun j _ => σ j) (fun j _ => σ.symm j)
      <;> simp_all [Equiv.apply_symm_apply]
    linarith
  have h2 : ∀ i, A i = A (σ i) :=
    fun i => Finset.eq_of_subset_of_card_le (h i) (Nat.le_of_eq (hcard i).symm)
  exact Equiv.Perm.ext (fun i => hA (h2 i).symm)

theorem det_Z_eq_one (A : Fin n → Finset (Fin q)) (hA : Function.Injective A) :
    (Z A).det = (1 : ℤ) := by
  classical
  have hkey : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → ∃ i : Fin n, Z A (σ i) i = 0 := by
    intro σ hσ
    by_contra hc
    have hall : ∀ i : Fin n, A i ⊆ A (σ i) := by
      intro i
      by_contra hnot
      exact hc (Exists.intro i (by show Z A (σ i) i = 0; rw [Z, if_neg hnot]))
    exact hσ (only_one_perm A hA σ hall)
  rw [Matrix.det_apply]
  have h1 : ∑ σ ∈ ({1} : Finset (Equiv.Perm (Fin n))), Equiv.Perm.sign σ • ∏ i : Fin n, Z A (σ i) i =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, Z A (σ i) i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro σ hσ hmem
    simp only [Finset.mem_singleton] at hmem
    obtain ⟨i, hz⟩ := hkey σ (fun hh => hmem hh)
    rw [show (∏ j : Fin n, Z A (σ j) j) = 0 from
      Finset.prod_eq_zero (Finset.mem_univ i) hz]
    rw [smul_zero]
  rw [h1.symm, Finset.sum_singleton]
  simp [Z]

theorem ct_det_N (A : Fin n → Finset (Fin q)) (hA : Function.Injective A) :
    constantCoeff (N A).det = (1 : ℤ) := by
  classical
  rw [RingHom.map_det, map_N_eq_Z, det_Z_eq_one A hA]

theorem not_X_dvd (A : Fin n → Finset (Fin q)) (hA : Function.Injective A) (k : Fin q) :
    ¬ X k ∣ (N A).det := by
  classical
  intro h
  obtain ⟨Q, hQ⟩ := h
  have h1 : constantCoeff ((N A).det) = (0 : ℤ) := by
    rw [hQ, map_mul, constantCoeff_X ℤ k, zero_mul]
  rw [ct_det_N A hA] at h1
  exact one_ne_zero h1

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_503562.main := by
  classical
  intro n q A hA _ _
  refine ⟨(OMA.Aux.N A).det, ?_, ?_⟩
  · rw [OMA.Aux.det_unionMatrix_eq, OMA.Aux.prod_frequency_eq, mul_comm]
  · intro k
    exact OMA.Aux.not_X_dvd A hA k
```
