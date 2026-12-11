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
