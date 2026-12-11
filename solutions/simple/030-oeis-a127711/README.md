# 030 · A127711: Inverse of the triangle A(n,k) = 1/F(n+1) if k <= n <= 2k, 0 otherwise.

- **Problem id:** `oeis-a127711` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A127711
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a127711 (open at launch; first solved there 2026-11-27; reference proof 15 lines)
- **Exactly what the model saw:** [`problems/simple/030-oeis-a127711/`](../../../problems/simple/030-oeis-a127711/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

It is conjectured that all elements of this triangle are integers. Row sums are A127712.

## Lean target

`OMA.S_oeis_a127711.main` in `OMAStatements.S_oeis_a127711`:

```lean
theorem main : ∀ (N : ℕ) (i j : Fin (N + 1)),
    ∃ z : ℤ, (triangle N)⁻¹ i j = (z : ℚ)
```

## Outcome

**Solved** on attempt 1 of 3 (81,159 output tokens, proof).

Totals over all attempts: 1 attempt(s), 136,334 output tokens, 4,735,568 total tokens, plus 1 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| – | infra_error | 55,175 | 78,863 | 1,118,102 | 33 | 33 | 0 |
| 1 | solved | 81,159 | 140,723 | 3,617,466 | 61 | 67 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a127711
import Mathlib

namespace OMA.Aux
open Matrix Finset
open scoped BigOperators

theorem pow_eq_zero_of_apply_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : ∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) → M i j = 0) : M ^ n = 0 := by
  have key : ∀ (k : ℕ) (i j : Fin n), (i : ℕ) < (j : ℕ) + k → (M ^ k) i j = 0 := by
    intro k
    induction' k with k ih
    · intro i j h
      have hv : ¬((i : ℕ) = (j : ℕ)) := by omega
      rw [pow_zero, Matrix.one_apply,
        if_neg (fun he : i = j => hv (congrArg (fun x : Fin n => (x : ℕ)) he))]
    · intro l j h
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      by_cases hm : (m : ℕ) ≤ (j : ℕ)
      · rw [hM m j hm, mul_zero]
      · rw [ih l m (by omega), zero_mul]
  refine Matrix.ext (fun i j => ?_)
  have hi := i.isLt
  show (M ^ n) i j = (0 : ℤ)
  rw [key n i j]
  omega

/-- −1 at positions j < i ≤ 2j, 0 elsewhere (in particular on and above the diagonal). -/
def Bm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (j : ℕ) < (i : ℕ) ∧ (i : ℕ) ≤ 2 * (j : ℕ) then (-1 : ℤ) else 0

/-- the 0-1 unit lower triangular matrix (j ≤ i ≤ 2j). -/
def Am (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := 1 - Bm n

/-- its two-sided inverse over ℤ -/
def Sm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := ∑ k ∈ Finset.range n, Bm n ^ k

theorem Bm_apply (n : ℕ) (i j : Fin n) :
    Bm n i j = if (j : ℕ) < (i : ℕ) ∧ (i : ℕ) ≤ 2 * (j : ℕ) then (-1 : ℤ) else 0 := rfl

theorem Bm_eq_zero (n : ℕ) (i j : Fin n) (h : (i : ℕ) ≤ (j : ℕ)) : Bm n i j = 0 := by
  rw [Bm_apply]
  split_ifs with hc
  · exact absurd hc.1 (by omega)
  · rfl

theorem pow_Bm_zero (n : ℕ) : Bm n ^ n = 0 :=
  pow_eq_zero_of_apply_eq_zero (M := Bm n) (Bm_eq_zero n)

theorem Am_apply (n : ℕ) (i j : Fin n) :
    Am n i j = if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ 2 * (j : ℕ) then (1 : ℤ) else 0 := by
  rw [Am, Matrix.sub_apply, Matrix.one_apply, Bm_apply]
  split_ifs with h1 h2 h3 <;> simp only [Fin.ext_iff] at * <;> omega

theorem Am_mul_Sm (n : ℕ) : Am n * Sm n = 1 := by
  rw [Am, Sm, mul_neg_geom_sum, pow_Bm_zero, sub_zero]

theorem Sm_mul_Am (n : ℕ) : Sm n * Am n = 1 := by
  rw [Am, Sm, geom_sum_mul_neg, pow_Bm_zero, sub_zero]

/-- two-sided inverses determine the (non-singular) matrix inverse -/
theorem inv_eq_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [CommRing α]
    (A B : Matrix n n α) (h1 : A * B = 1) (h2 : B * A = 1) : A⁻¹ = B := by
  have hA : IsUnit A.det := Matrix.isUnit_det_of_right_inverse h1
  have h : B = A⁻¹ :=
    calc B = B * 1 := (Matrix.mul_one B).symm
      _ = B * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA]
      _ = (B * A) * A⁻¹ := (Matrix.mul_assoc B A A⁻¹).symm
      _ = 1 * A⁻¹ := by rw [h2]
      _ = A⁻¹ := Matrix.one_mul A⁻¹
  exact h.symm

/-- (a * b)⁻¹ = c * d when b, c are two-sided inverse to each other and so are a, d. -/
theorem mul_inv_aux {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [CommRing α]
    (a b c d : Matrix n n α) (hbc : b * c = 1) (hcb : c * b = 1) (had : a * d = 1) (hda : d * a = 1) :
    (a * b)⁻¹ = c * d := by
  refine inv_eq_of_mul_eq_one (a * b) (c * d) ?_ ?_
  · rw [Matrix.mul_assoc a b (c * d), ← Matrix.mul_assoc b c d, hbc, Matrix.one_mul, had]
  · rw [Matrix.mul_assoc c d (a * b), ← Matrix.mul_assoc d a b, hda, Matrix.one_mul, hcb]

abbrev cIQ : ℤ →+* ℚ := Int.castRingHom ℚ

/-- the triangle modulated to ℚ -/
def Mq (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := (Am n).map cIQ

/-- the integral inverse of Mq, transported to ℚ -/
def Sq (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := (Sm n).map cIQ

def vq (n : ℕ) : Fin n → ℚ := fun i => (Nat.fib (i.val + 1) : ℚ)

theorem vq_apply (n : ℕ) (i : Fin n) : vq n i = (Nat.fib (i.val + 1) : ℚ) := rfl

/-- the row scaling 1/fib(i+1) -/
def Dq (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun i => (vq n i)⁻¹)

/-- its inverse, the column scaling fib(i+1) -/
def Fq (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (vq n)

theorem Mq_apply (n : ℕ) (i j : Fin n) :
    Mq n i j = if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ 2 * (j : ℕ) then (1 : ℚ) else 0 := by
  show ((Am n i j : ℤ) : ℚ) = _
  rw [Am_apply]
  norm_cast

theorem Mq_mul_Sq (n : ℕ) : Mq n * Sq n = 1 := by
  rw [Mq, Sq, ← Matrix.map_mul, Am_mul_Sm]
  exact Matrix.map_one cIQ (map_zero cIQ) (map_one cIQ)

theorem Sq_mul_Mq (n : ℕ) : Sq n * Mq n = 1 := by
  rw [Sq, Mq, ← Matrix.map_mul, Sm_mul_Am]
  exact Matrix.map_one cIQ (map_zero cIQ) (map_one cIQ)

theorem fib_cast_ne_zero (n : ℕ) (i : Fin n) : (vq n i : ℚ) ≠ 0 := by
  simp only [vq, Ne]
  exact Nat.cast_ne_zero.mpr ((Nat.fib_pos.mpr (Nat.succ_pos _)).ne_zero)

theorem Dq_mul_Fq (n : ℕ) : Dq n * Fq n = 1 := by
  rw [Dq, Fq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
  funext i
  simp only [Pi.one_apply, inv_mul_cancel₀ (fib_cast_ne_zero n i)]

theorem Fq_mul_Dq (n : ℕ) : Fq n * Dq n = 1 := by
  rw [Fq, Dq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
  funext i
  simp only [Pi.one_apply, mul_inv_cancel₀ (fib_cast_ne_zero n i)]

theorem triangle_eq (N : ℕ) :
    OMA.S_oeis_a127711.triangle N = Dq (N + 1) * Mq (N + 1) := by
  refine Matrix.ext (fun i j => ?_)
  rw [OMA.S_oeis_a127711.triangle, Dq, Matrix.diagonal_mul, Mq_apply, vq_apply]
  split_ifs <;> simp only [mul_one, mul_zero]

theorem Sq_Fq_apply (n : ℕ) (i j : Fin n) :
    (Sq n * Fq n) i j = ((Sm n i j * (Nat.fib (j.val + 1) : ℤ) : ℤ) : ℚ) := by
  rw [Sq, Fq, Matrix.mul_diagonal, Matrix.map_apply, vq_apply]
  show ((Sm n i j : ℤ) : ℚ) * (Nat.fib (j.val + 1) : ℚ) = _
  push_cast
  rfl

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a127711.main := by
  intro N i j
  have hinv : (OMA.S_oeis_a127711.triangle N)⁻¹ = OMA.Aux.Sq (N + 1) * OMA.Aux.Fq (N + 1) := by
    rw [OMA.Aux.triangle_eq]
    exact OMA.Aux.mul_inv_aux _ _ _ _ (OMA.Aux.Mq_mul_Sq _) (OMA.Aux.Sq_mul_Mq _)
      (OMA.Aux.Dq_mul_Fq _) (OMA.Aux.Fq_mul_Dq _)
  use OMA.Aux.Sm (N + 1) i j * (Nat.fib (j.val + 1) : ℤ)
  rw [hinv, OMA.Aux.Sq_Fq_apply]
```
