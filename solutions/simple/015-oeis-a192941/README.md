# 015 · A192941: Constant term of the reduction by x^2 -> x+1 of the polynomial p(n,x)=(2x+1)(2x+2)...(2x+n).

- **Problem id:** `oeis-a192941` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A192941
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a192941 (open at launch; first solved there 2026-11-28; reference proof 9 lines)
- **Exactly what the model saw:** [`problems/simple/015-oeis-a192941/`](../../../problems/simple/015-oeis-a192941/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: a(n) +(-2*n-1)*a(n-1) +(n^2-5)*a(n-2)=0.

## Lean target

`OMA.S_oeis_a192941.main` in `OMAStatements.S_oeis_a192941`:

```lean
theorem main : ∀ n : ℕ, 2 ≤ n →
    a n + (-2 * (n : ℤ) - 1) * a (n - 1) + ((n : ℤ) ^ 2 - 5) * a (n - 2) = 0
```

## Outcome

**Solved** on attempt 1 of 3 (80,317 output tokens, proof).

Totals over all attempts: 1 attempt(s), 80,317 output tokens, 1,908,145 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 80,317 | 122,356 | 1,908,145 | 39 | 44 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a192941

namespace OMA.Aux
open Polynomial Finset
namespace S

open OMA.S_oeis_a192941

noncomputable def mm : ℤ[X] := X ^ 2 - X - 1
theorem mm_def : mm = X ^ 2 - X - 1 := rfl

theorem mm_degree : degree mm = 2 := by
  rw [mm_def]
  compute_degree
  <;> norm_num

theorem mm_natDegree : natDegree mm = 2 := by
  rw [mm_def]
  compute_degree
  <;> norm_num

theorem mm_ne_one : mm ≠ 1 := by
  intro h
  have hd := mm_degree
  rw [h, degree_one] at hd
  norm_num at hd

theorem mm_monic : Monic mm := by
  rw [mm_def]
  monicity
  <;> norm_num

private theorem deg_at_most_one (u v : ℤ) : degree (C u + C v * X) ≤ 1 := by
  refine (degree_add_le _ _).trans (max_le_iff.mpr ⟨?_, ?_⟩)
  · exact le_trans degree_C_le (by decide : (0 : WithBot ℕ) ≤ 1)
  · exact degree_C_mul_X_le v

private theorem deg_lt (u v : ℤ) : degree (C u + C v * X) < degree mm := by
  rw [mm_degree]
  exact lt_of_le_of_lt (deg_at_most_one u v) (by decide : (1 : WithBot ℕ) < 2)

private theorem c0 (u v : ℤ) : (C u + C v * X).coeff 0 = u := by
  rw [coeff_add, coeff_mul_X_zero, coeff_C_zero, add_zero]

private theorem c1 (u v : ℤ) : (C u + C v * X).coeff 1 = v := by
  rw [coeff_add, coeff_mul_X, coeff_C_zero]
  have h : (C u).coeff 1 = 0 := by rw [coeff_C]; simp
  rw [h, zero_add]

private theorem pair_eq (u₁ v₁ u₂ v₂ : ℤ)
    (h : C u₁ + C v₁ * X = C u₂ + C v₂ * X) : u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨?_, ?_⟩
  · have := congrArg (fun q : ℤ[X] => q.coeff 0) h
    rwa [c0, c0] at this
  · have := congrArg (fun q : ℤ[X] => q.coeff 1) h
    rwa [c1, c1] at this

noncomputable def bb (n : ℕ) : ℤ := (p n %ₘ mm).coeff 1

private theorem red_shape (n : ℕ) : p n %ₘ mm = C (a n) + C (bb n) * X := by
  have h : natDegree (p n %ₘ mm) < natDegree mm :=
    natDegree_modByMonic_lt (p n) mm_monic mm_ne_one
  rw [mm_natDegree] at h
  have h3 : natDegree (p n %ₘ mm) ≤ 1 := Nat.le_of_lt_succ h
  rw [eq_X_add_C_of_natDegree_le_one h3]
  rw [show (p n %ₘ mm).coeff 1 = bb n from rfl, show (p n %ₘ mm).coeff 0 = a n from rfl]
  rw [add_comm]

private theorem p_succ (n : ℕ) :
    p (n + 1) = p n * (C 2 * X + C ((n : ℤ) + 1)) := by
  rw [show p (n + 1) = ∏ k ∈ Icc 1 (n + 1), (C 2 * X + C (k : ℤ)) from rfl]
  rw [prod_Icc_succ_top (by omega : 1 ≤ n + 1) (fun k => C 2 * X + C (k : ℤ))]
  rw [← show p n = ∏ k ∈ Icc 1 n, (C 2 * X + C (k : ℤ)) from rfl]
  congr 1

private theorem red_key (A B c : ℤ) :
    (C A + C B * X) * (C 2 * X + C c)
      = (C (c * A + 2 * B) + C (2 * A + (c + 2) * B) * X) + mm * C (2 * B) := by
  rw [mm_def]
  simp only [C_add, C_mul]
  ring

private theorem red_succ (n : ℕ) :
    p (n + 1) %ₘ mm
      = C (((n : ℤ) + 1) * a n + 2 * bb n) + C (2 * a n + ((n : ℤ) + 3) * bb n) * X := by
  have hf : (C 2 * X + C ((n : ℤ) + 1)) %ₘ mm = C 2 * X + C ((n : ℤ) + 1) := by
    rw [add_comm]
    exact (modByMonic_eq_self_iff mm_monic).mpr (deg_lt _ _)
  rw [p_succ, mul_modByMonic, hf, red_shape, red_key (a n) (bb n) ((n : ℤ) + 1),
    add_modByMonic, self_mul_modByMonic mm_monic, add_zero]
  exact (modByMonic_eq_self_iff mm_monic).mpr (deg_lt _ _)

theorem aa_succ (n : ℕ) : a (n + 1) = ((n : ℤ) + 1) * a n + 2 * bb n := by
  have h : p (n + 1) %ₘ mm = C (a (n + 1)) + C (bb (n + 1)) * X := red_shape (n + 1)
  rw [red_succ n] at h
  exact (pair_eq _ _ _ _ h.symm).1

theorem bb_succ (n : ℕ) : bb (n + 1) = 2 * a n + ((n : ℤ) + 3) * bb n := by
  have h : p (n + 1) %ₘ mm = C (a (n + 1)) + C (bb (n + 1)) * X := red_shape (n + 1)
  rw [red_succ n] at h
  exact (pair_eq _ _ _ _ h.symm).2

theorem rec_pair (k : ℕ) :
    a (k + 2) = (2 * (k : ℤ) + 5) * a (k + 1) + (4 - ((k : ℤ) + 3) * ((k : ℤ) + 1)) * a k := by
  have h1 : a (k + 2) = ((k : ℤ) + 2) * a (k + 1) + 2 * bb (k + 1) := by
    have h := aa_succ (k + 1)
    push_cast at h
    rw [show (k + 1 + 1 : ℕ) = k + 2 from rfl] at h
    exact h
  have h2 := bb_succ k
  have h3 := aa_succ k
  have h3' : 2 * bb k = a (k + 1) - ((k : ℤ) + 1) * a k := by
    push_cast at h3 ⊢
    omega
  have h4 : 2 * bb (k + 1) = 4 * a k + ((k : ℤ) + 3) * (2 * bb k) := by
    push_cast
    rw [h2]
    ring
  rw [h1, h4, h3']
  ring

theorem a_rec : ∀ n : ℕ, 2 ≤ n →
    a n + (-2 * (n : ℤ) - 1) * a (n - 1) + ((n : ℤ) ^ 2 - 5) * a (n - 2) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : (k + 2) - 1 = k + 1 := by omega
  have h2 : (k + 2) - 2 = k := by omega
  rw [h1, h2]
  push_cast
  rw [rec_pair k]
  ring

end S
end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a192941.main := by
  exact OMA.Aux.S.a_rec
```
