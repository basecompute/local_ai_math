# 064 · A345651: Fourth column of A008296.

- **Problem id:** `oeis-a345651` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A345651
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a345651 (open at launch; first solved there 2026-11-28; reference proof 69 lines)
- **Exactly what the model saw:** [`problems/medium/064-oeis-a345651/`](../../../problems/medium/064-oeis-a345651/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: D-finite with recurrence a(n) +2*(2*n-13)*a(n-1) +(6*n^2-84*n+295)*a(n-2) +(2*n-15)*(2*n^2-30*n+113)*a(n-3) +(n-8)^4*a(n-4)=0.

## Lean target

`OMA.S_oeis_a345651.main` in `OMAStatements.S_oeis_a345651`:

```lean
theorem main : ∀ n : ℕ, 9 ≤ n →
    a n + 2 * (2 * n - 13 : ℚ) * a (n - 1) + (6 * n ^ 2 - 84 * n + 295 : ℚ) * a (n - 2) +
      (2 * n - 15 : ℚ) * (2 * n ^ 2 - 30 * n + 113 : ℚ) * a (n - 3) +
      ((n : ℚ) - 8) ^ 4 * a (n - 4) = 0
```

## Outcome

**Solved** on attempt 1 of 3 (136,877 output tokens, proof).

Totals over all attempts: 1 attempt(s), 136,877 output tokens, 6,896,573 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 136,877 | 214,032 | 6,896,573 | 82 | 83 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a345651

namespace OMA.Aux

open PowerSeries

noncomputable section

/-! ## Part 1: power series preliminaries -/

theorem coeff_X_mul (n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  cases n with
  | zero => simpa using PowerSeries.coeff_zero_X_mul (f := f)
  | succ n => simpa using PowerSeries.coeff_succ_X_mul (n := n) (φ := f)

theorem natCast_eq_C (n : ℕ) : (n : ℚ⟦X⟧) = C (n : ℚ) := by norm_cast

theorem coeff_natCast_mul (n : ℕ) (k : ℕ) (G : ℚ⟦X⟧) :
    coeff n ((k : ℚ⟦X⟧) * G) = (k : ℚ) * coeff n G := by
  rw [show (k : ℚ⟦X⟧) * G = C (k : ℚ) * G from congrArg (· * G) (natCast_eq_C k)]
  exact coeff_C_mul n G (k : ℚ)

theorem coeff_four_mul (n : ℕ) (G : ℚ⟦X⟧) : coeff n (4 * G) = (4 : ℚ) * coeff n G := by
  refine (congrArg (fun c : ℚ⟦X⟧ => coeff n (c * G)) (natCast_eq_C 4)).trans ?_
  exact coeff_C_mul n G (4 : ℚ)

theorem deriv_natCast (n : ℕ) : d⁄dX ℚ (n : ℚ⟦X⟧) = 0 := by
  rw [natCast_eq_C]; exact PowerSeries.derivative_C

theorem log_deriv : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ (log ℚ) = 1 := by
  have h : d⁄dX ℚ (log ℚ) = mk fun n => (-1 : ℚ) ^ n := by
    simpa using PowerSeries.deriv_log (A := ℚ)
  rw [h]
  ext n
  rw [add_mul, one_mul, map_add, coeff_mk, coeff_X_mul, coeff_one]
  rcases n with _ | k
  · simp
  · have pw : ((-1 : ℚ) ^ (k + 1)) = -(-1 : ℚ) ^ k := by rw [pow_succ]; ring
    rw [if_neg (Nat.succ_ne_zero k), show (k + 1) - 1 = k by omega, coeff_mk, pw,
      if_neg (Nat.succ_ne_zero k)]
    abel

theorem deriv_t : d⁄dX ℚ (1 + X : ℚ⟦X⟧) = 1 := by
  rw [(d⁄dX ℚ).map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add]

theorem deriv_t4 : d⁄dX ℚ ((1 + X : ℚ⟦X⟧) ^ 4) = (4 : ℚ⟦X⟧) * (1 + X) ^ 3 := by
  rw [derivative_pow, deriv_t, show (4 - 1 : ℕ) = 3 by rfl, mul_one]
  rfl

/-- The operator `G ↦ (1+X) G' - 4G`. -/
def Δ (G : ℚ⟦X⟧) : ℚ⟦X⟧ := (1 + X) * d⁄dX ℚ G - 4 * G

theorem delta_t4 (H : ℚ⟦X⟧) :
    Δ ((1 + X : ℚ⟦X⟧) ^ 4 * H) = (1 + X : ℚ⟦X⟧) ^ 4 * ((1 + X) * d⁄dX ℚ H) := by
  unfold Δ
  rw [(d⁄dX ℚ).leibniz, deriv_t4]
  have h1 : ((1 + X : ℚ⟦X⟧) ^ 4) • d⁄dX ℚ H = (1 + X) ^ 4 * d⁄dX ℚ H := rfl
  have h2 : (H : ℚ⟦X⟧) • (4 * (1 + X) ^ 3) = H * (4 * (1 + X) ^ 3) := rfl
  rw [h1, h2]
  ring

theorem t_deriv_pow_log (n : ℕ) :
    (1 + X : ℚ⟦X⟧) * d⁄dX ℚ ((log ℚ) ^ n) = (n : ℚ⟦X⟧) * (log ℚ) ^ (n - 1) := by
  rw [derivative_pow]
  have key : ∀ (c y z : ℚ⟦X⟧), (1 + X) * (c * y * z) = c * (y * ((1 + X) * z)) := by
    intro c y z; ring
  rw [key (n : ℚ⟦X⟧) ((log ℚ) ^ (n - 1)) (d⁄dX ℚ (log ℚ)), log_deriv, mul_one]

theorem t_deriv_mul_const (c : ℚ⟦X⟧) (hc : d⁄dX ℚ c = 0) (G : ℚ⟦X⟧) :
    (1 + X : ℚ⟦X⟧) * d⁄dX ℚ (c * G) = c * ((1 + X) * d⁄dX ℚ G) := by
  rw [(d⁄dX ℚ).leibniz, hc]
  have h1 : (c : ℚ⟦X⟧) • d⁄dX ℚ G = c * d⁄dX ℚ G := rfl
  rw [h1, smul_zero, add_zero]
  ring

/-! ## Part 2: `(d/dX·(1+X) - 4)^4 egf = 24 (1+X)^4` -/

theorem egf_eq : OMA.S_oeis_a345651.egf = (1 + X : ℚ⟦X⟧) ^ 4 * (log ℚ) ^ 4 := by
  unfold OMA.S_oeis_a345651.egf
  rw [mul_pow]

theorem delta_egf1 : Δ OMA.S_oeis_a345651.egf = (1 + X : ℚ⟦X⟧) ^ 4 * ((4 : ℚ⟦X⟧) * (log ℚ) ^ 3) := by
  rw [egf_eq, delta_t4, t_deriv_pow_log]
  rfl

theorem delta_egf2 :
    Δ (Δ OMA.S_oeis_a345651.egf) = (1 + X : ℚ⟦X⟧) ^ 4 * ((12 : ℚ⟦X⟧) * (log ℚ) ^ 2) := by
  have key : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ ((4 : ℚ⟦X⟧) * (log ℚ) ^ 3) =
      (12 : ℚ⟦X⟧) * (log ℚ) ^ 2 := by
    rw [t_deriv_mul_const (4 : ℚ⟦X⟧) (deriv_natCast 4), t_deriv_pow_log 3]
    ring
  rw [delta_egf1, delta_t4]
  congr 1

theorem delta_egf3 :
    Δ (Δ (Δ OMA.S_oeis_a345651.egf)) = (1 + X : ℚ⟦X⟧) ^ 4 * ((24 : ℚ⟦X⟧) * log ℚ) := by
  have key : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ ((12 : ℚ⟦X⟧) * (log ℚ) ^ 2) =
      (24 : ℚ⟦X⟧) * log ℚ := by
    rw [t_deriv_mul_const (12 : ℚ⟦X⟧) (deriv_natCast 12), t_deriv_pow_log 2]
    ring
  rw [delta_egf2, delta_t4]
  congr 1

theorem delta_egf4 :
    Δ (Δ (Δ (Δ OMA.S_oeis_a345651.egf))) = (24 : ℚ⟦X⟧) * (1 + X) ^ 4 := by
  have key : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ ((24 : ℚ⟦X⟧) * log ℚ) = (24 : ℚ⟦X⟧) := by
    rw [t_deriv_mul_const (24 : ℚ⟦X⟧) (deriv_natCast 24),
      show (log ℚ) = (log ℚ) ^ 1 from (pow_one _).symm, t_deriv_pow_log 1]
    ring
  rw [delta_egf3, delta_t4, key]
  ring

/-! ## Part 3: the coefficient form of `Δ` -/

theorem coeff_delta (n : ℕ) (G : ℚ⟦X⟧) :
    coeff n (Δ G) = (n + 1 : ℚ) * coeff (n + 1) G + ((n : ℚ) - 4) * coeff n G := by
  unfold Δ
  rw [add_mul, one_mul, map_sub, map_add, coeff_derivative, coeff_X_mul, coeff_four_mul n G]
  rcases n with _ | k
  · rw [if_pos (by trivial : (0 : ℕ) = 0), sub_eq_add_neg]
    ring
  · rw [if_neg (Nat.succ_ne_zero k), show (k + 1) - 1 = k by omega, coeff_derivative,
      Nat.cast_add, Nat.cast_one]
    ring

theorem coeff_24t4 (m : ℕ) (hm : 5 ≤ m) : coeff m ((24 : ℚ⟦X⟧) * (1 + X) ^ 4) = 0 := by
  have hc : ((Polynomial.C (24 : ℚ) * (1 + Polynomial.X) ^ 4 : Polynomial ℚ) : ℚ⟦X⟧) =
      PowerSeries.C (24 : ℚ) * (1 + PowerSeries.X) ^ 4 := by
    simp [Polynomial.coe_C, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_mul,
      Polynomial.coe_pow]
  have h1 : (24 : ℚ⟦X⟧) * (1 + X) ^ 4 =
      ((Polynomial.C (24 : ℚ) * (1 + Polynomial.X) ^ 4 : Polynomial ℚ) : ℚ⟦X⟧) := by
    rw [show (24 : ℚ⟦X⟧) = PowerSeries.C (24 : ℚ) from natCast_eq_C 24, ← hc]
  have hX : ((1 + Polynomial.X : Polynomial ℚ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le (1 : Polynomial ℚ) Polynomial.X).trans
      (by simp [Polynomial.natDegree_one, Polynomial.natDegree_X])
  have hpow : ((1 + Polynomial.X : Polynomial ℚ) ^ 4).natDegree ≤ 4 :=
    Polynomial.natDegree_pow_le.trans (by
      calc 4 * ((1 + Polynomial.X : Polynomial ℚ)).natDegree ≤ 4 * 1 := by gcongr
        _ ≤ 4 := by norm_num)
  have hdeg : (Polynomial.C (24 : ℚ) * (1 + Polynomial.X) ^ 4 : Polynomial ℚ).natDegree ≤ 4 :=
    Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C (24 : ℚ)]
      omega)
  rw [h1, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-! ## Part 4: the auxiliary operators on sequences -/

/-- `Phi u j = 24 * u j / j !`: for `u = a` this is the `j`-th coefficient of `egf`. -/
noncomputable def Phi (u : ℕ → ℚ) : ℕ → ℚ := fun j => 24 * u j / (j.factorial : ℚ)

/-- `Sh u j = u (j+1) + (j-4) * u j`. -/
noncomputable def Sh (u : ℕ → ℚ) : ℕ → ℚ := fun j => u (j + 1) + ((j : ℚ) - 4) * u j

/-- `Tf v j = (j+1) * v (j+1) + (j-4) * v j`, the coefficient form of `Δ`. -/
noncomputable def Tf (v : ℕ → ℚ) : ℕ → ℚ :=
  fun j => ((j + 1 : ℕ) : ℚ) * v (j + 1) + ((j : ℚ) - 4) * v j

/-- `Psi G` is the coefficient sequence of `G`. -/
def Psi (G : ℚ⟦X⟧) : ℕ → ℚ := fun n => coeff n G

theorem fact_cast (j : ℕ) : (((j + 1 : ℕ).factorial : ℚ)) = (j.factorial : ℚ) * ((j : ℚ) + 1) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  ring

theorem Tf_Phi (u : ℕ → ℚ) : Tf (Phi u) = Phi (Sh u) := by
  funext j
  unfold Tf Phi Sh
  rw [Nat.cast_add, Nat.cast_one, fact_cast j]
  field_simp

theorem coeff_a (k : ℕ) : coeff k OMA.S_oeis_a345651.egf = Phi OMA.S_oeis_a345651.a k := by
  unfold Phi
  have h : OMA.S_oeis_a345651.a k = (k.factorial : ℚ) / 24 * coeff k OMA.S_oeis_a345651.egf := by
    show (k.factorial : ℚ) / (Nat.factorial 4 : ℚ) * coeff k OMA.S_oeis_a345651.egf = _
    rw [show (Nat.factorial 4 : ℚ) = (24 : ℚ) by norm_num]
  rw [h]
  field_simp

theorem Psi_egf : Psi OMA.S_oeis_a345651.egf = Phi OMA.S_oeis_a345651.a :=
  funext coeff_a

theorem Psi_delta (G : ℚ⟦X⟧) : Psi (Δ G) = Tf (Psi G) := by
  refine funext (fun k => ?_)
  calc Psi (Δ G) k = coeff k (Δ G) := rfl
    _ = ((k : ℚ) + 1) * coeff (k + 1) G + ((k : ℚ) - 4) * coeff k G := coeff_delta k G
    _ = ((k + 1 : ℕ) : ℚ) * coeff (k + 1) G + ((k : ℚ) - 4) * coeff k G := by
        rw [Nat.cast_add, Nat.cast_one]
    _ = Tf (Psi G) k := rfl

/-! ## Part 5: the recurrence satisfied by `a` -/

theorem Psi_delta4 :
    Psi (Δ (Δ (Δ (Δ OMA.S_oeis_a345651.egf)))) =
      Phi (Sh (Sh (Sh (Sh OMA.S_oeis_a345651.a)))) := by
  rw [Psi_delta, Psi_delta, Psi_delta, Psi_delta, Psi_egf, Tf_Phi, Tf_Phi, Tf_Phi, Tf_Phi]

theorem vanish (m : ℕ) (hm : 5 ≤ m) :
    Sh (Sh (Sh (Sh OMA.S_oeis_a345651.a))) m = 0 := by
  have h1 : Phi (Sh (Sh (Sh (Sh OMA.S_oeis_a345651.a)))) m =
      coeff m (Δ (Δ (Δ (Δ OMA.S_oeis_a345651.egf)))) :=
    show Phi (Sh (Sh (Sh (Sh OMA.S_oeis_a345651.a)))) m =
        Psi (Δ (Δ (Δ (Δ OMA.S_oeis_a345651.egf)))) m from (congrFun Psi_delta4 m).symm
  rw [delta_egf4, coeff_24t4 m hm] at h1
  unfold Phi at h1
  have hmz : (m.factorial : ℚ) ≠ 0 := by positivity
  apply_fun (fun x : ℚ => x * (m.factorial : ℚ)) at h1
  simp only [div_mul_cancel₀ _ hmz, zero_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by norm_num : (24 : ℚ) ≠ 0)

/-! ## Part 6: expanding the fourth iterate of `Sh` -/

theorem sh4 (u : ℕ → ℚ) (m : ℕ) :
    Sh (Sh (Sh (Sh u))) m =
      u (m + 4) + (4 * (m : ℚ) - 10) * u (m + 3) +
          (6 * (m : ℚ) ^ 2 - 36 * (m : ℚ) + 55) * u (m + 2) +
            (4 * (m : ℚ) ^ 3 - 42 * (m : ℚ) ^ 2 + 148 * (m : ℚ) - 175) * u (m + 1) +
              ((m : ℚ) - 4) ^ 4 * u m := by
  unfold Sh
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show (m + 1 + 1 + 1 + 1 : ℕ) = m + 4 by omega,
    show (m + 1 + 1 + 1 : ℕ) = m + 3 by omega,
    show (m + 1 + 1 : ℕ) = m + 2 by omega]
  ring

end

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a345651.main := by
  intro n hn
  have hm : 5 ≤ n - 4 := by omega
  have h4 : (n - 4) + 4 = n := by omega
  have h3 : (n - 4) + 3 = n - 1 := by omega
  have h2 : (n - 4) + 2 = n - 2 := by omega
  have h1 : (n - 4) + 1 = n - 3 := by omega
  have hnc : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := Nat.cast_sub (by omega : 4 ≤ n)
  have heq :
      OMA.Aux.Sh (OMA.Aux.Sh (OMA.Aux.Sh (OMA.Aux.Sh OMA.S_oeis_a345651.a))) (n - 4) =
        OMA.S_oeis_a345651.a n + 2 * (2 * n - 13 : ℚ) * OMA.S_oeis_a345651.a (n - 1) +
            (6 * n ^ 2 - 84 * n + 295 : ℚ) * OMA.S_oeis_a345651.a (n - 2) +
              (2 * n - 15 : ℚ) * (2 * n ^ 2 - 30 * n + 113 : ℚ) *
                  OMA.S_oeis_a345651.a (n - 3) +
                ((n : ℚ) - 8) ^ 4 * OMA.S_oeis_a345651.a (n - 4) := by
    rw [OMA.Aux.sh4, h4, h3, h2, h1, hnc]
    ring
  rw [← heq, OMA.Aux.vanish (n - 4) hm]
```
