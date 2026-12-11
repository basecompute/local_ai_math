# 060 · $R$-recursion for the A235129

- **Problem id:** `mo-460786` · **Tier:** medium · **Source:** MathOverflow — https://mathoverflow.net/questions/460786
- **lefttosolve.com:** https://lefttosolve.com/p/mo-460786 (open at launch; first solved there 2026-11-28; reference proof 64 lines)
- **Exactly what the model saw:** [`problems/medium/060-mo-460786/`](../../../problems/medium/060-mo-460786/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

• Let $a(n)$ be A235129 i.e. an integer sequence such that its exponential generating function $A(x)$ satisfies
$$
A'(x) = 1 + A(x)\exp(A(x))
$$
The sequence begins with
$$
1, 1, 3, 12, 64, 424, 3358, 30952, 325488, 3845724, 50437624, 727094704, 11427436072, 194468970904
$$

• Also, $a(n)$ is the number of increasing trees on vertex set $[n]$ in which vertices of out-degree $r$ come in $r$ varieties for $r\geqslant 1$ or, more picturesquely, each non-leaf vertex has a favorite child.

• Let
$$
R(n, q) = R(n-1, q+1) + (q+1)\sum\limits_{j=0}^{q}\binom{q}{j}R(n-1, j), \\
R(0, q) = [q = 0]
$$
Here square bracket denotes Iverson bracket.

I conjecture that $$R(n-1,0)=a(n).$$

Here is the PARI/GP program to check it numerically:

 [code] 
Is there a way to prove it?

## Lean target

`OMA.S_mo_460786.main` in `OMAStatements.S_mo_460786`:

```lean
theorem main :
    ∀ A : PowerSeries ℚ, A.constantCoeff = 0 → PowerSeries.derivative (R := ℚ) A = rhs.subst A →
      ∀ n : ℕ, (R n 0 : ℚ) = ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) A
```

## Outcome

**Solved** on attempt 2 of 3 (113,584 output tokens, proof).

Totals over all attempts: 2 attempt(s), 314,019 output tokens, 15,505,341 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 200,435 | 257,241 | 6,899,916 | 60 | 60 | 0 |
| 2 | solved | 113,584 | 199,233 | 8,605,425 | 94 | 96 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_460786

open PowerSeries
open scoped BigOperators
open Nat Finset
open OMA.S_mo_460786

namespace OMA.Aux

noncomputable def Q : ℕ → PowerSeries ℚ := fun n => mk fun q => (R n q : ℚ) / q !

lemma coeff_Q (n q : ℕ) : coeff q (Q n) = (R n q : ℚ) / q ! :=
  coeff_mk _ _

lemma Q_zero : Q 0 = 1 := by
  ext q
  rw [coeff_Q]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · norm_num [R]
  · simp [R, hq.ne']

lemma Q_succ (n : ℕ) : Q (n + 1) = derivative ℚ (rhs * Q n) := by
  ext q
  rw [coeff_Q, coeff_derivative]
  have hR : (R (n + 1) q : ℚ) = (R n (q + 1) : ℚ)
      + (q + 1 : ℚ) * ∑ j ∈ Finset.range (q + 1), (q.choose j : ℚ) * (R n j : ℚ) := by
    have h0 : R (n + 1) q = R n (q + 1) + (q + 1) * ∑ j ∈ Finset.range (q + 1), q.choose j * R n j :=
      rfl
    rw [h0]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_succ]
  have hconv : coeff (q + 1) (rhs * Q n)
      = (R n (q + 1) : ℚ) / (q + 1) !
        + ∑ k ∈ Finset.range (q + 1), (R n k : ℚ) / k ! * (1 / (q - k) !) := by
    have h2 : rhs * Q n = Q n + X * (exp ℚ * Q n) := by
      rw [show rhs = 1 + X * exp ℚ from rfl, add_mul, one_mul, mul_assoc]
    rw [h2, map_add, coeff_Q, coeff_succ_X_mul]
    rw [add_right_inj]
    have h3 : coeff q (exp ℚ * Q n)
        = ∑ p ∈ Finset.antidiagonal q, (1 / (p.1 ! : ℚ)) * ((R n p.2 : ℚ) / p.2 !) := by
      rw [coeff_mul]
      refine Finset.sum_congr rfl (fun p _ => by rw [coeff_exp, coeff_Q]; exact rfl)
    have h4 : ∑ p ∈ Finset.antidiagonal q, (1 / (p.1 ! : ℚ)) * ((R n p.2 : ℚ) / p.2 !)
        = ∑ p ∈ Finset.antidiagonal q, (1 / (p.2 ! : ℚ)) * ((R n p.1 : ℚ) / p.1 !) :=
      (Finset.Nat.sum_antidiagonal_swap
        (n := q) (f := fun p : ℕ × ℕ => (1 / (p.1 ! : ℚ)) * ((R n p.2 : ℚ) / p.2 !))).symm
    have h5 : ∑ p ∈ Finset.antidiagonal q, (1 / (p.2 ! : ℚ)) * ((R n p.1 : ℚ) / p.1 !)
        = ∑ k ∈ Finset.range q.succ, (1 / ((q - k) ! : ℚ)) * ((R n k : ℚ) / k !) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (1 / (j ! : ℚ)) * ((R n i : ℚ) / i !)) q]
    rw [h3, h4, h5]
    refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hterm : ∀ k ∈ Finset.range (q + 1),
      (R n k : ℚ) / k ! * (1 / (q - k) !) = (q.choose k : ℚ) * (R n k : ℚ) / q ! := by
    intro k hk
    have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hc : ((q.choose k * k ! * (q - k) ! : ℕ) : ℚ) = (q ! : ℚ) :=
      congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_mul_factorial_mul_factorial hkq)
    rw [_root_.div_mul_div_comm, mul_one,
      div_eq_div_iff
        (by norm_cast; exact Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (by norm_cast; exact Nat.factorial_ne_zero _)]
    push_cast at hc ⊢
    rw [← hc]
    ring
  rw [hconv, hR]
  have hsum : (∑ k ∈ Finset.range (q + 1), (R n k : ℚ) / k ! * (1 / (q - k) !))
      = (∑ k ∈ Finset.range (q + 1), (q.choose k : ℚ) * (R n k : ℚ)) / q ! := by
    rw [Finset.sum_congr rfl hterm]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  have hfs : ((q + 1) ! : ℚ) = (q + 1 : ℚ) * q ! := by
    simp [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hsum, hfs]
  field_simp [Nat.factorial_ne_zero, Nat.cast_ne_zero]

/-- Product rule for the formal derivative. -/
lemma Dmul (x y : PowerSeries ℚ) :
    derivative ℚ (x * y) = x * derivative ℚ y + y * derivative ℚ x := by
  simpa [smul_eq_mul] using (PowerSeries.derivative ℚ).leibniz x y

/-- `(1 : ℕ).ascFactorial n = n !`. -/
lemma asc_one (n : ℕ) : (1 : ℕ).ascFactorial n = n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, Nat.factorial_succ, ih]
    ring

/-- Substituting a series with zero constant term leaves the constant term unchanged. -/
lemma coeff_zero_subst (A : PowerSeries ℚ) (hA : constantCoeff A = 0) (g : PowerSeries ℚ) :
    coeff 0 (g.subst A) = coeff 0 g := by
  have ha : HasSubst A := HasSubst.of_constantCoeff_zero' hA
  have hA0 : coeff 0 A = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hA
  have hz : ∀ h : PowerSeries ℚ, coeff 0 (A * h) = 0 := by
    intro h
    rw [coeff_mul]
    simp [hA0]
  have hg : g = (X * mk fun p => coeff (p + 1) g) + C (constantCoeff g) :=
    eq_X_mul_shift_add_const g
  conv_lhs => rw [hg, subst_add ha, subst_mul ha, subst_X ha, subst_C]
  have h9 : coeff 0 (MvPowerSeries.C (constantCoeff g)) = coeff 0 g := by
    show MvPowerSeries.coeff (Finsupp.single () 0) (MvPowerSeries.C (constantCoeff g)) = coeff 0 g
    rw [Finsupp.single_zero, MvPowerSeries.coeff_zero_C, coeff_zero_eq_constantCoeff_apply]
  rw [map_add, hz, zero_add, h9]

lemma coeff_rhs_zero : coeff 0 rhs = (1 : ℚ) := by
  have h : coeff 0 (X * exp ℚ) = 0 := coeff_zero_X_mul (exp ℚ)
  show coeff 0 (1 + X * exp ℚ) = 1
  rw [map_add, h]
  simp [coeff_one]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_460786.main := by
  intro A hA hD n
  have ha : HasSubst A := HasSubst.of_constantCoeff_zero' hA
  have h1 : derivative ℚ (rhs.subst A) = (derivative ℚ rhs).subst A * rhs.subst A := by
    rw [derivative_subst ha, hD]
  have hs1 : (1 : PowerSeries ℚ).subst A = 1 := by
    rw [← coe_substAlgHom ha]
    exact map_one _
  have h2 : ∀ k : ℕ,
      (derivative ℚ)^[k] (derivative ℚ A) = derivative ℚ A * (OMA.Aux.Q k).subst A := by
    intro k
    induction k with
    | zero =>
      rw [Function.iterate_zero_apply, OMA.Aux.Q_zero, hs1, mul_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, OMA.Aux.Dmul, hD, h1, derivative_subst ha, hD,
        show (OMA.Aux.Q (k + 1)).subst A = (rhs.subst A) * (derivative ℚ (OMA.Aux.Q k)).subst A
            + (OMA.Aux.Q k).subst A * (derivative ℚ rhs).subst A from by
          rw [OMA.Aux.Q_succ, OMA.Aux.Dmul, subst_add ha, subst_mul ha, subst_mul ha]]
      ring
  have h3 : coeff 0 (derivative ℚ A) = (1 : ℚ) := by
    rw [hD, OMA.Aux.coeff_zero_subst A hA, OMA.Aux.coeff_rhs_zero]
  have h4 : coeff 0 ((OMA.Aux.Q n).subst A) = (R n 0 : ℚ) := by
    rw [OMA.Aux.coeff_zero_subst A hA, OMA.Aux.coeff_Q]
    simp
  have h5 : (R n 0 : ℚ) = coeff 0 ((derivative ℚ)^[n] (derivative ℚ A)) := by
    have hc : ∀ x y : PowerSeries ℚ, coeff 0 (x * y) = coeff 0 x * coeff 0 y := by
      intro x y
      simpa using (PowerSeries.constantCoeff (R := ℚ)).map_mul x y
    rw [h2, hc, h3, h4, one_mul]
  have h6 : coeff 0 ((derivative ℚ)^[n] (derivative ℚ A))
      = (n ! : ℚ) * coeff n (derivative ℚ A) := by
    rw [coeff_iterate_derivative]
    simp [OMA.Aux.asc_one]
  have h7 : (n ! : ℚ) * coeff n (derivative ℚ A) = ((n + 1) ! : ℚ) * coeff (n + 1) A := by
    rw [coeff_derivative, Nat.factorial_succ]
    push_cast
    ring
  rw [h5, h6, h7]
```
