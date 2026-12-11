# 070 · Divisibility of the derivatives of a polynomial

- **Problem id:** `mo-335694` · **Tier:** hard · **Source:** MathOverflow — https://mathoverflow.net/questions/335694
- **lefttosolve.com:** https://lefttosolve.com/p/mo-335694 (open at launch; first solved there 2026-11-28; reference proof 175 lines)
- **Exactly what the model saw:** [`problems/hard/070-mo-335694/`](../../../problems/hard/070-mo-335694/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

(Related to MO Problem 9924.)

Suppose that $f$ is a polynomial of degree $d>0$ over a field of zero characteristic.

It is not difficult to see that if $Q$ is yet another, non-constant polynomial, such that the formal derivatives $(Qf)^{(k)}$ are divisible by $f$ for all $1\le k\le\deg Q$, then $f(x)=Cx^d$, up to a linear change of the variable. Notice also that $(Qf)^{(k)}$ cannot be divisible by $f$ for $k=\deg Q+1$.

Since there are no polynomials $f$ other than $f(x)=Cx^d$ such that $(Qf)^{(k)}$ are divisible by $f$, we relax the divisibility requirement, as follows. Suppose we are given a polynomial $f$ of degree $d>0$ and an integer $2\le m\le d/2$, and we want to find a non-constant polynomial $Q$ such that

 $$ (Qf)^{(k)} = P_kf+R_k,\quad 1\le k\le\deg Q \tag{$\ast$} $$
with $\deg R_k<m$; that is, the derivatives $(Qf)^{(k)}$ are divisible by $f$ up to terms of degree smaller than $m$, for all $1\le k\le\deg Q$.

As an example, consider the polynomial $f(x)=x^d+r(x)$, where $e:=\deg r<m$. Letting $Q(x):=x^q$ with $q\le m-e$, for each $k\in[1,q]$ we have
 $$ (Qf)^{(k)} = C x^{q-k} f(x) - C x^{q-k}r(x) + (x^qr(x))^{(k)} = C x^{q-k} f(x) + R_k, $$
where $\deg R_k\le …

## Lean target

`OMA.S_mo_335694.main` in `OMAStatements.S_mo_335694`:

```lean
theorem main : ∀ (f : K[X]) (m : ℕ), 2 ≤ m → 2*m ≤ f.natDegree →
    ((∃ Q : K[X], 0 < Q.natDegree ∧ ∀ k : ℕ, 1 ≤ k → k ≤ Q.natDegree →
      ∃ P R : K[X], (derivative^[k]) (Q*f) = P*f+R ∧ R.natDegree < m) ↔
    ∃ (a c : K) (r : K[X]), c ≠ 0 ∧ r.natDegree < m ∧
      f = C c * (X - C a) ^ f.natDegree + r)
```

## Outcome

**Solved** on attempt 1 of 3 (170,815 output tokens, proof).

Totals over all attempts: 1 attempt(s), 228,855 output tokens, 10,933,137 total tokens, plus 1 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| – | infra_error | 58,040 | 48,603 | 545,262 | 20 | 18 | 0 |
| 1 | solved | 170,815 | 248,932 | 10,387,875 | 84 | 84 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_335694
import Mathlib

namespace OMA.Aux
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Iterated derivatives drop the degree by exactly `k`, in characteristic zero. -/
lemma natDegree_iterate_deriv (p : K[X]) : ∀ k, k ≤ p.natDegree →
    (derivative^[k] p).natDegree = p.natDegree - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', natDegree_derivative, ih (by omega)]
    omega

lemma coeff_X_mul_deriv (p : K[X]) (i : ℕ) (hi : 1 ≤ i) :
    (X * p.derivative).coeff i = (i : K) * p.coeff i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [coeff_X_mul, coeff_derivative]
  simp [Nat.cast_add, Nat.cast_one]
  ring

lemma coeff_X_add_C_mul_derivative (w : K) (p : K[X]) (n : ℕ) :
    ((X + C w) * p.derivative).coeff n =
      (n : K) * p.coeff n + w * ((n : K) + 1) * p.coeff (n + 1) := by
  rw [add_mul, coeff_add, coeff_C_mul]
  rcases n with _ | m
  · rw [coeff_X_mul_zero, Nat.cast_zero]
    rw [coeff_derivative]
    simp
  · rw [coeff_X_mul]
    simp only [coeff_derivative, Nat.cast_add, Nat.cast_one, add_mul]
    ring

lemma coeff_natDegree_ne_zero (p : K[X]) (n : ℕ) (h : p.natDegree = n) (hp : p ≠ 0) :
    p.coeff n ≠ 0 := by
  rw [← h, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hp

/-- If `G = C b * f + (C b * X + C v) * f' - C mu * f` has small degree, then `f` satisfies the
`(X + C w) * f' - d • f` bound. -/
lemma exists_deriv_bound (f : K[X]) (m d : ℕ) (b v mu : K) (G : K[X])
    (hb : b ≠ 0) (hd0 : f.natDegree = d) (hm1 : 1 ≤ m) (hdm : m ≤ d) (hd1 : 1 ≤ d)
    (hG : G.natDegree < m)
    (hGeq : G = C b * f + (C b * X + C v) * f.derivative - C mu * f) :
    ∃ w : K, ((X + C w) * f.derivative - C (d : K) * f).natDegree < m := by
  classical
  have hf : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd0
    omega
  have hc : f.coeff d ≠ 0 := coeff_natDegree_ne_zero f d hd0 hf
  have hcf : f.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hd0]; omega)
  have h5 (b v : K) (f : K[X]) : (C b * X + C v) * f.derivative
      = C b * (X * f.derivative) + C v * f.derivative := by
    rw [add_mul, ← mul_assoc]
  have hGc : ∀ i : ℕ, 1 ≤ i → G.coeff i
      = b * ((i : K) * f.coeff i) + v * (((i : K) + 1) * f.coeff (i + 1))
        + (b - mu) * f.coeff i := by
    intro i hi
    rw [hGeq, h5 b v f]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_deriv f i hi, coeff_derivative]
    ring
  have hmu : mu = b * (1 + (d : K)) := by
    have h0 : G.coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hGc d hd1, hcf] at h0
    simp only [mul_zero, add_zero] at h0
    rw [← mul_assoc b, ← add_mul, mul_eq_zero] at h0
    cases h0 with
    | inr h2 => exact absurd h2 hc
    | inl h2 =>
      have h3 : b * (d : K) + b = mu := by linear_combination h2
      rw [← h3]
      ring
  set w := b⁻¹ * v with hw0
  have h2 : ∀ i : ℕ, 1 ≤ i → G.coeff i
      = b * ((X + C w) * f.derivative - C (d : K) * f).coeff i := by
    intro i hi
    rw [hGc i hi, hmu, hw0, coeff_sub, coeff_C_mul, coeff_X_add_C_mul_derivative]
    field_simp [hb]
    ring
  refine ⟨w, ?_⟩
  refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_) (by omega)
  have hGN : G.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h3 := h2 N (by omega)
  rw [hGN] at h3
  exact (mul_eq_zero.mp h3.symm).resolve_left hb

/-- Core shape lemma. -/
lemma shape_of_deriv_lt (f : K[X]) (m : ℕ) (w : K) (hm : 1 ≤ m) (hd : 1 ≤ f.natDegree)
    (hw : ((X + C w) * f.derivative - C (f.natDegree : K) * f).natDegree < m) :
    ∃ (a c : K) (r : K[X]), c ≠ 0 ∧ r.natDegree < m ∧
      f = C c * (X - C a) ^ f.natDegree + r := by
  classical
  set d := f.natDegree with hd0
  have hf : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd0
    omega
  have hc : f.coeff d ≠ 0 := by rw [hd0, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hf
  have hnp : ((X + C w) ^ d).natDegree = d := by
    rw [natDegree_pow, natDegree_X_add_C, Nat.mul_one]
  have hmon : ((X + C w) ^ d).Monic := (monic_X_add_C w).pow d
  set g := f - C (f.coeff d) * (X + C w) ^ d with hg0
  have hgd : g.natDegree ≤ d - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    have hdN : d ≤ N := by omega
    rw [hg0, coeff_sub, coeff_C_mul]
    rcases Nat.eq_or_lt_of_le hdN with h2 | h2
    · subst h2
      have hc2 : ((X + C w) ^ d).coeff d = 1 := by
        have h3 := coeff_natDegree (p := (X + C w) ^ d)
        rw [hnp] at h3
        rwa [hmon.leadingCoeff] at h3
      rw [hc2, mul_one, sub_self]
    · have h1 : f.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (by omega : d < N)
      have h3 : ((X + C w) ^ d).coeff N = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega : ((X + C w) ^ d).natDegree < N)
      rw [h1, h3]
      simp
  have hf2 : f = g + C (f.coeff d) * (X + C w) ^ d := by rw [hg0, sub_add_cancel]
  have hh : (X + C w) * (C (f.coeff d) * (X + C w) ^ d).derivative
      - C (d : K) * (C (f.coeff d) * (X + C w) ^ d) = 0 := by
    have hpds : (X + C w) ^ d = (X + C w) ^ (d - 1) * (X + C w) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have he : (X + C w) * (C (f.coeff d) * (X + C w) ^ d).derivative
        = C (d : K) * (C (f.coeff d) * (X + C w) ^ d) := by
      rw [derivative_C_mul, derivative_X_add_C_pow, hpds]
      ring
    rw [he, sub_self]
  have hgu : (X + C w) * g.derivative - C (d : K) * g
      = (X + C w) * f.derivative - C (d : K) * f := by
    have h1 : g.derivative = f.derivative - (C (f.coeff d) * (X + C w) ^ d).derivative := by
      rw [hg0, derivative_sub]
    calc (X + C w) * g.derivative - C (d : K) * g
        = (X + C w) * (f.derivative - (C (f.coeff d) * (X + C w) ^ d).derivative)
            - C (d : K) * (f - C (f.coeff d) * (X + C w) ^ d) := by rw [h1, hg0]
      _ = ((X + C w) * f.derivative - C (d : K) * f)
            - ((X + C w) * (C (f.coeff d) * (X + C w) ^ d).derivative
              - C (d : K) * (C (f.coeff d) * (X + C w) ^ d)) := by ring
      _ = (X + C w) * f.derivative - C (d : K) * f := by rw [hh, sub_zero]
  have hgm : g.natDegree < m := by
    by_contra hlt
    set e := g.natDegree with he0
    have hme : m ≤ e := by omega
    have hde : e < d := by
      have : g.natDegree ≤ d - 1 := hgd
      omega
    have hg1 : g ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at he0
      omega
    have hge : g.coeff e ≠ 0 := by
      show g.coeff g.natDegree ≠ 0
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hg1
    have h2 : ((X + C w) * g.derivative).coeff e =
        (e : K) * g.coeff e + w * ((e : K) + 1) * g.coeff (e + 1) :=
      coeff_X_add_C_mul_derivative w g e
    have h1 : g.coeff (e + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega : e < e + 1)
    have hce : ((X + C w) * g.derivative - C (d : K) * g).coeff e ≠ 0 := by
      rw [coeff_sub, coeff_C_mul, h2, h1]
      simp only [mul_zero, add_zero]
      rw [← sub_mul]
      apply mul_ne_zero
      · rw [sub_ne_zero]
        exact_mod_cast ne_of_lt hde
      · exact hge
    rw [hgu] at hce
    have hle : e ≤ ((X + C w) * f.derivative - C (d : K) * f).natDegree :=
      le_natDegree_of_ne_zero hce
    omega
  refine ⟨-w, f.coeff d, g, hc, hgm, ?_⟩
  have hx : X - C (-w) = X + C w := by rw [sub_eq_add_neg, ← map_neg, neg_neg]
  rw [hx]
  exact hf2.trans (add_comm _ _)

lemma exists_linear (p : K[X]) (h1 : p.natDegree = 1) :
    ∃ b v : K, b ≠ 0 ∧ p = C b * X + C v ∧ p.derivative = C b := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at h1
    omega
  refine ⟨p.coeff 1, p.coeff 0, coeff_natDegree_ne_zero p 1 h1 hp0,
    eq_X_add_C_of_natDegree_le_one (by omega), ?_⟩
  apply Polynomial.ext_iff.mpr
  intro n
  rw [coeff_derivative, coeff_C]
  rcases n with _ | m
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 2)]
    simp

lemma eq_C_of_nd0 {p : K[X]} (h : p.natDegree = 0) : p = C (p.coeff 0) :=
  eq_C_of_natDegree_eq_zero h

lemma deriv_bound (f Q : K[X]) (m : ℕ) (hm : 2 ≤ m) (hd : 2 * m ≤ f.natDegree)
    (hQ : 0 < Q.natDegree)
    (hcond : ∀ k : ℕ, 1 ≤ k → k ≤ Q.natDegree →
      ∃ P R : K[X], (derivative^[k]) (Q * f) = P * f + R ∧ R.natDegree < m) :
    ∃ w : K, ((X + C w) * f.derivative - C (f.natDegree : K) * f).natDegree < m := by
  classical
  set d := f.natDegree with hd0
  set n := Q.natDegree with hn0
  have hf : f ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd0
    omega
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hn0
    omega
  have hk : 1 ≤ n := by rw [hn0]; exact hQ
  have hmd : m ≤ d := by omega
  have hnd : (Q * f).natDegree = n + d := natDegree_mul hQ0 hf
  have hdeg : ∀ k : ℕ, k ≤ n → (derivative^[k] (Q * f)).natDegree = n + d - k := by
    intro k hkn
    have h1 := natDegree_iterate_deriv (Q * f) k (by rw [hnd]; omega)
    rw [hnd] at h1
    exact h1
  have key : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ P R : K[X], (derivative^[k] (Q * f)) = P * f + R ∧
      R.natDegree < m ∧ P ≠ 0 ∧ P.natDegree = n - k := by
    intro k hk1 hkn
    obtain ⟨P, R, hPR, hR⟩ := hcond k hk1 (show k ≤ Q.natDegree from by rwa [← hn0])
    have hPne : P ≠ 0 := by
      by_contra hP
      rw [hP, zero_mul, zero_add] at hPR
      have hdg := hdeg k hkn
      rw [hPR] at hdg
      omega
    have h1 : (P * f).natDegree = P.natDegree + d := natDegree_mul hPne hf
    have h2 : R.natDegree < (P * f).natDegree := by rw [h1]; omega
    have hdg := hdeg k hkn
    rw [hPR, natDegree_add_eq_left_of_natDegree_lt h2] at hdg
    exact ⟨P, R, hPR, hR, hPne, by omega⟩
  rcases Nat.eq_or_lt_of_le hk with hn | hn
  · -- the case `n = 1`
    obtain ⟨P, R, hPR, hR, hPne, hPnd⟩ := key 1 (by omega) (by omega)
    obtain ⟨b, v, hb, hQb, hQd⟩ := exists_linear Q (by rw [← hn0]; omega)
    obtain ⟨mu, hP0⟩ : ∃ mu : K, P = C mu := ⟨P.coeff 0, eq_C_of_nd0 (by omega)⟩
    have h1d : (derivative^[1] (Q * f)) = derivative (Q * f) := by
      simp [Function.iterate_succ_apply']
    have h4 : P * f + R = derivative (Q * f) := by rw [← hPR, h1d]
    have h5 : R = derivative (Q * f) - P * f := by rw [← h4, add_sub_cancel_left]
    have h3 : R = C b * f + (C b * X + C v) * f.derivative - C mu * f := by
      rw [h5, derivative_mul, hQd, hQb, hP0]
    obtain ⟨w, hw⟩ := exists_deriv_bound f m d b v mu R hb hd0
      (by omega) (by omega) (by omega) hR h3
    exact ⟨w, hw⟩
  · -- the case `n ≥ 2`
    obtain ⟨P1, R1, h1, hR1, hP1ne, hP1nd⟩ := key (n - 1) (by omega) (by omega)
    obtain ⟨P2, R2, h2, hR2, hP2ne, hP2nd⟩ := key n (by omega) (by omega)
    obtain ⟨b, v, hb, hP1, hP1d⟩ := exists_linear P1 (by omega)
    obtain ⟨mu2, hP2⟩ : ∃ mu2 : K, P2 = C mu2 := ⟨P2.coeff 0, eq_C_of_nd0 (by omega)⟩
    have h5 : derivative^[n] (Q * f) = derivative (derivative^[n - 1] (Q * f)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, Function.iterate_succ_apply']
    have h6 : (derivative^[n] (Q * f)) = P1.derivative * f + P1 * f.derivative + R1.derivative := by
      rw [h5, h1, derivative_add, derivative_mul]
    have h7 : P2 * f + R2 = P1.derivative * f + P1 * f.derivative + R1.derivative := by
      rw [← h2, h6]
    have h8 : P2 * f + (R2 - R1.derivative) = P1.derivative * f + P1 * f.derivative := by
      rw [← add_sub_assoc, h7, add_sub_cancel_right]
    have h9 : R2 - R1.derivative = P1.derivative * f + P1 * f.derivative - P2 * f := by
      rw [← h8, add_sub_cancel_left]
    have hGd : (R2 - R1.derivative).natDegree < m := by
      have h10 : R1.derivative.natDegree ≤ R1.natDegree - 1 := natDegree_derivative_le R1
      exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
    have hGeq : R2 - R1.derivative = C b * f
        + (C b * X + C v) * f.derivative - C mu2 * f := by
      rw [h9, hP1d, hP1, hP2]
    obtain ⟨w, hw⟩ := exists_deriv_bound f m d b v mu2 (R2 - R1.derivative) hb hd0
      (by omega) (by omega) (by omega) hGd hGeq
    exact ⟨w, hw⟩

lemma shape_of_Q (f Q : K[X]) (m : ℕ) (hm : 2 ≤ m) (hd : 2 * m ≤ f.natDegree)
    (hQ : 0 < Q.natDegree)
    (hcond : ∀ k : ℕ, 1 ≤ k → k ≤ Q.natDegree →
      ∃ P R : K[X], (derivative^[k]) (Q * f) = P * f + R ∧ R.natDegree < m) :
    ∃ (a c : K) (r : K[X]), c ≠ 0 ∧ r.natDegree < m ∧
      f = C c * (X - C a) ^ f.natDegree + r := by
  obtain ⟨w, hw⟩ := deriv_bound f Q m hm hd hQ hcond
  exact shape_of_deriv_lt f m w (by omega) (by omega) hw

/-- The example from the problem statement: `Q = X - a` works. -/
lemma exists_Q_of_shape (f : K[X]) (m : ℕ) (hm : 2 ≤ m) (hd : 2 * m ≤ f.natDegree)
    (h : ∃ (a c : K) (r : K[X]), c ≠ 0 ∧ r.natDegree < m ∧
      f = C c * (X - C a) ^ f.natDegree + r) :
    ∃ Q : K[X], 0 < Q.natDegree ∧ ∀ k : ℕ, 1 ≤ k → k ≤ Q.natDegree →
      ∃ P R : K[X], (derivative^[k]) (Q * f) = P * f + R ∧ R.natDegree < m := by
  classical
  obtain ⟨a, c, r, hc, hr, hfa⟩ := h
  use X - C a
  refine ⟨by rw [natDegree_X_sub_C]; omega, ?_⟩
  intro k hk1 hkn
  have hkk : k = 1 := by
    rw [natDegree_X_sub_C] at hkn
    omega
  subst hkk
  set d := f.natDegree with hd0
  have hd1 : 1 ≤ d := by omega
  have h2 : (derivative^[1] ((X - C a) * f)) = derivative ((X - C a) * f) := by
    simp [Function.iterate_succ_apply']
  have h3 : derivative ((X - C a) * f) = f + (X - C a) * f.derivative := by
    rw [derivative_mul, derivative_X_sub_C, one_mul]
  have h5 : f.derivative = C (c * (d : K)) * (X - C a) ^ (d - 1) + r.derivative := by
    rw [hfa, derivative_add, derivative_C_mul, derivative_X_sub_C_pow, ← mul_assoc, ← C_mul]
  have hY : (X - C a) * (X - C a) ^ (d - 1) = (X - C a) ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd1]
  have hA : (X - C a) * (C (c * (d : K)) * (X - C a) ^ (d - 1))
      = C (d : K) * (C c * (X - C a) ^ d) := by
    have hC : C (c * (d : K)) = C (d : K) * C c := by rw [← C_mul, mul_comm]
    rw [← hY, hC]
    ring
  have hsub : f - r = C c * (X - C a) ^ d := by rw [hfa, add_sub_cancel_right]
  have h6 : (X - C a) * f.derivative = C (d : K) * (f - r) + (X - C a) * r.derivative := by
    rw [h5, mul_add, hA, ← hsub]
  have hC1 : C ((d + 1 : K)) = C (d : K) + 1 := by
    rw [C_add, C_1]
  have h8 : derivative ((X - C a) * f) = C ((d + 1 : K)) * f
      + ((X - C a) * r.derivative - C (d : K) * r) := by
    rw [h3, h6, hC1]
    ring
  have h9 : ((X - C a) * r.derivative).natDegree ≤ r.natDegree := by
    rcases eq_or_ne r.derivative 0 with hd' | hd'
    · rw [hd', mul_zero, natDegree_zero]
      omega
    · have h16 : (X - C a).natDegree = 1 := natDegree_X_sub_C a
      have h19 : (X - C a) ≠ 0 := by
        intro hh
        rw [hh, natDegree_zero] at h16
        omega
      have h17 : r.natDegree ≠ 0 := by
        intro hh
        exact hd' (derivative_of_natDegree_zero hh)
      have h18 : ((X - C a) * r.derivative).natDegree
          = (X - C a).natDegree + r.derivative.natDegree := natDegree_mul h19 hd'
      have h12 : r.derivative.natDegree ≤ r.natDegree - 1 := natDegree_derivative_le r
      omega
  have h10 : (C (d : K) * r).natDegree ≤ r.natDegree := natDegree_C_mul_le _ _
  have h14 : ((X - C a) * r.derivative - C (d : K) * r).natDegree < m := by
    have h15 : ((X - C a) * r.derivative - C (d : K) * r).natDegree
        ≤ max ((X - C a) * r.derivative).natDegree (C (d : K) * r).natDegree := natDegree_sub_le _ _
    omega
  refine ⟨C ((d + 1 : K)), (X - C a) * r.derivative - C (d : K) * r, ?_, h14⟩
  · rw [h2, h8]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_335694.main := by
  intro K _ _ f m hm hd
  exact ⟨fun ⟨Q, hQ, hcond⟩ => OMA.Aux.shape_of_Q f Q m hm hd hQ hcond,
    fun h => OMA.Aux.exists_Q_of_shape f m hm hd h⟩
```
