# 017 · A192357: Constant term of the reduction of the polynomial p(n,x)=(1/2)((x+3)^n+(x-3)^n) by x^2->x+1.

- **Problem id:** `oeis-a192357` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A192357
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a192357 (open at launch; first solved there 2026-11-28; reference proof 10 lines)
- **Exactly what the model saw:** [`problems/simple/017-oeis-a192357/`](../../../problems/simple/017-oeis-a192357/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: a(n) = 2*a(n-1)+19*a(n-2)-20*a(n-3)-55*a(n-4). G.f.: x*(x^3-9*x^2-2*x+1)/((5*x^2+5*x+1)*(11*x^2-7*x+1)). [Colin Barker, Nov 22 2012]

## Lean target

`OMA.S_oeis_a192357.main` in `OMAStatements.S_oeis_a192357`:

```lean
theorem main : ∀ n : ℕ, 4 < n →
    a n = 2 * a (n - 1) + 19 * a (n - 2) - 20 * a (n - 3) - 55 * a (n - 4)
```

## Outcome

**Solved** on attempt 1 of 3 (102,274 output tokens, proof).

Totals over all attempts: 1 attempt(s), 102,274 output tokens, 4,226,106 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 102,274 | 162,232 | 4,226,106 | 58 | 60 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a192357

/-!
Proof that A192357's sequence satisfies Barker's recurrence.

Strategy: work in ℚ[X] modulo the monic polynomial m = X² - X - 1.
Let u = X + 3 and w = X - 3.  Then
  u² - 7u + 11 = m   and   w² + 5w + 5 = m,
so for every element `a` of a commutative ring,
  a^(j+4) - 2a^(j+3) - 19a^(j+2) + 20a^(j+1) + 55a^j = a^j (a² - 7a + 11)(a² + 5a + 5)
shows that the corresponding combination of powers of u (resp. w) is divisible by m.
Since p n = (1/2)(uⁿ + wⁿ), the same holds for the combination of p's, hence its
remainder modulo m is 0.  Reduction mod m is additive and ℚ-linear (it is the linear map
`modByMonicHom m`), so the constant coefficients L(p n) := (p n %ₘ m).coeff 0 satisfy
L(p(j+4)) = 2L(p(j+3)) + 19L(p(j+2)) - 20L(p(j+1)) - 55L(p j), which is Barker's recurrence.
-/

namespace OMA.Aux

open Polynomial

noncomputable abbrev mv : ℚ[X] := X ^ 2 - X - 1
noncomputable abbrev U : ℚ[X] := X + C 3
noncomputable abbrev W : ℚ[X] := X - C 3

private lemma degree_X_add_one : degree ((X + C 1 : ℚ[X])) = 1 := Polynomial.degree_X_add_C 1

private lemma monic_mv : Monic mv := by
  have h : mv = X ^ 2 - (X + C 1) := by
    show X ^ 2 - X - 1 = X ^ 2 - (X + C 1)
    rw [show (C 1 : ℚ[X]) = 1 from rfl]
    ring
  rw [h]
  refine Polynomial.monic_X_pow_sub ?_
  rw [degree_X_add_one]
  exact WithBot.coe_lt_coe.mpr (by norm_num)

private lemma hU2 : U ^ 2 - 7 * U + 11 = mv := by
  show (X + C 3) ^ 2 - 7 * (X + C 3) + 11 = X ^ 2 - X - 1
  rw [show (C 3 : ℚ[X]) = (3 : ℚ[X]) from rfl]
  ring

private lemma hW2 : W ^ 2 + 5 * W + 5 = mv := by
  show (X - C 3) ^ 2 + 5 * (X - C 3) + 5 = X ^ 2 - X - 1
  rw [show (C 3 : ℚ[X]) = (3 : ℚ[X]) from rfl]
  ring

private lemma p_eq (n : ℕ) : S_oeis_a192357.p n = (C (1 / 2) : ℚ[X]) * (U ^ n + W ^ n) := rfl

/-- Characteristic-polynomial factorisation of the recurrence. -/
private theorem pow_rec_identity {R : Type*} [CommRing R] (a : R) (j : ℕ) :
    a ^ (j + 4) - 2 * a ^ (j + 3) - 19 * a ^ (j + 2) + 20 * a ^ (j + 1) + 55 * a ^ j =
      a ^ j * (a ^ 2 - 7 * a + 11) * (a ^ 2 + 5 * a + 5) := by
  have h : ∀ n : ℕ, a ^ (j + n) = a ^ j * a ^ n := fun n => pow_add a j n
  rw [h 4, h 3, h 2, h 1]
  ring

private theorem div_U (j : ℕ) :
    mv ∣ (U ^ (j + 4) - C 2 * U ^ (j + 3) - C 19 * U ^ (j + 2) + C 20 * U ^ (j + 1)
        + C 55 * U ^ j) := by
  show mv ∣ (U ^ (j + 4) - 2 * U ^ (j + 3) - 19 * U ^ (j + 2) + 20 * U ^ (j + 1) + 55 * U ^ j)
  refine ⟨U ^ j * (U ^ 2 + 5 * U + 5), ?_⟩
  rw [← hU2, pow_rec_identity]
  ring

private theorem div_W (j : ℕ) :
    mv ∣ (W ^ (j + 4) - C 2 * W ^ (j + 3) - C 19 * W ^ (j + 2) + C 20 * W ^ (j + 1)
        + C 55 * W ^ j) := by
  show mv ∣ (W ^ (j + 4) - 2 * W ^ (j + 3) - 19 * W ^ (j + 2) + 20 * W ^ (j + 1) + 55 * W ^ j)
  refine ⟨W ^ j * (W ^ 2 - 7 * W + 11), ?_⟩
  rw [← hW2, pow_rec_identity]
  ring

private theorem div_E (j : ℕ) :
    mv ∣ (S_oeis_a192357.p (j + 4) - C 2 * S_oeis_a192357.p (j + 3)
        - C 19 * S_oeis_a192357.p (j + 2) + C 20 * S_oeis_a192357.p (j + 1)
        + C 55 * S_oeis_a192357.p j) := by
  have h3 : (S_oeis_a192357.p (j + 4) - C 2 * S_oeis_a192357.p (j + 3)
      - C 19 * S_oeis_a192357.p (j + 2) + C 20 * S_oeis_a192357.p (j + 1)
      + C 55 * S_oeis_a192357.p j)
      = (C (1 / 2) : ℚ[X])
        * ((U ^ (j + 4) - C 2 * U ^ (j + 3) - C 19 * U ^ (j + 2) + C 20 * U ^ (j + 1) + C 55 * U ^ j)
          + (W ^ (j + 4) - C 2 * W ^ (j + 3) - C 19 * W ^ (j + 2) + C 20 * W ^ (j + 1) + C 55 * W ^ j)) := by
    simp only [p_eq]
    ring
  obtain ⟨x, hx⟩ := div_U j
  obtain ⟨y, hy⟩ := div_W j
  refine ⟨C (1 / 2) * (x + y), ?_⟩
  rw [h3, hx, hy]
  ring

/-- `Lv f` is the constant term of the reduction of `f` by `x² = x + 1`. -/
noncomputable def Lv (f : ℚ[X]) : ℚ := (f %ₘ mv).coeff 0

private lemma Lv_add (f g : ℚ[X]) : Lv (f + g) = Lv f + Lv g := by
  show ((f + g) %ₘ mv).coeff 0 = _
  rw [add_modByMonic, coeff_add]
  rfl

private lemma Lv_neg (f : ℚ[X]) : Lv (-f) = -Lv f := by
  show ((-f) %ₘ mv).coeff 0 = _
  rw [neg_modByMonic, coeff_neg]
  rfl

private lemma Lv_C_mul (c : ℚ) (f : ℚ[X]) : Lv (C c * f) = c * Lv f := by
  show ((C c * f) %ₘ mv).coeff 0 = _
  rw [← smul_eq_C_mul, smul_modByMonic, coeff_smul]
  rfl

private lemma Lv_eq_zero (f : ℚ[X]) (hf : mv ∣ f) : Lv f = 0 := by
  have h : f %ₘ mv = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd monic_mv).mpr hf
  show (f %ₘ mv).coeff 0 = 0
  rw [h]
  exact Polynomial.coeff_zero 0

private theorem recurrence (j : ℕ) :
    Lv (S_oeis_a192357.p (j + 4)) = 2 * Lv (S_oeis_a192357.p (j + 3))
      + 19 * Lv (S_oeis_a192357.p (j + 2)) - 20 * Lv (S_oeis_a192357.p (j + 1))
      - 55 * Lv (S_oeis_a192357.p j) := by
  have h0 : Lv (S_oeis_a192357.p (j + 4) - C 2 * S_oeis_a192357.p (j + 3)
      - C 19 * S_oeis_a192357.p (j + 2) + C 20 * S_oeis_a192357.p (j + 1)
      + C 55 * S_oeis_a192357.p j) = 0 := Lv_eq_zero _ (div_E j)
  simp only [sub_eq_add_neg, Lv_add, Lv_neg, Lv_C_mul] at h0
  linarith

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a192357.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  show OMA.S_oeis_a192357.a (m + 5)
    = 2 * OMA.S_oeis_a192357.a (m + 4) + 19 * OMA.S_oeis_a192357.a (m + 3)
      - 20 * OMA.S_oeis_a192357.a (m + 2) - 55 * OMA.S_oeis_a192357.a (m + 1)
  have e0 : OMA.S_oeis_a192357.a (m + 5) = OMA.Aux.Lv (OMA.S_oeis_a192357.p (m + 4)) := rfl
  have e1 : OMA.S_oeis_a192357.a (m + 4) = OMA.Aux.Lv (OMA.S_oeis_a192357.p (m + 3)) := rfl
  have e2 : OMA.S_oeis_a192357.a (m + 3) = OMA.Aux.Lv (OMA.S_oeis_a192357.p (m + 2)) := rfl
  have e3 : OMA.S_oeis_a192357.a (m + 2) = OMA.Aux.Lv (OMA.S_oeis_a192357.p (m + 1)) := rfl
  have e4 : OMA.S_oeis_a192357.a (m + 1) = OMA.Aux.Lv (OMA.S_oeis_a192357.p m) := rfl
  rw [e0, e1, e2, e3, e4]
  exact OMA.Aux.recurrence m
```
