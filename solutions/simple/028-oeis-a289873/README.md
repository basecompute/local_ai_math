# 028 · A289873: Related to perfect Wichmann rulers: a(n) = ( n^2 - (mod(n, 6) - 3)^2 ) / 3.

- **Problem id:** `oeis-a289873` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A289873
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a289873 (open at launch; first solved there 2026-11-27; reference proof 14 lines)
- **Exactly what the model saw:** [`problems/simple/028-oeis-a289873/`](../../../problems/simple/028-oeis-a289873/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

G.f.: x^2*(1 + x - x^2)*(1 + x^2 - x^3 + 2*x^4 + x^5) / ((1 - x)^3*(1 + x)*(1 - x + x^2)*(1 + x + x^2)) (conjectured).

## Lean target

`OMA.S_oeis_a289873.main` in `OMAStatements.S_oeis_a289873`:

```lean
theorem main :
    PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else a n) *
        ((1 - X) ^ 3 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2)) =
      X ^ 2 * (1 + X - X ^ 2) * (1 + X ^ 2 - X ^ 3 + 2 * X ^ 4 + X ^ 5)
```

## Outcome

**Solved** on attempt 1 of 3 (116,036 output tokens, proof).

Totals over all attempts: 1 attempt(s), 213,801 output tokens, 5,146,999 total tokens, plus 4 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| – | infra_error | 97,765 | 115,101 | 2,000,258 | 33 | 32 | 0 |
| – | infra_error | 0 | 0 | 0 | 1 | 0 | 0 |
| – | infra_error | 0 | 0 | 0 | 1 | 0 | 0 |
| – | infra_error | 0 | 0 | 0 | 1 | 0 | 0 |
| 1 | solved | 116,036 | 155,825 | 3,146,741 | 47 | 47 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a289873
import Mathlib

open BigOperators PowerSeries

namespace OMA

lemma ca (φ ψ : PowerSeries ℚ) (n : ℕ) : coeff n (φ + ψ) = coeff n φ + coeff n ψ := rfl
lemma cs (φ ψ : PowerSeries ℚ) (n : ℕ) : coeff n (φ - ψ) = coeff n φ - coeff n ψ := rfl
lemma c2 (φ : PowerSeries ℚ) (n : ℕ) :
    coeff n ((2 : PowerSeries ℚ) * φ) = (2 : ℚ) * coeff n φ := by
  show coeff n (C (2 : ℚ) * φ) = (2 : ℚ) * coeff n φ
  rw [coeff_C_mul]
lemma c4 (φ : PowerSeries ℚ) (n : ℕ) :
    coeff n ((4 : PowerSeries ℚ) * φ) = (4 : ℚ) * coeff n φ := by
  show coeff n (C (4 : ℚ) * φ) = (4 : ℚ) * coeff n φ
  rw [coeff_C_mul]
lemma haa (n : ℕ) :
    S_oeis_a289873.a n = ((n : ℚ) ^ 2 - (((n % 6 : ℕ) : ℚ) - 3) ^ 2) / 3 := rfl

lemma haux (m : ℕ) (h : 6 ≤ m) :
    S_oeis_a289873.a m - S_oeis_a289873.a (m - 6) = 4 * (m : ℚ) - 12 := by
  have hmod : (m - 6) % 6 = m % 6 := by omega
  rw [haa, haa, Nat.cast_sub h]
  rw [show (((m - 6 : ℕ) % 6 : ℕ) : ℚ) = ((m % 6 : ℕ) : ℚ) by rw [hmod]]
  field_simp
  ring

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a289873.main := by
  set A : PowerSeries ℚ :=
    mk (fun n => if n < 2 then (0 : ℚ) else OMA.S_oeis_a289873.a n) with hAdef
  set D : PowerSeries ℚ :=
    (1 - X) ^ 3 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2) with hDdef
  set N : PowerSeries ℚ :=
    X ^ 2 * (1 + X - X ^ 2) * (1 + X ^ 2 - X ^ 3 + 2 * X ^ 4 + X ^ 5) with hNdef
  show A * D = N
  have hD2 : D = 1 - 2 * X ^ 1 + X ^ 2 - X ^ 6 + 2 * X ^ 7 - X ^ 8 := by
    rw [hDdef]
    ring
  have hN2 : N = X ^ 2 + X ^ 3 + 4 * X ^ 7 - X ^ 8 - X ^ 9 := by
    rw [hNdef]
    ring
  have hprod : A * D = A - 2 * (A * X ^ 1) + A * X ^ 2 - A * X ^ 6 + 2 * (A * X ^ 7) - A * X ^ 8 := by
    rw [hD2]
    ring
  have hcA (m : ℕ) : coeff m A = if m < 2 then (0 : ℚ) else OMA.S_oeis_a289873.a m :=
    coeff_mk m _

  -- coefficients of N
  have hNc (m : ℕ) : coeff m N = if m = 2 then (1 : ℚ) else if m = 3 then 1 else if m = 7 then 4
      else if m = 8 then -1 else if m = 9 then -1 else 0 := by
    rcases Nat.lt_or_ge m 10 with hm | hm
    · interval_cases m <;>
        simp only [hN2, OMA.ca, OMA.cs, OMA.c4, coeff_X_pow] <;> norm_num
    · simp only [hN2, OMA.ca, OMA.cs, OMA.c4, coeff_X_pow, show ¬(m = 2) by omega,
        show ¬(m = 3) by omega, show ¬(m = 7) by omega, show ¬(m = 8) by omega,
        show ¬(m = 9) by omega, if_false, mul_zero, sub_zero, add_zero]

  apply PowerSeries.ext
  intro n
  rcases Nat.lt_or_ge n 10 with hn | hn
  · interval_cases n <;>
      simp only [hprod, hNc, OMA.ca, OMA.cs, OMA.c2, hcA, coeff_mul_X_pow', OMA.haa] <;>
        norm_num
  · have hz : coeff n N = (0 : ℚ) := by
      rw [hNc]
      simp only [show ¬(n = 2) by omega, show ¬(n = 3) by omega, show ¬(n = 7) by omega,
        show ¬(n = 8) by omega, show ¬(n = 9) by omega, if_false]
    have h1 : OMA.S_oeis_a289873.a n - OMA.S_oeis_a289873.a (n - 6) = 4 * (n : ℚ) - 12 :=
      OMA.haux n (by omega)
    have h2 : OMA.S_oeis_a289873.a (n - 1) - OMA.S_oeis_a289873.a (n - 7)
        = 4 * ((n : ℚ) - 1) - 12 := by
      have h := OMA.haux (n - 1) (by omega)
      rw [show ((n - 1 : ℕ) - 6 : ℕ) = n - 7 by omega, Nat.cast_sub (by omega : 1 ≤ n)] at h
      exact h
    have h3 : OMA.S_oeis_a289873.a (n - 2) - OMA.S_oeis_a289873.a (n - 8)
        = 4 * ((n : ℚ) - 2) - 12 := by
      have h := OMA.haux (n - 2) (by omega)
      rw [show ((n - 2 : ℕ) - 6 : ℕ) = n - 8 by omega, Nat.cast_sub (by omega : 2 ≤ n)] at h
      exact h
    have hgroup : OMA.S_oeis_a289873.a n - 2 * OMA.S_oeis_a289873.a (n - 1)
        + OMA.S_oeis_a289873.a (n - 2) - OMA.S_oeis_a289873.a (n - 6)
        + 2 * OMA.S_oeis_a289873.a (n - 7) - OMA.S_oeis_a289873.a (n - 8)
        = (OMA.S_oeis_a289873.a n - OMA.S_oeis_a289873.a (n - 6))
          - 2 * (OMA.S_oeis_a289873.a (n - 1) - OMA.S_oeis_a289873.a (n - 7))
          + (OMA.S_oeis_a289873.a (n - 2) - OMA.S_oeis_a289873.a (n - 8)) := by ring
    simp only [hprod, hz, OMA.ca, OMA.cs, OMA.c2, hcA, coeff_mul_X_pow',
      show (1 : ℕ) ≤ n by omega, show (2 : ℕ) ≤ n by omega, show (6 : ℕ) ≤ n by omega,
      show (7 : ℕ) ≤ n by omega, show (8 : ℕ) ≤ n by omega, ite_true,
      show ¬(n - 1 < 2) by omega, show ¬(n - 2 < 2) by omega, show ¬(n - 6 < 2) by omega,
      show ¬(n - 7 < 2) by omega, show ¬(n - 8 < 2) by omega, show ¬(n < 2) by omega,
      if_false]
    rw [hgroup, h1, h2, h3]
    ring
```
