# 042 · A067360: a(n) = 17^n sin(2n arctan(1/4)) or numerator of tan(2n arctan(1/4)).

- **Problem id:** `oeis-a067360` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A067360
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a067360 (open at launch; first solved there 2026-11-28; reference proof 30 lines)
- **Exactly what the model saw:** [`problems/medium/042-oeis-a067360/`](../../../problems/medium/042-oeis-a067360/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjectures from Colin Barker, Jul 25 2017: G.f.: 8*x / (1 - 30*x + 289*x^2). a(n) = i*((15 - 8*i)^n - (15 + 8*i)^n)/2 where i=sqrt(-1). a(n) = 30*a(n-1) - 289*a(n-2) for n>2.

## Lean target

`OMA.S_oeis_a067360.main` in `OMAStatements.S_oeis_a067360`:

```lean
theorem main :
    (∀ n : ℕ, 2 < n → a n = 30 * a (n - 1) - 289 * a (n - 2)) ∧
    (∀ n : ℕ, 1 ≤ n → ((a n : ℝ) : ℂ) =
      Complex.I * ((15 - 8 * Complex.I) ^ n - (15 + 8 * Complex.I) ^ n) / 2)
```

## Outcome

**Solved** on attempt 1 of 3 (80,657 output tokens, proof).

Totals over all attempts: 1 attempt(s), 80,657 output tokens, 2,091,862 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 80,657 | 115,781 | 2,091,862 | 39 | 39 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a067360
import Mathlib

namespace OMA.Aux

open OMA.S_oeis_a067360

/-- cos(2 arctan(1/4)) = 15/17. -/
theorem c2 : Real.cos (2 * Real.arctan (1/4)) = 15/17 := by
  have h := Real.cos_two_mul (Real.arctan (1/4))
  rw [Real.cos_sq_arctan] at h
  norm_num at h ⊢
  exact h

theorem hsqrt : Real.sqrt (1 + (1/4:ℝ)^2) = Real.sqrt 17 / 4 := by
  have h1 : (1 : ℝ) + (1/4)^2 = 17/16 := by norm_num
  rw [h1, Real.sqrt_div, show (Real.sqrt (16:ℝ) = (4:ℝ)) by norm_num]
  all_goals norm_num

/-- sin(2 arctan(1/4)) = 8/17. -/
theorem s2 : Real.sin (2 * Real.arctan (1/4)) = 8/17 := by
  have h := Real.sin_two_mul (Real.arctan (1/4))
  rw [Real.sin_arctan, Real.cos_arctan, hsqrt] at h
  have hq : (Real.sqrt 17 : ℝ) ^ 2 = 17 := by rw [sq, Real.mul_self_sqrt]; norm_num
  field_simp at h ⊢
  rw [hq] at h
  linarith

noncomputable def th : ℝ := 2 * Real.arctan (1/4)

theorem hc : Complex.cos (Complex.ofReal th) = (15 : ℂ) / 17 := by
  rw [← Complex.ofReal_cos]
  show (Real.cos (2 * Real.arctan (1/4)) : ℂ) = (15 : ℂ) / 17
  rw [c2]; simp

theorem hs : Complex.sin (Complex.ofReal th) = (8 : ℂ) / 17 := by
  rw [← Complex.ofReal_sin]
  show (Real.sin (2 * Real.arctan (1/4)) : ℂ) = (8 : ℂ) / 17
  rw [s2]; simp

/-- 15 + 8i = 17 (cos 2t + i sin 2t) with t = arctan(1/4). -/
theorem hz : (15 : ℂ) + 8 * Complex.I =
    (17 : ℂ) * (Complex.cos (Complex.ofReal th) + Complex.sin (Complex.ofReal th) * Complex.I) := by
  rw [hc, hs]; ring

theorem hz2 : (15 : ℂ) - 8 * Complex.I =
    (17 : ℂ) * (Complex.cos (Complex.ofReal th) - Complex.sin (Complex.ofReal th) * Complex.I) := by
  rw [hc, hs]; ring

theorem harg (n : ℕ) : (n : ℂ) * Complex.ofReal th =
    Complex.ofReal (2 * (n : ℝ) * Real.arctan (1/4)) := by
  show (n : ℂ) * Complex.ofReal (2 * Real.arctan (1/4)) = _
  push_cast
  ring

theorem hneg (n : ℕ) : (n : ℂ) * (-Complex.ofReal th) =
    -Complex.ofReal (2 * (n : ℝ) * Real.arctan (1/4)) := by
  rw [mul_neg, harg n]

theorem hpow (n : ℕ) : (15 + 8 * Complex.I : ℂ) ^ n =
    (17 : ℂ) ^ n * (Complex.cos (Complex.ofReal (2 * (n : ℝ) * Real.arctan (1/4))) +
      Complex.sin (Complex.ofReal (2 * (n : ℝ) * Real.arctan (1/4))) * Complex.I) := by
  rw [hz, mul_pow, Complex.cos_add_sin_mul_I_pow, harg n]

theorem hpow2 (n : ℕ) : (15 - 8 * Complex.I : ℂ) ^ n =
    (17 : ℂ) ^ n * (Complex.cos (Complex.ofReal (2 * (n : ℝ) * Real.arctan (1/4))) -
      Complex.sin (Complex.ofReal (2 * (n : ℝ) * Real.arctan (1/4))) * Complex.I) := by
  have h : Complex.cos (Complex.ofReal th) - Complex.sin (Complex.ofReal th) * Complex.I =
      Complex.cos (-Complex.ofReal th) + Complex.sin (-Complex.ofReal th) * Complex.I := by
    rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [hz2, h, mul_pow, Complex.cos_add_sin_mul_I_pow, hneg n,
    Complex.cos_neg, Complex.sin_neg]; ring

theorem key (P C S : ℂ) :
    Complex.I * (P * (C - S * Complex.I) - P * (C + S * Complex.I)) / 2 = P * S := by
  have h1 : P * (C - S * Complex.I) - P * (C + S * Complex.I) = -2 * P * S * Complex.I := by ring
  have h2 : Complex.I * (-2 * P * S * Complex.I) = 2 * P * S := by
    calc Complex.I * (-2 * P * S * Complex.I) = -2 * P * S * (Complex.I * Complex.I) := by ring
      _ = -2 * P * S * (-1) := by rw [Complex.I_mul_I]
      _ = 2 * P * S := by ring
  rw [h1, h2]
  field_simp

/-- the closed form, valid for every n -/
theorem closed (n : ℕ) : ((a n : ℝ) : ℂ) =
    Complex.I * ((15 - 8 * Complex.I) ^ n - (15 + 8 * Complex.I) ^ n) / 2 := by
  show ((17 ^ n * Real.sin (2 * (n : ℝ) * Real.arctan (1/4)) : ℝ) : ℂ) = _
  rw [hpow2, hpow, key]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sin]
  norm_num

theorem hsq1 : (15 + 8 * Complex.I : ℂ) ^ 2 = 30 * (15 + 8 * Complex.I) - 289 := by
  calc (15 + 8 * Complex.I)^2 = 225 + 240 * Complex.I + 64 * (Complex.I * Complex.I) := by ring
    _ = 225 + 240 * Complex.I + 64 * (-1) := by rw [Complex.I_mul_I]
    _ = 30 * (15 + 8 * Complex.I) - 289 := by ring

theorem hsq2 : (15 - 8 * Complex.I : ℂ) ^ 2 = 30 * (15 - 8 * Complex.I) - 289 := by
  calc (15 - 8 * Complex.I)^2 = 225 - 240 * Complex.I + 64 * (Complex.I * Complex.I) := by ring
    _ = 225 - 240 * Complex.I + 64 * (-1) := by rw [Complex.I_mul_I]
    _ = 30 * (15 - 8 * Complex.I) - 289 := by ring

theorem zrec (z : ℂ) (hz : z^2 = 30 * z - 289) (n : ℕ) (hn : 2 ≤ n) :
    z^n = 30 * z^(n-1) - 289 * z^(n-2) := by
  have h1 : n - 2 + 2 = n := by omega
  have h2 : n - 2 + 1 = n - 1 := by omega
  have h3 : z^(n-2) * z = z^(n-2+1) := by rw [pow_add, pow_one]
  calc z^n = z^(n-2+2) := by rw [h1]
    _ = z^(n-2) * z^2 := pow_add z (n-2) 2
    _ = z^(n-2) * (30 * z - 289) := by rw [hz]
    _ = 30 * (z^(n-2) * z) - 289 * z^(n-2) := by ring
    _ = 30 * z^(n-2+1) - 289 * z^(n-2) := by rw [h3]
    _ = 30 * z^(n-1) - 289 * z^(n-2) := by rw [h2]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a067360.main := by
  refine ⟨?_, fun n hn => OMA.Aux.closed n⟩
  intro n hn
  refine Complex.ofReal_injective ?_
  push_cast
  rw [OMA.Aux.closed n, OMA.Aux.closed (n-1), OMA.Aux.closed (n-2),
    OMA.Aux.zrec (15 + 8 * Complex.I) OMA.Aux.hsq1 n (by omega : (2 : ℕ) ≤ n),
    OMA.Aux.zrec (15 - 8 * Complex.I) OMA.Aux.hsq2 n (by omega : (2 : ℕ) ≤ n)]
  ring
```
