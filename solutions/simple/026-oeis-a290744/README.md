# 026 · A290744: Maximum number of distinct Lyndon factors that can appear in words of length n over an alphabet of size 5.

- **Problem id:** `oeis-a290744` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A290744
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a290744 (open at launch; first solved there 2026-11-28; reference proof 13 lines)
- **Exactly what the model saw:** [`problems/simple/026-oeis-a290744/`](../../../problems/simple/026-oeis-a290744/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjectures from Colin Barker, Oct 03 2017: G.f.: x*(5 - 4*x + x^2 + x^3 + x^4 - 5*x^5 + 5*x^6) / ((1 - x)^3*(1 + x + x^2 + x^3 + x^4)). a(n) = 2*a(n-1) - a(n-2) + a(n-5) - 2*a(n-6) + a(n-7) for n>6.

## Lean target

`OMA.S_oeis_a290744.main` in `OMAStatements.S_oeis_a290744`:

```lean
theorem main :
    (PowerSeries.mk (fun n => (b n : ℚ)) * ((1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
      X * (5 - 4 * X + X ^ 2 + X ^ 3 + X ^ 4 - 5 * X ^ 5 + 5 * X ^ 6)) ∧
    (∀ n : ℕ, 7 ≤ n → a n = 2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7))
```

## Outcome

**Solved** on attempt 1 of 3 (131,018 output tokens, proof).

Totals over all attempts: 1 attempt(s), 244,273 output tokens, 7,736,075 total tokens, plus 2 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| – | infra_error | 98,964 | 124,959 | 1,865,907 | 30 | 29 | 0 |
| – | infra_error | 14,291 | 18,693 | 39,128 | 4 | 5 | 0 |
| 1 | solved | 131,018 | 198,582 | 5,831,040 | 70 | 70 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a290744

/-!
A290744 (Colin Barker's two conjectures): both follow from Howroyd's closed form
`a n = choose (n+1) 2 - (5 - p) * choose (m+1) 2 - p * choose (m+2) 2 + 5`
(m = n / 5, p = n % 5).  Key input: `2 * a n = n * (n+1) - (m+1) * (5*m + 2*p) + 10`,
from which the order-7 recurrence follows by the case split n = 5*m + p, p < 5,
and the g.f. identity by comparing coefficients (the denominator equals
1 - 2X + X^2 - X^5 + 2X^6 - X^7 and b 0 = 0 absorbs the offset).
-/

namespace OMA.Aux

open BigOperators PowerSeries Finset OMA.S_oeis_a290744

/-- `2 * Nat.choose n 2 = n * (n - 1)` as an integer identity. -/
lemma two_mul_choose_two (n : ℕ) : (2 : ℤ) * ((n.choose 2 : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [mul_add, ih]
    ring

/-- Closed form multiplied by 2, in a factorized shape. -/
lemma two_a (n : ℕ) :
    (2 : ℤ) * a n =
      (n : ℤ) * ((n : ℤ) + 1) -
        (((n / 5 : ℕ) : ℤ) + 1) * (5 * ((n / 5 : ℕ) : ℤ) + 2 * ((n % 5 : ℕ) : ℤ)) + 10 := by
  have h1 := two_mul_choose_two (n + 1)
  have h2 := two_mul_choose_two (n / 5 + 1)
  have h3 := two_mul_choose_two (n / 5 + 2)
  have hm : ((n / 5 + 1 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) + 1 := by norm_cast
  have hm2 : ((n / 5 + 2 : ℕ) : ℤ) = ((n / 5 : ℕ) : ℤ) + 2 := by norm_cast
  simp only [hm, hm2, add_sub_cancel_right] at h2 h3
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h1
  unfold a
  linear_combination (norm := ring) h1 - ((5 : ℤ) - ((n % 5 : ℕ) : ℤ)) • h2 -
    ((n % 5 : ℕ) : ℤ) • h3

/-- Barker's recurrence, verified from the closed form. -/
theorem rec_step (n : ℕ) (hn : 7 ≤ n) :
    a n = 2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7) := by
  obtain ⟨m, p, rfl, hp⟩ : ∃ m p, n = 5 * m + p ∧ p < 5 :=
    ⟨n / 5, n % 5, by omega, Nat.mod_lt _ (by decide)⟩
  interval_cases p
  · have hc : ((5*m+0 : ℕ) : ℤ) = 5*m - 0 ∧ (((5*m+0)/5 : ℕ) : ℤ) = m ∧ (((5*m+0)%5 : ℕ) : ℤ) = 0 ∧
      ((5*m+0-1 : ℕ) : ℤ) = 5*m - 1 ∧ (((5*m+0-1)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+0-1)%5 : ℕ) : ℤ) = 4 ∧
      ((5*m+0-2 : ℕ) : ℤ) = 5*m - 2 ∧ (((5*m+0-2)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+0-2)%5 : ℕ) : ℤ) = 3 ∧
      ((5*m+0-5 : ℕ) : ℤ) = 5*m - 5 ∧ (((5*m+0-5)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+0-5)%5 : ℕ) : ℤ) = 0 ∧
      ((5*m+0-6 : ℕ) : ℤ) = 5*m - 6 ∧ (((5*m+0-6)/5 : ℕ) : ℤ) = m - 2 ∧ (((5*m+0-6)%5 : ℕ) : ℤ) = 4 ∧
      ((5*m+0-7 : ℕ) : ℤ) = 5*m - 7 ∧ (((5*m+0-7)/5 : ℕ) : ℤ) = m - 2 ∧ (((5*m+0-7)%5 : ℕ) : ℤ) = 3 := by
      omega
    suffices (2 : ℤ) * (a (5*m+0) - (2*a (5*m+0-1) - a (5*m+0-2) + a (5*m+0-5) - 2*a (5*m+0-6) +
        a (5*m+0-7))) = 0 by omega
    simp only [mul_sub, mul_add, two_a, hc]
    ring
  · have hc : ((5*m+1 : ℕ) : ℤ) = 5*m + 1 ∧ (((5*m+1)/5 : ℕ) : ℤ) = m ∧ (((5*m+1)%5 : ℕ) : ℤ) = 1 ∧
      ((5*m+1-1 : ℕ) : ℤ) = 5*m - 0 ∧ (((5*m+1-1)/5 : ℕ) : ℤ) = m ∧ (((5*m+1-1)%5 : ℕ) : ℤ) = 0 ∧
      ((5*m+1-2 : ℕ) : ℤ) = 5*m - 1 ∧ (((5*m+1-2)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+1-2)%5 : ℕ) : ℤ) = 4 ∧
      ((5*m+1-5 : ℕ) : ℤ) = 5*m - 4 ∧ (((5*m+1-5)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+1-5)%5 : ℕ) : ℤ) = 1 ∧
      ((5*m+1-6 : ℕ) : ℤ) = 5*m - 5 ∧ (((5*m+1-6)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+1-6)%5 : ℕ) : ℤ) = 0 ∧
      ((5*m+1-7 : ℕ) : ℤ) = 5*m - 6 ∧ (((5*m+1-7)/5 : ℕ) : ℤ) = m - 2 ∧ (((5*m+1-7)%5 : ℕ) : ℤ) = 4 := by
      omega
    suffices (2 : ℤ) * (a (5*m+1) - (2*a (5*m+1-1) - a (5*m+1-2) + a (5*m+1-5) - 2*a (5*m+1-6) +
        a (5*m+1-7))) = 0 by omega
    simp only [mul_sub, mul_add, two_a, hc]
    ring
  · have hc : ((5*m+2 : ℕ) : ℤ) = 5*m + 2 ∧ (((5*m+2)/5 : ℕ) : ℤ) = m ∧ (((5*m+2)%5 : ℕ) : ℤ) = 2 ∧
      ((5*m+2-1 : ℕ) : ℤ) = 5*m + 1 ∧ (((5*m+2-1)/5 : ℕ) : ℤ) = m ∧ (((5*m+2-1)%5 : ℕ) : ℤ) = 1 ∧
      ((5*m+2-2 : ℕ) : ℤ) = 5*m - 0 ∧ (((5*m+2-2)/5 : ℕ) : ℤ) = m ∧ (((5*m+2-2)%5 : ℕ) : ℤ) = 0 ∧
      ((5*m+2-5 : ℕ) : ℤ) = 5*m - 3 ∧ (((5*m+2-5)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+2-5)%5 : ℕ) : ℤ) = 2 ∧
      ((5*m+2-6 : ℕ) : ℤ) = 5*m - 4 ∧ (((5*m+2-6)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+2-6)%5 : ℕ) : ℤ) = 1 ∧
      ((5*m+2-7 : ℕ) : ℤ) = 5*m - 5 ∧ (((5*m+2-7)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+2-7)%5 : ℕ) : ℤ) = 0 := by
      omega
    suffices (2 : ℤ) * (a (5*m+2) - (2*a (5*m+2-1) - a (5*m+2-2) + a (5*m+2-5) - 2*a (5*m+2-6) +
        a (5*m+2-7))) = 0 by omega
    simp only [mul_sub, mul_add, two_a, hc]
    ring
  · have hc : ((5*m+3 : ℕ) : ℤ) = 5*m + 3 ∧ (((5*m+3)/5 : ℕ) : ℤ) = m ∧ (((5*m+3)%5 : ℕ) : ℤ) = 3 ∧
      ((5*m+3-1 : ℕ) : ℤ) = 5*m + 2 ∧ (((5*m+3-1)/5 : ℕ) : ℤ) = m ∧ (((5*m+3-1)%5 : ℕ) : ℤ) = 2 ∧
      ((5*m+3-2 : ℕ) : ℤ) = 5*m + 1 ∧ (((5*m+3-2)/5 : ℕ) : ℤ) = m ∧ (((5*m+3-2)%5 : ℕ) : ℤ) = 1 ∧
      ((5*m+3-5 : ℕ) : ℤ) = 5*m - 2 ∧ (((5*m+3-5)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+3-5)%5 : ℕ) : ℤ) = 3 ∧
      ((5*m+3-6 : ℕ) : ℤ) = 5*m - 3 ∧ (((5*m+3-6)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+3-6)%5 : ℕ) : ℤ) = 2 ∧
      ((5*m+3-7 : ℕ) : ℤ) = 5*m - 4 ∧ (((5*m+3-7)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+3-7)%5 : ℕ) : ℤ) = 1 := by
      omega
    suffices (2 : ℤ) * (a (5*m+3) - (2*a (5*m+3-1) - a (5*m+3-2) + a (5*m+3-5) - 2*a (5*m+3-6) +
        a (5*m+3-7))) = 0 by omega
    simp only [mul_sub, mul_add, two_a, hc]
    ring
  · have hc : ((5*m+4 : ℕ) : ℤ) = 5*m + 4 ∧ (((5*m+4)/5 : ℕ) : ℤ) = m ∧ (((5*m+4)%5 : ℕ) : ℤ) = 4 ∧
      ((5*m+4-1 : ℕ) : ℤ) = 5*m + 3 ∧ (((5*m+4-1)/5 : ℕ) : ℤ) = m ∧ (((5*m+4-1)%5 : ℕ) : ℤ) = 3 ∧
      ((5*m+4-2 : ℕ) : ℤ) = 5*m + 2 ∧ (((5*m+4-2)/5 : ℕ) : ℤ) = m ∧ (((5*m+4-2)%5 : ℕ) : ℤ) = 2 ∧
      ((5*m+4-5 : ℕ) : ℤ) = 5*m - 1 ∧ (((5*m+4-5)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+4-5)%5 : ℕ) : ℤ) = 4 ∧
      ((5*m+4-6 : ℕ) : ℤ) = 5*m - 2 ∧ (((5*m+4-6)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+4-6)%5 : ℕ) : ℤ) = 3 ∧
      ((5*m+4-7 : ℕ) : ℤ) = 5*m - 3 ∧ (((5*m+4-7)/5 : ℕ) : ℤ) = m - 1 ∧ (((5*m+4-7)%5 : ℕ) : ℤ) = 2 := by
      omega
    suffices (2 : ℤ) * (a (5*m+4) - (2*a (5*m+4-1) - a (5*m+4-2) + a (5*m+4-5) - 2*a (5*m+4-6) +
        a (5*m+4-7))) = 0 by omega
    simp only [mul_sub, mul_add, two_a, hc]
    ring

/-- Denominator expansion. -/
theorem hD :
    ((1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℚ) =
      C 1 - C 2 * X ^ 1 + C 1 * X ^ 2 - C 1 * X ^ 5 + C 2 * X ^ 6 - C 1 * X ^ 7 := by
  simp only [map_one, map_ofNat]
  ring

/-- Numerator expansion. -/
theorem hN :
    (X * (5 - 4 * X + X ^ 2 + X ^ 3 + X ^ 4 - 5 * X ^ 5 + 5 * X ^ 6) : PowerSeries ℚ) =
      C 5 * X ^ 1 - C 4 * X ^ 2 + C 1 * X ^ 3 + C 1 * X ^ 4 + C 1 * X ^ 5 - C 5 * X ^ 6 +
        C 5 * X ^ 7 := by
  simp only [map_one, map_ofNat]
  ring

lemma coeff_Cmul (φ : PowerSeries ℚ) (q : ℚ) (k n : ℕ) :
    (φ * (C q * X ^ k)).coeff n = q * ite (k ≤ n) (φ.coeff (n - k)) 0 := by
  rw [← mul_assoc, mul_comm φ (C q), mul_assoc, coeff_C_mul, coeff_mul_X_pow']

lemma ite_b (k : ℕ) (hk : 0 < k) (n : ℕ) : ite (k ≤ n) ((b (n - k) : ℚ)) 0 = (b (n - k) : ℚ) := by
  rcases Nat.lt_or_ge n k with hnk | hk2
  · rw [if_neg (Nat.not_le.mpr hnk), Nat.sub_eq_zero_of_le (Nat.le_of_lt hnk), b]
    simp
  · rw [if_pos hk2]

/-- The recurrence in coefficient form. -/
theorem red (n : ℕ) :
    ((PowerSeries.mk (fun n => (b n : ℚ))) *
      ((1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4))).coeff n =
      (b n : ℚ) - 2 * (b (n - 1) : ℚ) + (b (n - 2) : ℚ) - (b (n - 5) : ℚ) + 2 * (b (n - 6) : ℚ) -
        (b (n - 7) : ℚ) := by
  rw [hD]
  simp only [mul_sub, mul_add, map_add, map_sub, map_one, mul_one, one_mul, coeff_Cmul,
    coeff_mul_X_pow', coeff_mk, ite_b 1 (by decide), ite_b 2 (by decide), ite_b 5 (by decide),
    ite_b 6 (by decide), ite_b 7 (by decide)]

/-- The g.f. identity. -/
theorem gfgf :
    (PowerSeries.mk (fun n => (b n : ℚ)) * ((1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) :
        PowerSeries ℚ) =
      X * (5 - 4 * X + X ^ 2 + X ^ 3 + X ^ 4 - 5 * X ^ 5 + 5 * X ^ 6) := by
  refine PowerSeries.ext fun n => ?_
  rcases Nat.lt_or_ge n 8 with hn | hn
  · rw [red]
    rcases n with (_ | _ | _ | _ | _ | _ | _ | _ | _) <;>
      simp only [hN, map_add, map_sub, coeff_C_mul_X_pow, b]
    all_goals first | (exact absurd hn (by omega)) | norm_num [a, Nat.choose_two_right]
  · have hne : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 := by omega
    have hNz : (X * (5 - 4 * X + X ^ 2 + X ^ 3 + X ^ 4 - 5 * X ^ 5 + 5 * X ^ 6) :
        PowerSeries ℚ).coeff n = 0 := by
      rw [hN]
      simp only [map_add, map_sub, coeff_C_mul_X_pow, hne]
      norm_num
    rw [red]
    rw [hNz]
    have hb0 : ¬(n = 0) ∧ ¬(n - 1 = 0) ∧ ¬(n - 2 = 0) ∧ ¬(n - 5 = 0) ∧ ¬(n - 6 = 0) ∧
        ¬(n - 7 = 0) := by omega
    simp only [b, hb0, if_false]
    have hrec := rec_step n (by omega : 7 ≤ n)
    norm_cast at hrec ⊢
    omega

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a290744.main := by
  refine ⟨OMA.Aux.gfgf, fun n hn => OMA.Aux.rec_step n hn⟩
```
