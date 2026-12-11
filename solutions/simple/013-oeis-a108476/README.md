# 013 · A108476: Expansion of (1-4*x)/(1-6*x-12*x^2+8*x^3).

- **Problem id:** `oeis-a108476` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A108476
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a108476 (open at launch; first solved there 2026-11-27; reference proof 9 lines)
- **Exactly what the model saw:** [`problems/simple/013-oeis-a108476/`](../../../problems/simple/013-oeis-a108476/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: a(n) = A002605(n+1)*A026150(n).

## Lean target

`OMA.S_oeis_a108476.main` in `OMAStatements.S_oeis_a108476`:

```lean
theorem main : ∀ n : ℕ, a n = A002605 (n + 1) * A026150 n
```

## Outcome

**Solved** on attempt 1 of 3 (79,889 output tokens, proof).

Totals over all attempts: 1 attempt(s), 79,889 output tokens, 1,592,767 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 79,889 | 110,510 | 1,592,767 | 27 | 29 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a108476

/-!
Mathar's conjecture for A108476: the coefficient of x^n in (1-4x)/(1-6x-12x^2+8x^3)
equals A002605 (n+1) * A026150 n.

Strategy: let S n = A002605 (n+1) * A026150 n (as a rational).  One checks that S
satisfies the third-order recurrence S (m+3) = 6*S (m+2) + 12*S (m+1) - 8*S m, which
follows from the second-order recurrences of A002605 and A026150 by pure algebra.
Let sP = Σ' n, S n * x^n.  Then the coefficient of x^n in (1-6x-12x^2+8x^3) * sP is
S n - 6 * S (n-1) - 12 * S (n-2) + 8 * S (n-3), which is 1 for n = 0, -4 for n = 1,
and 0 for n ≥ 2 (using the recurrence for n ≥ 3 and direct computation for n ≤ 2).
Hence (1-6x-12x^2+8x^3) * sP = 1 - 4x, so (1-4x) * (1-6x-12x^2+8x^3)⁻¹ = sP and the
n-th coefficient is S n, as claimed.
-/

namespace OMA.Aux
open OMA.S_oeis_a108476 PowerSeries

lemma A002605_rec (n : ℕ) : A002605 (n+2) = 2 * A002605 (n+1) + 2 * A002605 n := by
  have h : A002605 (n+2) = 2 * (A002605 (n+1) + A002605 n) := rfl
  rw [h]; ring

lemma A026150_rec (n : ℕ) : A026150 (n+2) = 2 * A026150 (n+1) + 2 * A026150 n := rfl

/-- The conjectured value of a(n), as a rational number. -/
def S : ℕ → ℚ := fun n => (A002605 (n+1) * A026150 n : ℚ)

lemma S_rec_aux (m : ℕ) :
    A002605 (m + 4) * A026150 (m + 3)
      = 6 * (A002605 (m + 3) * A026150 (m + 2)) + 12 * (A002605 (m + 2) * A026150 (m + 1)) -
          8 * (A002605 (m + 1) * A026150 m) := by
  simp only [A002605_rec, A026150_rec]
  ring

lemma S_rec (m : ℕ) : S (m+3) = 6 * S (m+2) + 12 * S (m+1) - 8 * S m := by
  simp only [S]
  exact_mod_cast S_rec_aux m

lemma b1 : (A002605 1 : ℤ) = 1 := rfl
lemma b2 : (A002605 2 : ℤ) = 2 := rfl
lemma b3 : (A002605 3 : ℤ) = 6 := rfl
lemma c0 : (A026150 0 : ℤ) = 1 := rfl
lemma c1 : (A026150 1 : ℤ) = 1 := rfl
lemma c2 : (A026150 2 : ℤ) = 4 := rfl

lemma S0 : S 0 = 1 := by unfold S; rw [b1, c0]; norm_cast
lemma S1 : S 1 = 2 := by unfold S; rw [b2, c1]; norm_cast
lemma S2 : S 2 = 24 := by unfold S; rw [b3, c2]; norm_cast

/-- The power series whose n-th coefficient is S n. -/
noncomputable def sP : PowerSeries ℚ := mk S

lemma coeff_sP (n : ℕ) : coeff n sP = S n := coeff_mk n S

/-- The denominator 1 - 6x - 12x^2 + 8x^3. -/
noncomputable def D : PowerSeries ℚ := (1 - 6 * X - 12 * X ^ 2 + 8 * X ^ 3)

lemma hD : D = C (1 : ℚ) - C 6 * X - C 12 * X ^ 2 + C 8 * X ^ 3 := by
  rw [D]; norm_cast

lemma h1 : D * sP = sP - C (6 : ℚ) * (X * sP) - C 12 * (X ^ 2 * sP) + C 8 * (X ^ 3 * sP) := by
  rw [hD, map_one]
  ring

lemma h2 : (1 - 4 * X : PowerSeries ℚ) = C (1 : ℚ) - C 4 * X := by
  norm_cast

/-- Key identity: (1 - 6x - 12x^2 + 8x^3) * sP = 1 - 4x, proved coefficient-wise. -/
lemma only_coeffs (n : ℕ) : coeff n (D * sP) = coeff n (1 - 4 * X) := by
  rw [h1, h2]
  rcases n with (_ | _ | _ | m)
  · simp only [map_sub, map_add, coeff_C_mul, coeff_sP, coeff_one, map_one, coeff_X_pow_mul',
      coeff_zero_X_mul, coeff_X]
    simp [S0]
  · simp only [map_sub, map_add, coeff_C_mul, coeff_sP, coeff_one, map_one, coeff_X_pow_mul',
      coeff_succ_X_mul, coeff_X]
    simp [S1, S0]
    norm_num
  · simp only [map_sub, map_add, coeff_C_mul, coeff_sP, coeff_one, map_one, coeff_X_pow_mul',
      coeff_succ_X_mul, coeff_X]
    simp [S2, S1, S0]
    norm_num
  · simp only [map_sub, map_add, coeff_C_mul, coeff_sP, coeff_one, map_one, coeff_X_pow_mul',
      coeff_succ_X_mul, coeff_X]
    simp [S_rec]
    ring

theorem D_sP : D * sP = 1 - 4 * X := PowerSeries.ext only_coeffs

lemma hcD : constantCoeff D = (1 : ℚ) := by
  rw [hD]; simp

theorem hinv : D * D⁻¹ = (1 : PowerSeries ℚ) :=
  PowerSeries.mul_inv_cancel D (by rw [hcD]; exact one_ne_zero)

theorem h3 : (1 - 4 * X : PowerSeries ℚ) * D⁻¹ = sP := by
  rw [← D_sP, mul_comm D sP, mul_assoc, hinv, mul_one]

theorem final : ∀ n : ℕ, a n = A002605 (n + 1) * A026150 n := by
  intro n
  show (a n : ℚ) = S n
  show coeff n ((1 - 4 * X) * D⁻¹) = S n
  rw [h3, coeff_sP]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a108476.main := by
  exact OMA.Aux.final
```
