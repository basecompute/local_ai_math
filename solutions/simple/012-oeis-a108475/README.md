# 012 · A108475: Expansion of (1-3*x) / (1-5*x-5*x^2+x^3).

- **Problem id:** `oeis-a108475` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A108475
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a108475 (open at launch; first solved there 2026-11-27; reference proof 9 lines)
- **Exactly what the model saw:** [`problems/simple/012-oeis-a108475/`](../../../problems/simple/012-oeis-a108475/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: a(n) = A000129(n+1)*A001333(n).

## Lean target

`OMA.S_oeis_a108475.main` in `OMAStatements.S_oeis_a108475`:

```lean
theorem main : ∀ n : ℕ, a n = pell (n + 1) * pellLucas n
```

## Outcome

**Solved** on attempt 1 of 3 (85,993 output tokens, proof).

Totals over all attempts: 1 attempt(s), 85,993 output tokens, 2,366,121 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 85,993 | 132,032 | 2,366,121 | 39 | 39 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a108475

open OMA.S_oeis_a108475 PowerSeries

namespace OMA.Aux

noncomputable def den : PowerSeries ℚ := 1 - 5 * X - 5 * X ^ 2 + X ^ 3
noncomputable def num : PowerSeries ℚ := 1 - 3 * X

lemma den_eq : den = (1 : PowerSeries ℚ) - C 5 * X - C 5 * X ^ 2 + X ^ 3 := rfl
lemma num_eq : num = (1 : PowerSeries ℚ) - C 3 * X := rfl

lemma coeff_X_mul' (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * f) = ite (1 ≤ n) (coeff (n - 1) f) 0 := by
  simpa using coeff_X_pow_mul' (p := f) (n := 1) (d := n)

lemma coeff_X2_mul' (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X ^ 2 * f) = ite (2 ≤ n) (coeff (n - 2) f) 0 := by
  simpa using coeff_X_pow_mul' (p := f) (n := 2) (d := n)

lemma coeff_X3_mul' (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X ^ 3 * f) = ite (3 ≤ n) (coeff (n - 3) f) 0 := by
  simpa using coeff_X_pow_mul' (p := f) (n := 3) (d := n)

lemma mul_left_den (f : PowerSeries ℚ) :
    den * f = f - C 5 * (X * f) - C 5 * (X ^ 2 * f) + X ^ 3 * f := by
  rw [den_eq]
  simp only [add_mul, sub_mul, one_mul, mul_assoc]

lemma coeff_mul_den (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (f * den) =
      coeff n f - (5 : ℚ) * ite (1 ≤ n) (coeff (n - 1) f) 0
        - (5 : ℚ) * ite (2 ≤ n) (coeff (n - 2) f) 0 + ite (3 ≤ n) (coeff (n - 3) f) 0 := by
  rw [mul_comm, mul_left_den]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_mul', coeff_X2_mul', coeff_X3_mul']

lemma coeff_num (n : ℕ) :
    coeff n num = if n = 0 then (1 : ℚ) else if n = 1 then (-3 : ℚ) else 0 := by
  rw [num_eq]
  rcases n with _|_|k
  · simp
  · simp
  · simp

lemma coeff_den_zero : coeff 0 den = (1 : ℚ) := by
  rw [den_eq]
  simp

lemma den_unit : constantCoeff den ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_den_zero]
  norm_num

/-- A000129(n+1) * A001333(n), as an integer sequence. -/
def bseq : ℕ → ℤ := fun n => pell (n + 1) * pellLucas n

lemma pell_rec : ∀ m, pell (m + 2) = 2 * pell (m + 1) + pell m := fun _ => rfl

lemma pellLucas_rec : ∀ m, pellLucas (m + 2) = 2 * pellLucas (m + 1) + pellLucas m := fun _ => rfl

def pf : ℕ → ℤ := fun k => pell (k + 1)
def pg : ℕ → ℤ := fun k => pellLucas k

lemma prod_rec {f g : ℕ → ℤ} (hf : ∀ m, f (m + 2) = 2 * f (m + 1) + f m)
    (hg : ∀ m, g (m + 2) = 2 * g (m + 1) + g m) (n : ℕ) :
    f (n + 3) * g (n + 3) = 5 * (f (n + 2) * g (n + 2)) + 5 * (f (n + 1) * g (n + 1)) - f n * g n := by
  have e1 : f (n + 2) = 2 * f (n + 1) + f n := hf n
  have e2 : g (n + 2) = 2 * g (n + 1) + g n := hg n
  have e3 : f (n + 3) = 2 * f (n + 2) + f (n + 1) := hf (n + 1)
  have e4 : g (n + 3) = 2 * g (n + 2) + g (n + 1) := hg (n + 1)
  rw [e3, e4, e1, e2]
  ring

lemma pf_rec : ∀ m, pf (m + 2) = 2 * pf (m + 1) + pf m := fun m => pell_rec (m + 1)
lemma pg_rec : ∀ m, pg (m + 2) = 2 * pg (m + 1) + pg m := fun m => pellLucas_rec m

lemma bseq_rec : ∀ n : ℕ, bseq (n + 3) = 5 * bseq (n + 2) + 5 * bseq (n + 1) - bseq n := by
  intro n
  simpa [bseq, pf, pg] using prod_rec pf_rec pg_rec n

noncomputable def S : PowerSeries ℚ := mk (fun n => (bseq n : ℚ))

lemma coeff_S (n : ℕ) : coeff n S = (bseq n : ℚ) := by
  simp [S]

lemma sd_zero : coeff 0 (S * den) = coeff 0 num := by
  rw [coeff_mul_den, coeff_num]
  simp only [coeff_S]
  push_cast
  norm_cast

lemma sd_one : coeff 1 (S * den) = coeff 1 num := by
  rw [coeff_mul_den, coeff_num]
  simp only [coeff_S]
  push_cast
  norm_cast

lemma sd_two : coeff 2 (S * den) = coeff 2 num := by
  rw [coeff_mul_den, coeff_num]
  simp only [coeff_S]
  push_cast
  norm_cast

lemma sd_big (k : ℕ) : coeff (k + 3) (S * den) = coeff (k + 3) num := by
  have h1 : (1 : ℕ) ≤ k + 3 := by omega
  have h2 : (2 : ℕ) ≤ k + 3 := by omega
  have h3 : (3 : ℕ) ≤ k + 3 := by omega
  have hn : coeff (k + 3) num = (0 : ℚ) := by
    rw [coeff_num]
    simp
  rw [hn, coeff_mul_den, if_pos h1, if_pos h2, if_pos h3]
  rw [show (k + 3 : ℕ) - 1 = k + 2 from by omega,
    show (k + 3 : ℕ) - 2 = k + 1 from by omega,
    show (k + 3 : ℕ) - 3 = k from by omega]
  have c3 : coeff (k + 3) S = (bseq (k + 3) : ℚ) := coeff_S (k + 3)
  have c2 : coeff (k + 2) S = (bseq (k + 2) : ℚ) := coeff_S (k + 2)
  have c1 : coeff (k + 1) S = (bseq (k + 1) : ℚ) := coeff_S (k + 1)
  have c0 : coeff k S = (bseq k : ℚ) := coeff_S k
  rw [c3, c2, c1, c0]
  rw [bseq_rec k]
  push_cast
  ring

theorem S_mul_den : S * den = num := by
  apply ext
  intro n
  rcases n with _|_|_|k
  · exact sd_zero
  · exact sd_one
  · exact sd_two
  · exact sd_big k

theorem S_eq : S = num * den⁻¹ := by
  rw [← S_mul_den, mul_assoc, PowerSeries.mul_inv_cancel den den_unit, mul_one]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a108475.main := by
  intro n
  have h1 : a n = coeff n (OMA.Aux.num * OMA.Aux.den⁻¹) := rfl
  rw [h1, ← OMA.Aux.S_eq, OMA.Aux.coeff_S]
  simp [OMA.Aux.bseq, Int.cast_mul]
```
