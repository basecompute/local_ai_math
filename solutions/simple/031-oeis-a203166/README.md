# 031 · A203166: (n-1)-st elementary symmetric function of the first n terms of (1,2,3,4,5,1,2,3,4,5,...)=A010884.

- **Problem id:** `oeis-a203166` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A203166
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a203166 (open at launch; first solved there 2026-11-28; reference proof 15 lines)
- **Exactly what the model saw:** [`problems/simple/031-oeis-a203166/`](../../../problems/simple/031-oeis-a203166/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: G.f. x*(1+3*x+11*x^2+50*x^3+274*x^4+154*x^5+188*x^6+324*x^7+576*x^8) / (-1+120*x^5)^2 with a(n) = 240*a(n-5) -14400*a(n-10).

## Lean target

`OMA.S_oeis_a203166.main` in `OMAStatements.S_oeis_a203166`:

```lean
theorem main :
    (∀ n : ℕ, 10 < n → a n = 240 * a (n-5) - 14400 * a (n-10)) ∧
    ((1 - C 120 * X^5 : ℤ⟦X⟧)^2 * mk a = X^1 + C 3 * X^2 + C 11 * X^3 + C 50 * X^4 + C 274 * X^5 + C 154 * X^6 + C 188 * X^7 + C 324 * X^8 + C 576 * X^9)
```

## Outcome

**Solved** on attempt 1 of 3 (138,632 output tokens, proof).

Totals over all attempts: 1 attempt(s), 180,174 output tokens, 6,458,212 total tokens, plus 3 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| – | infra_error | 41,542 | 50,301 | 185,539 | 12 | 13 | 0 |
| – | infra_error | 0 | 0 | 0 | 1 | 0 | 0 |
| – | infra_error | 0 | 0 | 0 | 1 | 0 | 0 |
| 1 | solved | 138,632 | 297,241 | 6,272,673 | 73 | 73 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a203166
import Mathlib.Tactic

namespace OMA.Aux

open PowerSeries
open OMA.S_oeis_a203166

lemma p_fst (n : ℕ) : (products (n+1)).1 = (products n).1 * digit n := rfl
lemma p_snd (n : ℕ) : (products (n+1)).2 = (products n).2 * digit n + (products n).1 := rfl

lemma dig5 (n : ℕ) : digit (n + 5) = digit n := by
  have : (n + 5) % 5 = n % 5 := by omega
  unfold digit; rw [this]

lemma key (n : ℕ) :
    (products (n+5)).1 = 120 * (products n).1 ∧
    (products (n+5)).2 = 120 * (products n).2 + 274 * (products n).1 := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : n + 6 = (n + 5) + 1 := by omega
    refine ⟨by
      show (products (n+6)).1 = 120 * (products (n+1)).1
      rw [e1, p_fst, h1, dig5]
      rw [p_fst]
      ring, by
      show (products (n+6)).2 = 120 * (products (n+1)).2 + 274 * (products (n+1)).1
      rw [e1, p_snd, h1, h2, dig5]
      rw [p_snd, p_fst]
      ring⟩

lemma rec10 (n : ℕ) : a (n+10) = 240 * a (n+5) - 14400 * a n := by
  obtain ⟨h1, h2⟩ := key n
  obtain ⟨_, h3⟩ := key (n+5)
  have h4 : (products (n+10)).2 = 120 * (products (n+5)).2 + 274 * (products (n+5)).1 := by
    have : n + 10 = (n + 5) + 5 := by omega
    rw [this]
    exact h3
  show (products (n+10)).2 = 240 * (products (n+5)).2 - 14400 * (products n).2
  rw [h4, h1, h2]
  ring

lemma part1 : ∀ n : ℕ, 10 < n → a n = 240 * a (n-5) - 14400 * a (n-10) := by
  intro n hn
  have h : a ((n-10)+10) = 240 * a ((n-10)+5) - 14400 * a (n-10) := rec10 (n-10)
  have h1 : (n-10)+10 = n := Nat.sub_add_cancel (by omega : 10 ≤ n)
  have h2 : (n-10)+5 = n-5 := by omega
  rw [h1, h2] at h
  exact h

lemma hc240 : C (120:ℤ) * X^5 + C (120:ℤ) * X^5 = C (240:ℤ) * X^5 := by
  have h : C (120:ℤ) + C (120:ℤ) = C (240:ℤ) := by
    rw [← map_add, show (120 : ℤ) + 120 = 240 by norm_num]
  rw [← h]
  ring

lemma hc14400 : C (120:ℤ) * C (120:ℤ) = C (14400:ℤ) := by
  rw [← map_mul, show (120 : ℤ) * 120 = 14400 by norm_num]

lemma hx10 : (X : ℤ⟦X⟧)^5 * X^5 = X^(10 : ℕ) := by
  rw [← pow_add]

lemma sq : (1 - C 120 * X^5 : ℤ⟦X⟧)^2 = 1 - C 240 * X^5 + C 14400 * X^10 := by
  rw [show (1 - C (120:ℤ) * X^5)^2
        = 1 - (C (120:ℤ)*X^5 + C (120:ℤ)*X^5) + (C (120:ℤ)*C (120:ℤ)) * (X^5*X^5) from by ring]
  rw [hc240, hc14400, hx10]

abbrev rhs (n : ℕ) : ℤ :=
  (if n = 1 then (1:ℤ) else 0) + (if n = 2 then 3 else 0) + (if n = 3 then 11 else 0)
  + (if n = 4 then 50 else 0) + (if n = 5 then 274 else 0) + (if n = 6 then 154 else 0)
  + (if n = 7 then 188 else 0) + (if n = 8 then 324 else 0) + (if n = 9 then 576 else 0)

lemma coeff_RHS (n : ℕ) :
    coeff n (X^1 + C 3 * X^2 + C 11 * X^3 + C 50 * X^4 + C 274 * X^5 + C 154 * X^6
        + C 188 * X^7 + C 324 * X^8 + C 576 * X^9) = rhs n := by
  simp only [map_add, coeff_X_pow, coeff_C_mul_X_pow]

lemma rhs_gt (n : ℕ) (h : 10 ≤ n) : rhs n = 0 := by
  unfold rhs; omega

lemma lhs_eq (n : ℕ) (h : 11 ≤ n) :
    a n - (if 5 ≤ n then (240 : ℤ) * a (n - 5) else 0)
        + (if 10 ≤ n then (14400 : ℤ) * a (n - 10) else 0) = 0 := by
  have h5 : (5 : ℕ) ≤ n := by omega
  have h10 : (10 : ℕ) ≤ n := by omega
  rw [if_pos h5, if_pos h10, part1 n (by omega : 10 < n)]
  ring

lemma coeff_lhs (n : ℕ) :
    coeff n ((1 - C 120 * X^5)^2 * mk a)
    = a n - (if 5 ≤ n then (240 : ℤ) * a (n - 5) else 0)
        + (if 10 ≤ n then (14400 : ℤ) * a (n - 10) else 0) := by
  rw [sq]
  have hmul : (1 - C (240:ℤ) * X^5 + C (14400:ℤ) * X^10) * mk a
      = mk a - (C (240:ℤ) * X^5 * mk a) + (C (14400:ℤ) * X^10 * mk a) := by ring
  rw [hmul, map_add, map_sub, coeff_mk]
  have B : coeff n (C (240:ℤ) * X^5 * mk a) = (if 5 ≤ n then (240 : ℤ) * a (n-5) else 0) := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_mk, mul_ite, mul_zero]
  have C2 : coeff n (C (14400:ℤ) * X^10 * mk a) = (if 10 ≤ n then (14400 : ℤ) * a (n-10) else 0) := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_mk, mul_ite, mul_zero]
  rw [B, C2]

lemma small : ∀ n : ℕ, n ≤ 10 →
    a n - (if 5 ≤ n then (240 : ℤ) * a (n - 5) else 0)
        + (if 10 ≤ n then (14400 : ℤ) * a (n - 10) else 0) = rhs n := by
  intro n hn
  interval_cases n <;> decide

lemma part2 :
    (1 - C 120 * X^5 : ℤ⟦X⟧)^2 * mk a = X^1 + C 3 * X^2 + C 11 * X^3 + C 50 * X^4
      + C 274 * X^5 + C 154 * X^6 + C 188 * X^7 + C 324 * X^8 + C 576 * X^9 := by
  refine PowerSeries.ext (fun n => ?_)
  rw [coeff_lhs, coeff_RHS]
  rcases (by omega : n ≤ 10 ∨ 11 ≤ n) with h | h
  · exact small n h
  · rw [rhs_gt n (by omega : 10 ≤ n), lhs_eq n h]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a203166.main :=
  ⟨Aux.part1, Aux.part2⟩
```
