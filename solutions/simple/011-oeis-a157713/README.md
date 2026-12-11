# 011 · A157713: a(n) = (2*n+1)!*(2*n-2)!/((n-1)!*(n!)^2*6).

- **Problem id:** `oeis-a157713` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A157713
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a157713 (open at launch; first solved there 2026-11-27; reference proof 8 lines)
- **Exactly what the model saw:** [`problems/simple/011-oeis-a157713/`](../../../problems/simple/011-oeis-a157713/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: n*a(n) -4*(2*n+1)*(2*n-3)*a(n-1)=0.

## Lean target

`OMA.S_oeis_a157713.main` in `OMAStatements.S_oeis_a157713`:

```lean
theorem main : ∀ n : ℕ, 2 ≤ n → (n : ℚ) * a n - 4 * (2 * n + 1) * (2 * n - 3) * a (n - 1) = 0
```

## Outcome

**Solved** on attempt 1 of 3 (38,086 output tokens, proof).

Totals over all attempts: 1 attempt(s), 38,086 output tokens, 459,464 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 38,086 | 51,714 | 459,464 | 18 | 20 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a157713
import Mathlib

/-!
Mathar's recurrence for A157713:  n * a n = 4 * (2n+1) * (2n-3) * a (n-1)  for n ≥ 2.

Proof sketch: write n = m + 2, expand a (m+2) and a (m+1) in terms of the three
factorials (2m+3)!, (2m)!, m! (using k! = (k+2)(k+1)·(k)! shifts), clear the
denominators and finish by a polynomial identity in ℚ.
-/

namespace OMA.Aux

lemma f2 (k : ℕ) : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
  rw [show k + 2 = k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  simp [mul_assoc]

lemma a_succ1 (m : ℕ) :
    OMA.S_oeis_a157713.a (m + 1) =
      ((2 * m + 3).factorial * (2 * m).factorial : ℚ) /
        ((m.factorial : ℚ) * ((m + 1).factorial : ℚ) ^ 2 * 6) := by
  unfold OMA.S_oeis_a157713.a
  rw [show (2 * (m + 1) + 1 : ℕ) = 2 * m + 3 by omega, show (2 * (m + 1) - 2 : ℕ) = 2 * m by omega,
    show (m + 1 - 1 : ℕ) = m by omega]

lemma a_succ2 (m : ℕ) :
    OMA.S_oeis_a157713.a (m + 2) =
      ((2 * m + 5).factorial * (2 * m + 2).factorial : ℚ) /
        (((m + 1).factorial : ℚ) * ((m + 2).factorial : ℚ) ^ 2 * 6) := by
  rw [show (m + 2 : ℕ) = (m + 1) + 1 by omega, a_succ1 (m + 1)]
  rw [show (2 * (m + 1) + 3 : ℕ) = 2 * m + 5 by omega, show (2 * (m + 1) : ℕ) = 2 * m + 2 by omega,
    show (m + 1) + 1 = m + 2 by omega]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a157713.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show (m + 2) - 1 = m + 1 by omega, OMA.Aux.a_succ2, OMA.Aux.a_succ1]
  have h1 : ((2 * m + 5 : ℕ).factorial : ℚ) =
      (2 * m + 5 : ℚ) * (2 * m + 4) * ((2 * m + 3).factorial : ℚ) := by
    exact_mod_cast OMA.Aux.f2 (2 * m + 3)
  have h2 : ((2 * m + 2 : ℕ).factorial : ℚ) =
      (2 * m + 2 : ℚ) * (2 * m + 1) * ((2 * m).factorial : ℚ) := by
    exact_mod_cast OMA.Aux.f2 (2 * m)
  have h3 : (((m + 2 : ℕ)).factorial : ℚ) = (m + 2 : ℚ) * (m + 1) * (m.factorial : ℚ) := by
    exact_mod_cast OMA.Aux.f2 m
  have h4 : (((m + 1 : ℕ)).factorial : ℚ) = (m + 1 : ℚ) * (m.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ m
  rw [h1, h2, h3, h4]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring
```
