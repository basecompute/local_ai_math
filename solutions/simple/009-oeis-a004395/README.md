# 009 · A004395: Ratios of successive terms are 1,1,2,3,3,4,5,5,6,7,7,...

- **Problem id:** `oeis-a004395` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A004395
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a004395 (open at launch; first solved there 2026-11-28; reference proof 8 lines)
- **Exactly what the model saw:** [`problems/simple/009-oeis-a004395/`](../../../problems/simple/009-oeis-a004395/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture D-finite with recurrence 243*a(n) -216*a(n-1) +54*(-2*n+3)*a(n-2) +6*(-12*n^3+60*n^2-87*n+28)*a(n-3) +4*(2*n-5)*(2*n-7)*(n-3)*a(n-4)=0.

## Lean target

`OMA.S_oeis_a004395.main` in `OMAStatements.S_oeis_a004395`:

```lean
theorem main : ∀ n : ℕ, 4 ≤ n →
    243 * a n - 216 * a (n - 1) + 54 * (-2 * (n : ℤ) + 3) * a (n - 2) +
      6 * (-12 * (n : ℤ) ^ 3 + 60 * (n : ℤ) ^ 2 - 87 * n + 28) * a (n - 3) +
      4 * (2 * (n : ℤ) - 5) * (2 * (n : ℤ) - 7) * ((n : ℤ) - 3) * a (n - 4) = 0
```

## Outcome

**Solved** on attempt 1 of 3 (132,571 output tokens, proof).

Totals over all attempts: 1 attempt(s), 132,571 output tokens, 8,409,216 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 132,571 | 204,965 | 8,409,216 | 97 | 97 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a004395

open BigOperators Nat Int

/-!
# Mathar's recurrence for A004395

The sequence is `a 0 = 1`, `a (k + 1) = a k * floor ((2k + 3) / 3)`, so the successive ratios
`floor ((2k+3)/3)` are `1, 1, 2, 3, 3, 4, 5, 5, 6, 7, 7, ...`.  Writing `k = 3 j + r` shows

* `r = 0`, `r = 1` give the ratio `2 j + 1` (each odd number occurs twice),
* `r = 2` gives `2 j + 2`.

To verify the fourth order recurrence for every `n >= 4` we split according to `n % 3`.  In each
residue class the four terms `a (n-3), a (n-2), a (n-1), a n` are explicit integer polynomial
multiples of `a (n-4)`, and the left hand side collapses to the zero polynomial in the remaining
parameter, which `ring` checks.
-/

namespace OMA.Aux

abbrev a := OMA.S_oeis_a004395.a

/-- One step of the recursion, with the ratio written in front. -/
theorem asuc (k : ℕ) : a (k + 1) = (((2 * k + 3) / 3 : ℕ) : ℤ) * a k := by
  rw [show a (k + 1) = a k * (((2 * k + 3) / 3 : ℕ) : ℤ) from rfl, mul_comm]

-- The ratio `floor ((2k+3)/3)` along the three residue classes of `k` modulo 3.
theorem d0 (m : ℕ) : (2 * (3 * m) + 3) / 3 = 2 * m + 1 := by omega
theorem d1 (m : ℕ) : (2 * (3 * m + 1) + 3) / 3 = 2 * m + 1 := by omega
theorem d2 (m : ℕ) : (2 * (3 * m + 2) + 3) / 3 = 2 * m + 2 := by omega
theorem d3 (m : ℕ) : (2 * (3 * m + 3) + 3) / 3 = 2 * m + 3 := by omega
theorem d4 (m : ℕ) : (2 * (3 * m + 4) + 3) / 3 = 2 * m + 3 := by omega
theorem d5 (m : ℕ) : (2 * (3 * m + 5) + 3) / 3 = 2 * m + 4 := by omega

theorem main_proof : ∀ n : ℕ, 4 ≤ n →
    243 * a n - 216 * a (n - 1) + 54 * (-2 * (n : ℤ) + 3) * a (n - 2) +
      6 * (-12 * (n : ℤ) ^ 3 + 60 * (n : ℤ) ^ 2 - 87 * n + 28) * a (n - 3) +
      4 * (2 * (n : ℤ) - 5) * (2 * (n : ℤ) - 7) * ((n : ℤ) - 3) * a (n - 4) = 0 := by
  intro n hn
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h
  · -- n = 3 * m + 6
    obtain ⟨m, hm⟩ : ∃ m, n = 3 * m + 6 := ⟨n / 3 - 2, by omega⟩
    subst hm
    rw [show (3 * m + 6 : ℕ) - 1 = 3 * m + 5 by omega,
      show (3 * m + 6 : ℕ) - 2 = 3 * m + 4 by omega,
      show (3 * m + 6 : ℕ) - 3 = 3 * m + 3 by omega,
      show (3 * m + 6 : ℕ) - 4 = 3 * m + 2 by omega]
    have hA : a (3 * m + 3) = ((2 : ℤ) * m + 2) * a (3 * m + 2) := by
      rw [show (3 * m + 3 : ℕ) = (3 * m + 2) + 1 by omega, asuc, d2]
      norm_cast
    have hB : a (3 * m + 4) = ((2 : ℤ) * m + 3) * a (3 * m + 3) := by
      rw [show (3 * m + 4 : ℕ) = (3 * m + 3) + 1 by omega, asuc, d3]
      norm_cast
    have hC : a (3 * m + 5) = ((2 : ℤ) * m + 3) * a (3 * m + 4) := by
      rw [show (3 * m + 5 : ℕ) = (3 * m + 4) + 1 by omega, asuc, d4]
      norm_cast
    have hD : a (3 * m + 6) = ((2 : ℤ) * m + 4) * a (3 * m + 5) := by
      rw [show (3 * m + 6 : ℕ) = (3 * m + 5) + 1 by omega, asuc, d5]
      norm_cast
    rw [hD, hC, hB, hA]
    push_cast
    ring
  · -- n = 3 * m + 4
    obtain ⟨m, hm⟩ : ∃ m, n = 3 * m + 4 := ⟨n / 3 - 1, by omega⟩
    subst hm
    rw [show (3 * m + 4 : ℕ) - 1 = 3 * m + 3 by omega,
      show (3 * m + 4 : ℕ) - 2 = 3 * m + 2 by omega,
      show (3 * m + 4 : ℕ) - 3 = 3 * m + 1 by omega,
      show (3 * m + 4 : ℕ) - 4 = 3 * m by omega]
    have hA : a (3 * m + 1) = ((2 : ℤ) * m + 1) * a (3 * m) := by
      rw [show (3 * m + 1 : ℕ) = (3 * m) + 1 by omega, asuc, d0]
      norm_cast
    have hB : a (3 * m + 2) = ((2 : ℤ) * m + 1) * a (3 * m + 1) := by
      rw [show (3 * m + 2 : ℕ) = (3 * m + 1) + 1 by omega, asuc, d1]
      norm_cast
    have hC : a (3 * m + 3) = ((2 : ℤ) * m + 2) * a (3 * m + 2) := by
      rw [show (3 * m + 3 : ℕ) = (3 * m + 2) + 1 by omega, asuc, d2]
      norm_cast
    have hD : a (3 * m + 4) = ((2 : ℤ) * m + 3) * a (3 * m + 3) := by
      rw [show (3 * m + 4 : ℕ) = (3 * m + 3) + 1 by omega, asuc, d3]
      norm_cast
    rw [hD, hC, hB, hA]
    push_cast
    ring
  · -- n = 3 * m + 5
    obtain ⟨m, hm⟩ : ∃ m, n = 3 * m + 5 := ⟨n / 3 - 1, by omega⟩
    subst hm
    rw [show (3 * m + 5 : ℕ) - 1 = 3 * m + 4 by omega,
      show (3 * m + 5 : ℕ) - 2 = 3 * m + 3 by omega,
      show (3 * m + 5 : ℕ) - 3 = 3 * m + 2 by omega,
      show (3 * m + 5 : ℕ) - 4 = 3 * m + 1 by omega]
    have hA : a (3 * m + 2) = ((2 : ℤ) * m + 1) * a (3 * m + 1) := by
      rw [show (3 * m + 2 : ℕ) = (3 * m + 1) + 1 by omega, asuc, d1]
      norm_cast
    have hB : a (3 * m + 3) = ((2 : ℤ) * m + 2) * a (3 * m + 2) := by
      rw [show (3 * m + 3 : ℕ) = (3 * m + 2) + 1 by omega, asuc, d2]
      norm_cast
    have hC : a (3 * m + 4) = ((2 : ℤ) * m + 3) * a (3 * m + 3) := by
      rw [show (3 * m + 4 : ℕ) = (3 * m + 3) + 1 by omega, asuc, d3]
      norm_cast
    have hD : a (3 * m + 5) = ((2 : ℤ) * m + 3) * a (3 * m + 4) := by
      rw [show (3 * m + 5 : ℕ) = (3 * m + 4) + 1 by omega, asuc, d4]
      norm_cast
    rw [hD, hC, hB, hA]
    push_cast
    ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a004395.main :=
  OMA.Aux.main_proof
```
