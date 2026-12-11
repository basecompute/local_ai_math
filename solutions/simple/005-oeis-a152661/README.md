# 005 · A152661: Number of permutations of [n] for which the first two entries have the same parity (n>=2).

- **Problem id:** `oeis-a152661` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A152661
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a152661 (open at launch; first solved there 2026-11-27; reference proof 7 lines)
- **Exactly what the model saw:** [`problems/simple/005-oeis-a152661/`](../../../problems/simple/005-oeis-a152661/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: (-n+3)*a(n) + 2*(n-2)*a(n-1) + (n-1)*(n-2)*(n-3)*a(n-2) = 0. · Conjecture: a(n) = 2*A077613(n-1).

## Lean target

`OMA.S_oeis_a152661.main` in `OMAStatements.S_oeis_a152661`:

```lean
theorem main :
    (∀ t : ℕ, (-((t : ℤ) + 1)) * sameParity (t + 4) +
      2 * ((t : ℤ) + 2) * sameParity (t + 3) +
      ((t : ℤ) + 3) * ((t : ℤ) + 2) * ((t : ℤ) + 1) * sameParity (t + 2) = 0) ∧
    (∀ t : ℕ, sameParity (t + 2) = 2 * evenOddPairs (t + 1))
```

## Outcome

**Solved** on attempt 2 of 3 (27,109 output tokens, proof).

Totals over all attempts: 2 attempt(s), 250,033 output tokens, 11,646,250 total tokens, plus 2 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 200,019 | 259,997 | 11,083,747 | 97 | 98 | 1 |
| – | infra_error | 2,875 | 6,660 | 14,911 | 4 | 5 | 0 |
| – | infra_error | 20,030 | 34,760 | 211,206 | 15 | 14 | 0 |
| 2 | solved | 27,109 | 39,197 | 336,386 | 15 | 15 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a152661
import Mathlib

/-!
Mathar's two identities for A152661 (permutations of [n] whose first two
entries have the same parity), with A077613 given by `evenOddPairs`.

Both sequences are explicit: with `e = n/2` and `o = (n+1)/2`,

  sameParity n = (e(e-1) + o(o-1)) * (n-2)!,   evenOddPairs n = e * o * (n-1)!.

We first record their closed forms along the four residue patterns needed:

  sameParity (2k+2) = 2(k+1)k     * (2k)!,      sameParity (2k+3) = 2(k+1)^2 * (2k+1)!,
  sameParity (2k+4) = 2(k+1)(k+2) * (2k+2)!,    sameParity (2k+5) = 2(k+2)^2 * (2k+3)!,
  evenOddPairs (2k+1) = (k+1)k    * (2k)!,      evenOddPairs (2k+2) = (k+1)^2 * (2k+1)!.

Splitting the index into its even and odd case and pushing every factorial
down to a single one (`f2a`, `f2b`, `f2c`) turns both claims into polynomial
identities, discharged by `ring`.
-/

namespace OMA.Aux

open OMA.S_oeis_a152661

-- Factorial stepping rules, stated over ℤ.

lemma f2c (k : ℕ) :
    ((2 * k + 1).factorial : ℤ) = ((2 * k : ℤ) + 1) * ((2 * k).factorial : ℤ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

lemma f2a (k : ℕ) :
    ((2 * k + 2).factorial : ℤ) =
      ((2 * k : ℤ) + 2) * ((2 * k : ℤ) + 1) * ((2 * k).factorial : ℤ) := by
  rw [show (2 * k + 2 : ℕ) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

lemma f2b (k : ℕ) :
    ((2 * k + 3).factorial : ℤ) =
      ((2 * k : ℤ) + 3) * ((2 * k : ℤ) + 2) * ((2 * k + 1).factorial : ℤ) := by
  rw [show (2 * k + 3 : ℕ) = ((2 * k + 1) + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

-- Closed forms for `sameParity`.

lemma sp_2 (k : ℕ) :
    sameParity (2 * k + 2) = (2 * ((k : ℤ) + 1) * (k : ℤ)) * ((2 * k).factorial : ℤ) := by
  unfold sameParity
  dsimp only
  have h1 : (2 * k + 2) / 2 = k + 1 := by omega
  have h2 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
  have h3 : (2 * k + 2 - 2 : ℕ) = 2 * k := by omega
  rw [h1, h2, h3]
  push_cast
  ring

lemma sp_3 (k : ℕ) :
    sameParity (2 * k + 3) = (2 * ((k : ℤ) + 1) ^ 2) * ((2 * k + 1).factorial : ℤ) := by
  unfold sameParity
  dsimp only
  have h1 : (2 * k + 3) / 2 = k + 1 := by omega
  have h2 : (2 * k + 3 + 1) / 2 = k + 2 := by omega
  have h3 : (2 * k + 3 - 2 : ℕ) = 2 * k + 1 := by omega
  rw [h1, h2, h3]
  push_cast
  ring

lemma sp_4 (k : ℕ) :
    sameParity (2 * k + 4) =
      (2 * ((k : ℤ) + 1) * ((k : ℤ) + 2)) * ((2 * k + 2).factorial : ℤ) := by
  unfold sameParity
  dsimp only
  have h1 : (2 * k + 4) / 2 = k + 2 := by omega
  have h2 : (2 * k + 4 + 1) / 2 = k + 2 := by omega
  have h3 : (2 * k + 4 - 2 : ℕ) = 2 * k + 2 := by omega
  rw [h1, h2, h3]
  push_cast
  ring

lemma sp_5 (k : ℕ) :
    sameParity (2 * k + 5) = (2 * ((k : ℤ) + 2) ^ 2) * ((2 * k + 3).factorial : ℤ) := by
  unfold sameParity
  dsimp only
  have h1 : (2 * k + 5) / 2 = k + 2 := by omega
  have h2 : (2 * k + 5 + 1) / 2 = k + 3 := by omega
  have h3 : (2 * k + 5 - 2 : ℕ) = 2 * k + 3 := by omega
  rw [h1, h2, h3]
  push_cast
  ring

-- Closed forms for `evenOddPairs`.

lemma eop_1 (k : ℕ) :
    evenOddPairs (2 * k + 1) = ((k : ℤ) + 1) * (k : ℤ) * ((2 * k).factorial : ℤ) := by
  unfold evenOddPairs
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h3 : (2 * k + 1 - 1 : ℕ) = 2 * k := by omega
  rw [h1, h2, h3]
  push_cast
  ring

lemma eop_2 (k : ℕ) :
    evenOddPairs (2 * k + 2) = ((k : ℤ) + 1) ^ 2 * ((2 * k + 1).factorial : ℤ) := by
  unfold evenOddPairs
  have h1 : (2 * k + 2) / 2 = k + 1 := by omega
  have h2 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
  have h3 : (2 * k + 2 - 1 : ℕ) = 2 * k + 1 := by omega
  rw [h1, h2, h3]
  push_cast
  ring

-- Every index is even or odd, in the shape our closed forms expect.

lemma parity_split (t : ℕ) : (∃ k, t = 2 * k) ∨ (∃ k, t = 2 * k + 1) := by
  cases' Nat.even_or_odd t with h h
  · obtain ⟨k, rfl⟩ := h
    exact Or.inl ⟨k, by omega⟩
  · exact Or.inr h

-- Mathar's recurrence, for n = t + 4.

theorem part1 :
    (∀ t : ℕ, (-((t : ℤ) + 1)) * sameParity (t + 4) +
      2 * ((t : ℤ) + 2) * sameParity (t + 3) +
      ((t : ℤ) + 3) * ((t : ℤ) + 2) * ((t : ℤ) + 1) * sameParity (t + 2) = 0) := by
  intro t
  rcases parity_split t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [sp_4, sp_3, sp_2, f2a, f2c]
    push_cast
    ring
  · rw [show (2 * k + 1 + 4 : ℕ) = 2 * k + 5 by omega,
      show (2 * k + 1 + 3 : ℕ) = 2 * k + 4 by omega,
      show (2 * k + 1 + 2 : ℕ) = 2 * k + 3 by omega,
      sp_5, sp_4, sp_3, f2b, f2a, f2c]
    push_cast
    ring

-- A152661 = 2 * A077613, for n = t + 2.

theorem part2 : ∀ t : ℕ, sameParity (t + 2) = 2 * evenOddPairs (t + 1) := by
  intro t
  rcases parity_split t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [sp_2, eop_1]
    ring
  · rw [show (2 * k + 1 + 2 : ℕ) = 2 * k + 3 by omega,
      show (2 * k + 1 + 1 : ℕ) = 2 * k + 2 by omega,
      sp_3, eop_2]
    ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a152661.main :=
  ⟨OMA.Aux.part1, OMA.Aux.part2⟩
```
