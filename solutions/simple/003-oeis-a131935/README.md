# 003 · A131935: a(n) is the number of Khalimsky-continuous functions with four-point codomain and an n-point range.

- **Problem id:** `oeis-a131935` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A131935
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a131935 (open at launch; first solved there 2026-11-28; reference proof 6 lines)
- **Exactly what the model saw:** [`problems/simple/003-oeis-a131935/`](../../../problems/simple/003-oeis-a131935/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjectures from Colin Barker, Jan 13 2018: G.f.: x*(4 + 3*x - 4*x^2 - x^3) / (1 - x - 3*x^2 + x^3 + x^4). a(n) = a(n-1) + 3*a(n-2) - a(n-3) - a(n-4) for n>4. [Since we have an explicit set of recurrences that produce a(n), it should be straightforward to prove these conjectures. - N. J. A. Sloane, Jan 14 2018]

## Lean target

`OMA.S_oeis_a131935.main` in `OMAStatements.S_oeis_a131935`:

```lean
theorem main :
    (∀ n : Nat, 1 ≤ n →
      a (n + 4) + a (n + 1) + a n = a (n + 3) + 3 * a (n + 2)) ∧
    (∀ n : Nat,
      productCoeff (fun k => (a k : Int)) [1, -1, -3, 1, 1] n = numeratorCoeff n)
```

## Outcome

**Solved** on attempt 1 of 3 (51,728 output tokens, proof).

Totals over all attempts: 1 attempt(s), 51,728 output tokens, 951,943 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 51,728 | 72,311 | 951,943 | 29 | 29 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a131935
import Mathlib

/-!
Barker's conjectures for OEIS A131935, proved from Samieinia's endpoint recurrences.

`state k = (b, s)` records the parity flag `b` of the interval length and the four
endpoint counts `s = ⟨a, b, c, d⟩` of Khalimsky-continuous maps onto an interval of
length `k+1`; `a (k+1)` is the sum `s.total` of those four numbers.  One step toggles
the flag and applies `oddToEven` (odd length) or `evenToOdd` (even length).

Key lemma `step'`: along *any* trajectory of `advance`, the five consecutive totals
`u₀, …, u₄` satisfy `u₄ + u₁ + u₀ = u₄₋₁... ` (more precisely
`u₄ + u₁ + u₀ = u₃ + 3 * u₂`).  This is a linear identity in the four coordinates of
`s`, verified by `simp`/`omega` for both values of the flag, and it gives both
conjectures:

* part 1 is `step'` read at `k = n-1`, and
* part 2 unfolds `productCoeff (a ·) [1,-1,-3,1,1] n` to
  `a n - a (n-1) - 3 * a (n-2) + a (n-3) + a (n-4)`, which is `numeratorCoeff n`:
  the five small values `a 0 = 0, a 1 = 4, a 2 = 7, a 3 = 15, a 4 = 31` give the
  numerator, and for `n ≥ 5` the recurrence makes the combination vanish.
-/

open OMA.S_oeis_a131935

namespace OMA.Aux

/-- Two consecutive steps, started at an odd length: Barker's relation on the totals. -/
theorem idA (s : Endpoints) :
    (evenToOdd (oddToEven (evenToOdd (oddToEven s)))).total + (oddToEven s).total + s.total
      = (oddToEven (evenToOdd (oddToEven s))).total + 3 * (evenToOdd (oddToEven s)).total := by
  cases s with
  | mk p q r h => simp [Endpoints.total, oddToEven, evenToOdd]; omega

/-- Two consecutive steps, started at an even length: Barker's relation on the totals. -/
theorem idB (s : Endpoints) :
    (oddToEven (evenToOdd (oddToEven (evenToOdd s)))).total + (evenToOdd s).total + s.total
      = (evenToOdd (oddToEven (evenToOdd s))).total + 3 * (oddToEven (evenToOdd s)).total := by
  cases s with
  | mk p q r h => simp [Endpoints.total, oddToEven, evenToOdd]; omega

/-- Along the trajectory of `advance`, five consecutive totals satisfy
Barker's relation `u₄ + u₁ + u₀ = u₃ + 3 * u₂`. -/
theorem step' (p : Bool × Endpoints) :
    ((advance (advance (advance (advance p))))).2.total + (advance p).2.total + p.2.total
      = ((advance (advance (advance p)))).2.total + 3 * ((advance (advance p))).2.total := by
  cases p with
  | mk b s => cases b <;> simp [advance, idA, idB]

/-- The same, phrased with `state`. -/
theorem step (k : ℕ) :
    (state (k+4)).2.total + (state (k+1)).2.total + (state k).2.total
      = (state (k+3)).2.total + 3 * (state (k+2)).2.total :=
  show (advance (advance (advance (advance (state k))))).2.total
       + (advance (state k)).2.total + (state k).2.total
      = (advance (advance (advance (state k)))).2.total
       + 3 * (advance (advance (state k))).2.total from
    step' (state k)

/-- `a (k+1)` is the total number of endpoint counts of the interval of length `k+1`. -/
theorem a_eq (k : ℕ) : a (k+1) = (state k).2.total := rfl

/-- Barker's recurrence, first conjecture. -/
theorem main_left : ∀ n : ℕ, 1 ≤ n →
    a (n + 4) + a (n + 1) + a n = a (n + 3) + 3 * a (n + 2) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  show a (j+5) + a (j+2) + a (j+1) = a (j+4) + 3 * a (j+3)
  simp only [a_eq]
  exact step j

/-- One unfolding step of `productCoeff`. -/
theorem pc_cons (s : Nat → Int) (c : Int) (cs : List Int) (n : ℕ) :
    productCoeff s (c :: cs) (n+1) = c * s (n+1) + productCoeff s cs n := rfl

theorem pc_nil (s : Nat → Int) (n : ℕ) : productCoeff s [] n = 0 := rfl

/-- The denominator `1 - X - 3X² + X³ + X⁴` acting on the coefficients. -/
theorem pc_unfold (m : ℕ) :
    productCoeff (fun k => (a k : Int)) [1, -1, -3, 1, 1] (m+5)
      = (a (m+5) : Int) - (a (m+4) : Int) - 3 * (a (m+3) : Int)
        + (a (m+2) : Int) + (a (m+1) : Int) := by
  have h1 : productCoeff (fun k => (a k : Int)) [1, -1, -3, 1, 1] (m+5)
      = (1 : Int) * (a (m+5) : Int) + productCoeff (fun k => (a k : Int)) [-1, -3, 1, 1] (m+4) :=
    pc_cons _ 1 _ _
  have h2 : productCoeff (fun k => (a k : Int)) [-1, -3, 1, 1] (m+4)
      = (-1 : Int) * (a (m+4) : Int) + productCoeff (fun k => (a k : Int)) [-3, 1, 1] (m+3) :=
    pc_cons _ (-1) _ _
  have h3 : productCoeff (fun k => (a k : Int)) [-3, 1, 1] (m+3)
      = (-3 : Int) * (a (m+3) : Int) + productCoeff (fun k => (a k : Int)) [1, 1] (m+2) :=
    pc_cons _ (-3) _ _
  have h4 : productCoeff (fun k => (a k : Int)) [1, 1] (m+2)
      = (1 : Int) * (a (m+2) : Int) + productCoeff (fun k => (a k : Int)) [1] (m+1) :=
    pc_cons _ 1 _ _
  have h5 : productCoeff (fun k => (a k : Int)) [1] (m+1)
      = (1 : Int) * (a (m+1) : Int) + productCoeff (fun k => (a k : Int)) [] m :=
    pc_cons _ 1 _ _
  simp only [h1, h2, h3, h4, h5, pc_nil, add_zero, neg_mul]
  ring

/-- Barker's recurrence over the integers. -/
theorem rec_int : ∀ m : ℕ, (a (m+5) : Int) + (a (m+2) : Int) + (a (m+1) : Int)
    = (a (m+4) : Int) + 3 * (a (m+3) : Int) := by
  intro m
  have h := main_left (m+1) (by omega)
  rw [show (m+1+4 : ℕ) = m+5 from by omega,
      show (m+1+1 : ℕ) = m+2 from by omega,
      show (m+1+3 : ℕ) = m+4 from by omega,
      show (m+1+2 : ℕ) = m+3 from by omega] at h
  exact_mod_cast h

theorem nc_zero (m : ℕ) : numeratorCoeff (m+5) = (0 : Int) := by
  simp [numeratorCoeff]

/-- Barker's generating function, second conjecture. -/
theorem main_right : ∀ n : ℕ,
    productCoeff (fun k => (a k : Int)) [1, -1, -3, 1, 1] n = numeratorCoeff n := by
  intro n
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | m+5 =>
    rw [pc_unfold, nc_zero]
    have := rec_int m
    omega

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a131935.main :=
  ⟨OMA.Aux.main_left, OMA.Aux.main_right⟩
```
