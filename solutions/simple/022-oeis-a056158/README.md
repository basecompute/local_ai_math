# 022 · A056158: Equivalent of the Kurepa hypothesis for left factorial.

- **Problem id:** `oeis-a056158` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A056158
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a056158 (open at launch; first solved there 2026-11-28; reference proof 12 lines)
- **Exactly what the model saw:** [`problems/simple/022-oeis-a056158/`](../../../problems/simple/022-oeis-a056158/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: a(n) + (n-5)*a(n-1) + (-2*n+9)*a(n-2) + (n-5)*a(n-3) = 0.

## Lean target

`OMA.S_oeis_a056158.main` in `OMAStatements.S_oeis_a056158`:

```lean
theorem main : ∀ k : ℕ,
    let n := (k : ℤ) + 6
    fromThree (k + 3) + (n - 5) * fromThree (k + 2) +
      (-2 * n + 9) * fromThree (k + 1) + (n - 5) * fromThree k = 0
```

## Outcome

**Solved** on attempt 1 of 3 (9,249 output tokens, proof).

Totals over all attempts: 1 attempt(s), 9,249 output tokens, 62,221 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 9,249 | 14,060 | 62,221 | 6 | 6 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a056158
import Mathlib

namespace OMA.Aux

open OMA.S_oeis_a056158

/-- One step of the defining recurrence of `fromThree`. -/
lemma rec (m : ℕ) :
    fromThree (m + 1) = -((m : ℤ) + 1) * fromThree m - 2 * ((m : ℤ) + 3) := rfl

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a056158.main := by
  intro k
  have h0 := OMA.Aux.rec k
  have h1 := OMA.Aux.rec (k + 1)
  have h2 := OMA.Aux.rec (k + 2)
  rw [h2, h1, h0]
  push_cast
  ring
```
