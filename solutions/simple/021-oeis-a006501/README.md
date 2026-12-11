# 021 · A006501: Expansion of (1+x^2) / ( (1-x)^2 * (1-x^3)^2 ).

- **Problem id:** `oeis-a006501` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A006501
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a006501 (open at launch; first solved there 2026-11-27; reference proof 11 lines)
- **Exactly what the model saw:** [`problems/simple/021-oeis-a006501/`](../../../problems/simple/021-oeis-a006501/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: a(n) = A144677(n) + A144677(n-2).

## Lean target

`OMA.S_oeis_a006501.main` in `OMAStatements.S_oeis_a006501`:

```lean
theorem main : ∀ n : ℕ, coeff n seriesA =
    coeff n seriesB + (if 2 ≤ n then coeff (n-2) seriesB else 0)
```

## Outcome

**Solved** on attempt 1 of 3 (6,938 output tokens, proof).

Totals over all attempts: 1 attempt(s), 6,938 output tokens, 210,625 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 6,938 | 29,095 | 210,625 | 17 | 18 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a006501

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a006501.main := by
  intro n
  -- 1 - X^3 factors as (1 - X)(1 + X + X^2), hence the two denominators agree.
  have hden : ((1 - X)^2 * (1 - X^3)^2 : PowerSeries ℚ) = (1 - X)^4 * (1 + X + X^2)^2 := by
    ring
  have h : OMA.S_oeis_a006501.seriesA = (1 + X^2) * OMA.S_oeis_a006501.seriesB := by
    unfold OMA.S_oeis_a006501.seriesA OMA.S_oeis_a006501.seriesB
    rw [hden]
  rw [h, add_mul, one_mul, map_add, coeff_X_pow_mul' _ 2 n]
```
