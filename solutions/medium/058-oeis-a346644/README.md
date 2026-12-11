# 058 · A346644: Least k >= 1 such that sigma(k)/tau(k) has denominator n or zero if no k exists.

- **Problem id:** `oeis-a346644` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A346644
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a346644 (open at launch; first solved there 2026-11-27; reference proof 60 lines)
- **Exactly what the model saw:** [`problems/medium/058-oeis-a346644/`](../../../problems/medium/058-oeis-a346644/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: k always exists.

## Lean target

`OMA.S_oeis_a346644.main` in `OMAStatements.S_oeis_a346644`:

```lean
theorem main :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ (divisorMean k).den = n
```

## Outcome

**Not solved** in 3 attempts.

Totals over all attempts: 3 attempt(s), 416,448 output tokens, 24,017,320 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 200,015 | 221,481 | 9,278,549 | 66 | 66 | 1 |
| 2 | timeout | 16,365 | 20,881 | 72,062 | 5 | 7 | 0 |
| 3 | token_budget | 200,068 | 286,801 | 14,666,709 | 95 | 97 | 0 |
