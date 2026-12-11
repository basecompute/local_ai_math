# 038 · A162475: Expansion of c(x/(1-x)^4), c(x) the g.f. of A000108.

- **Problem id:** `oeis-a162475` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A162475
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a162475 (open at launch; first solved there 2026-11-28; reference proof 23 lines)
- **Exactly what the model saw:** [`problems/medium/038-oeis-a162475/`](../../../problems/medium/038-oeis-a162475/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: (n+1)*a(n) +3*(2-3n)*a(n-1) +2*(7n-20)*a(n-2) +2*(22-5n)*a(n-3) +(5n-31)*a(n-4) +(8-n)*a(n-5)=0.

## Lean target

`OMA.S_oeis_a162475.main` in `OMAStatements.S_oeis_a162475`:

```lean
theorem main : ∀ T G : ℚ⟦X⟧, T ^ 2 * (1 - X) ^ 4 = (1 - X) ^ 4 - 4 * X →
    coeff 0 T = 1 →
    2 * X * G = (1 - X) ^ 4 * (1 - T) →
    ∀ n : ℕ, 6 ≤ n →
      (1 + (n : ℚ)) * coeff n G + (6 - 9 * (n : ℚ)) * coeff (n - 1) G +
        (-40 + 14 * (n : ℚ)) * coeff (n - 2) G + (44 - 10 * (n : ℚ)) * coeff (n - 3) G +
        (-31 + 5 * (n : ℚ)) * coeff (n - 4) G + (8 - (n : ℚ)) * coeff (n - 5) G = 0
```

## Outcome

**Not solved** in 3 attempts.

Totals over all attempts: 3 attempt(s), 600,691 output tokens, 26,265,188 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 200,029 | 253,784 | 8,309,787 | 56 | 58 | 0 |
| 2 | token_budget | 200,650 | 264,632 | 9,438,082 | 77 | 81 | 0 |
| 3 | token_budget | 200,012 | 249,817 | 8,517,319 | 66 | 66 | 0 |
