# 074 · A307091: a(n) = Sum_{k=0..floor(n/2)} (-1)^k * binomial(n,2*k)^2.

- **Problem id:** `oeis-a307091` · **Tier:** hard · **Source:** OEIS conjectures — https://oeis.org/A307091
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a307091 (open at launch; first solved there 2026-11-28; reference proof 186 lines)
- **Exactly what the model saw:** [`problems/hard/074-oeis-a307091/`](../../../problems/hard/074-oeis-a307091/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

From Peter Bala, Mar 17 2023: n*(n-1)*(6*n^2-24*n+23)a(n) = 4*(n-1)*(2*n-3)*(3*n^2-9*n+4)*a(n-1) - 4*(3*n^2-9*n+4)*(2*n-3)^2*a(n-2) - 8*(n-2)*(2*n-3)*(3*n^2-9*n+4)*a(n-3) - 4*(n-2)*(n-3)*(6*n^2-12*n+5)*a(n-4) with a(0) = 1, a(1) = 1, a(2) = 0 and a(3) = -8. a(n) = hypergeom([(1-n)/2, (1-n)/2, -n/2, -n/2], [1/2, 1/2, 1], -1). Conjecture: the supercongruence a(n*p^r) == a(n*p^(r-1)) (mod p^(2*r)) holds for positive integers n and r and all primes p >= 3.

## Lean target

`OMA.S_oeis_a307091.main` in `OMAStatements.S_oeis_a307091`:

```lean
theorem main :
    ∀ p n r : ℕ, p.Prime → 3 ≤ p → 0 < n → 0 < r →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)]
```

## Outcome

**Not solved** in 3 attempts.

Totals over all attempts: 3 attempt(s), 532,411 output tokens, 40,337,965 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | gave_up | 320,927 | 437,682 | 26,584,401 | 143 | 143 | 2 |
| 2 | timeout | 8,555 | 12,263 | 30,034 | 4 | 6 | 0 |
| 3 | gave_up | 202,929 | 279,001 | 13,723,530 | 102 | 101 | 3 |
