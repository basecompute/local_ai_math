# 079 · Conjectures associated with A100800

- **Problem id:** `OeisA100800.conjecture` · **Tier:** hard · **Source:** OEIS — https://oeis.org/A100800
- **lefttosolve.com:** https://lefttosolve.com/p/OeisA100800.conjecture (open at launch; first solved there 2026-11-28; reference proof 278 lines)
- **Exactly what the model saw:** [`problems/hard/079-OeisA100800.conjecture/`](../../../problems/hard/079-OeisA100800.conjecture/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

A100800 Conjecture: No term is zero.

## Lean target

`OeisA100800.conjecture` in `FormalConjectures.OEIS.«100800»`:

```lean
theorem conjecture : ∀ (n : ℕ), n ≠ 0 → a n ≠ 0
```

## Outcome

**Not solved** in 3 attempts.

Totals over all attempts: 3 attempt(s), 556,435 output tokens, 26,306,428 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | gave_up | 217,633 | 282,775 | 11,897,528 | 78 | 79 | 3 |
| 2 | gave_up | 213,993 | 268,082 | 11,180,571 | 76 | 78 | 3 |
| 3 | gave_up | 124,809 | 160,544 | 3,228,329 | 41 | 44 | 1 |
