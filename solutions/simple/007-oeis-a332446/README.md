# 007 · A332446: Numbers k for which A087808(sigma(k)) is equal to A087808(2*k).

- **Problem id:** `oeis-a332446` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A332446
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a332446 (open at launch; first solved there 2026-11-28; reference proof 7 lines)
- **Exactly what the model saw:** [`problems/simple/007-oeis-a332446/`](../../../problems/simple/007-oeis-a332446/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: includes all terms of A007520.

## Lean target

`OMA.S_oeis_a332446.main` in `OMAStatements.S_oeis_a332446`:

```lean
theorem main : ∀ p : ℕ, p.Prime → p % 8 = 3 → InA332446 p
```

## Outcome

**Solved** on attempt 1 of 3 (17,511 output tokens, proof).

Totals over all attempts: 1 attempt(s), 17,511 output tokens, 300,446 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 17,511 | 31,031 | 300,446 | 21 | 23 | 4 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a332446

namespace OMA.Aux

open OMA.S_oeis_a332446

/-- `A087808 (2n+1) = A087808 n + 1` (the odd clause of the A087808 recursion). -/
theorem a_odd (n : ℕ) : A087808 (2 * n + 1) = A087808 n + 1 := by
  rw [A087808.eq_1, dif_neg (by omega : 2 * n + 1 ≠ 0)]
  rw [if_neg (by omega : ¬((2 * n + 1) % 2 = 0))]
  rw [show (2 * n + 1) / 2 = n by omega]

/-- `A087808 (2n) = 2 * A087808 n` for `0 < n` (the even clause). -/
theorem a_double_pos (n : ℕ) (h : 0 < n) : A087808 (2 * n) = 2 * A087808 n := by
  rw [A087808.eq_1, dif_neg (by omega : 2 * n ≠ 0)]
  rw [if_pos (by omega : (2 * n) % 2 = 0)]
  rw [show (2 * n) / 2 = n by omega]

theorem a_zero : A087808 0 = 0 := by rw [A087808.eq_1, dif_pos rfl]

/-- `A087808 (2n) = 2 * A087808 n`, all `n`. -/
theorem a_double (n : ℕ) : A087808 (2 * n) = 2 * A087808 n := by
  cases n with
  | zero => rw [Nat.mul_zero, a_zero]
  | succ m => exact a_double_pos (m + 1) (Nat.succ_pos m)

/-- For a prime `p = 8k+3`, both `A087808 (p+1)` and `A087808 (2p)` equal `4 * A087808 k + 4`. -/
theorem a_sigma_side (k : ℕ) : A087808 (8 * k + 4) = 4 * A087808 k + 4 := by
  have h : 8 * k + 4 = 2 * (2 * (2 * k + 1)) := by ring
  rw [h, a_double, a_double, a_odd]
  ring

theorem a_two_p_side (k : ℕ) : A087808 (2 * (8 * k + 3)) = 4 * A087808 k + 4 := by
  have h1 : 2 * (8 * k + 3) = 2 * (2 * (4 * k + 1) + 1) := by ring
  have h2 : 4 * k + 1 = 2 * (2 * k) + 1 := by ring
  rw [h1, a_double, a_odd, h2, a_odd, a_double]
  ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a332446.main := by
  intro p hp h8
  refine ⟨hp.pos, ?_⟩
  rw [Nat.Prime.sum_divisors hp]
  obtain ⟨k, rfl⟩ : ∃ k, p = 8 * k + 3 := ⟨p / 8, by
    have := Nat.div_add_mod p 8
    rw [h8] at this
    omega⟩
  rw [show 8 * k + 3 + 1 = 8 * k + 4 by ring, OMA.Aux.a_sigma_side, OMA.Aux.a_two_p_side]
```
