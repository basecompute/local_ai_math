# 006 · A180195: a(n) = (-1)^n*Sum((-1)^j*b(j), j=1..n), where b(n)=(n-1)!*(n^2 - n + 1) = A001564(n-1) (n>=1).

- **Problem id:** `oeis-a180195` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A180195
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a180195 (open at launch; first solved there 2026-11-27; reference proof 7 lines)
- **Exactly what the model saw:** [`problems/simple/006-oeis-a180195/`](../../../problems/simple/006-oeis-a180195/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture D-finite with recurrence a(n) +(-n-1)*a(n-1) -4*a(n-2) +(n-2)*a(n-3)=0.

## Lean target

`OMA.S_oeis_a180195.main` in `OMAStatements.S_oeis_a180195`:

```lean
theorem main : ∀ n : ℕ, 4 ≤ n →
    a n + (-(n : ℤ) - 1) * a (n - 1) - 4 * a (n - 2) +
      ((n : ℤ) - 2) * a (n - 3) = 0
```

## Outcome

**Solved** on attempt 1 of 3 (39,809 output tokens, proof).

Totals over all attempts: 1 attempt(s), 39,809 output tokens, 413,602 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 39,809 | 50,721 | 413,602 | 13 | 14 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a180195
open OMA.S_oeis_a180195

namespace OMA.Aux

theorem neg_one_sq (n : ℕ) : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem neg_one_pred (n : ℕ) (h : 1 ≤ n) : (-1 : ℤ) ^ n = -(-1 : ℤ) ^ (n - 1) := by
  have key : (-1 : ℤ) ^ ((n - 1) + 1) = (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) := pow_succ _ _
  rw [Nat.sub_add_cancel h] at key
  rw [key]
  ring

theorem sum_step (n : ℕ) (h : 1 ≤ n) :
    (∑ j ∈ Finset.range n, (-1 : ℤ) ^ (j + 1) * b (j + 1))
      = (∑ j ∈ Finset.range (n - 1), (-1 : ℤ) ^ (j + 1) * b (j + 1)) + (-1 : ℤ) ^ n * b n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel h).symm⟩
  have := Finset.sum_range_succ (fun j => (-1 : ℤ) ^ (j + 1) * b (j + 1)) m
  simpa using this

theorem a_step (n : ℕ) (h : 1 ≤ n) : a n + a (n - 1) = b n := by
  have hs := sum_step n h
  have h2 := neg_one_sq n
  have hn := neg_one_pred n h
  calc a n + a (n - 1)
      = (-1 : ℤ) ^ n * (∑ j ∈ Finset.range n, (-1 : ℤ) ^ (j + 1) * b (j + 1))
          + (-1 : ℤ) ^ (n - 1) * (∑ j ∈ Finset.range (n - 1), (-1 : ℤ) ^ (j + 1) * b (j + 1)) := rfl
    _ = (-1 : ℤ) ^ n * ((∑ j ∈ Finset.range (n - 1), (-1 : ℤ) ^ (j + 1) * b (j + 1)) + (-1 : ℤ) ^ n * b n)
          + (-1 : ℤ) ^ (n - 1) * (∑ j ∈ Finset.range (n - 1), (-1 : ℤ) ^ (j + 1) * b (j + 1)) := by rw [hs]
    _ = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) * b n
          + ((-1 : ℤ) ^ n + (-1 : ℤ) ^ (n - 1)) * (∑ j ∈ Finset.range (n - 1), (-1 : ℤ) ^ (j + 1) * b (j + 1)) := by ring
    _ = 1 * b n + 0 * (∑ j ∈ Finset.range (n - 1), (-1 : ℤ) ^ (j + 1) * b (j + 1)) := by
          rw [h2, (by rw [hn]; ring : (-1 : ℤ) ^ n + (-1 : ℤ) ^ (n - 1) = 0)]
    _ = b n := by ring

theorem nat_fac3 (k : ℕ) : Nat.factorial (k + 3) = (k + 3) * (k + 2) * Nat.factorial (k + 1) := by
  have h1 : k + 3 = (k + 2) + 1 := by omega
  have h2 : k + 2 = (k + 1) + 1 := by omega
  rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
  ring

theorem nat_fac2 (k : ℕ) : Nat.factorial (k + 2) = (k + 2) * Nat.factorial (k + 1) := by
  have h2 : k + 2 = (k + 1) + 1 := by omega
  rw [h2, Nat.factorial_succ]

theorem fac3_int (k : ℕ) :
    (Nat.factorial (k + 3) : ℤ) = ((k : ℤ) + 3) * ((k : ℤ) + 2) * (Nat.factorial (k + 1) : ℤ) := by
  rw [nat_fac3]
  push_cast
  ring

theorem fac2_int (k : ℕ) :
    (Nat.factorial (k + 2) : ℤ) = ((k : ℤ) + 2) * (Nat.factorial (k + 1) : ℤ) := by
  rw [nat_fac2]
  push_cast
  ring

theorem rec_b (k : ℕ) :
    b (k + 4) - (((k + 4 : ℕ) : ℤ) + 2) * b (k + 3) + (((k + 4 : ℕ) : ℤ) - 2) * b (k + 2) = 0 := by
  have s1 : b (k + 4) = ((k : ℤ) + 3) * ((k : ℤ) + 2) * (Nat.factorial (k + 1) : ℤ)
      * (((k : ℤ) + 4) ^ 2 - ((k : ℤ) + 4) + 1) := by
    show (Nat.factorial ((k + 4) - 1) : ℤ) * (((k + 4 : ℕ) : ℤ) ^ 2 - ((k + 4 : ℕ) : ℤ) + 1) = _
    rw [show ((k + 4 : ℕ) - 1 : ℕ) = k + 3 by omega, show ((k + 4 : ℕ) : ℤ) = (k : ℤ) + 4 by norm_cast]
    rw [fac3_int]
  have s2 : b (k + 3) = ((k : ℤ) + 2) * (Nat.factorial (k + 1) : ℤ)
      * (((k : ℤ) + 3) ^ 2 - ((k : ℤ) + 3) + 1) := by
    show (Nat.factorial ((k + 3) - 1) : ℤ) * (((k + 3 : ℕ) : ℤ) ^ 2 - ((k + 3 : ℕ) : ℤ) + 1) = _
    rw [show ((k + 3 : ℕ) - 1 : ℕ) = k + 2 by omega, show ((k + 3 : ℕ) : ℤ) = (k : ℤ) + 3 by norm_cast]
    rw [fac2_int]
  have s3 : b (k + 2) = (Nat.factorial (k + 1) : ℤ) * (((k : ℤ) + 2) ^ 2 - ((k : ℤ) + 2) + 1) := by
    show (Nat.factorial ((k + 2) - 1) : ℤ) * (((k + 2 : ℕ) : ℤ) ^ 2 - ((k + 2 : ℕ) : ℤ) + 1) = _
    rw [show ((k + 2 : ℕ) - 1 : ℕ) = k + 1 by omega, show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by norm_cast]
  rw [s1, s2, s3]
  push_cast
  ring

theorem rec_b' (n : ℕ) (h : 4 ≤ n) :
    b n - ((n : ℤ) + 2) * b (n - 1) + ((n : ℤ) - 2) * b (n - 2) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show ((k + 4 : ℕ) - 1 : ℕ) = k + 3 by omega, show ((k + 4 : ℕ) - 2 : ℕ) = k + 2 by omega]
  exact rec_b k

theorem main_rec (n : ℕ) (h : 4 ≤ n) :
    a n + (-(n : ℤ) - 1) * a (n - 1) - 4 * a (n - 2) + ((n : ℤ) - 2) * a (n - 3) = 0 := by
  have h1 : a n = b n - a (n - 1) := by
    have t := a_step n (by omega)
    omega
  have h2 : a (n - 1) = b (n - 1) - a (n - 2) := by
    have t := a_step (n - 1) (by omega)
    have e : n - 1 - 1 = n - 2 := by omega
    rw [e] at t
    omega
  have h3 : a (n - 3) = b (n - 2) - a (n - 2) := by
    have t := a_step (n - 2) (by omega)
    have e : n - 2 - 1 = n - 3 := by omega
    rw [e] at t
    omega
  have hE : a n + (-(n : ℤ) - 1) * a (n - 1) - 4 * a (n - 2) + ((n : ℤ) - 2) * a (n - 3)
      = b n - ((n : ℤ) + 2) * b (n - 1) + ((n : ℤ) - 2) * b (n - 2) := by
    rw [h1, h2, h3]
    ring
  rw [hE, rec_b' n h]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a180195.main := by
  intro n hn
  exact OMA.Aux.main_rec n hn
```
