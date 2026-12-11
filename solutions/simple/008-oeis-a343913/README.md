# 008 · A343913: Positive integers m such that 2*m^2 - 1 = x^4 + y^4 for some nonnegative integers x and y with |x - y| > 1.

- **Problem id:** `oeis-a343913` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A343913
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a343913 (open at launch; first solved there 2026-11-28; reference proof 7 lines)
- **Exactly what the model saw:** [`problems/simple/008-oeis-a343913/`](../../../problems/simple/008-oeis-a343913/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: The sequence has infinitely many terms.

## Lean target

`OMA.S_oeis_a343913.main` in `OMAStatements.S_oeis_a343913`:

```lean
theorem main :
    -- The sequence has infinitely many terms.
    S.Infinite
```

## Outcome

**Solved** on attempt 2 of 3 (67,430 output tokens, proof).

Totals over all attempts: 2 attempt(s), 301,111 output tokens, 4,875,830 total tokens, plus 1 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 200,012 | 218,458 | 3,934,488 | 31 | 32 | 0 |
| – | infra_error | 33,669 | 25,461 | 131,066 | 9 | 8 | 1 |
| 2 | solved | 67,430 | 80,574 | 810,276 | 15 | 16 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a343913

namespace OMA.Aux

def p : ℕ → ℕ × ℕ
  | 0 => (3, 10)
  | (n + 1) => let ⟨x, y⟩ := p n; (8 * x + 3 * y + 5, 21 * x + 8 * y + 15)

def X (n : ℕ) : ℕ := (p n).1
def Y (n : ℕ) : ℕ := (p n).2
def M (n : ℕ) : ℕ := 5 * X n ^ 2 + 7 * X n + 5

theorem X_succ (n : ℕ) : X (n + 1) = 8 * X n + 3 * Y n + 5 := by
  cases p n with
  | mk x y => simp [X, Y, p]

theorem Y_succ (n : ℕ) : Y (n + 1) = 21 * X n + 8 * Y n + 15 := by
  cases p n with
  | mk x y => simp [X, Y, p]

theorem inv (n : ℕ) : Y n ^ 2 = 7 * X n ^ 2 + 10 * X n + 7 := by
  induction n with
  | zero => exact (by decide : Y 0 ^ 2 = 7 * X 0 ^ 2 + 10 * X 0 + 7)
  | succ n ih =>
    rw [X_succ, Y_succ]
    nlinarith

theorem X_ge (n : ℕ) : 3 ≤ X n := by
  induction n with
  | zero => exact (by decide : 3 ≤ X 0)
  | succ n ih => rw [X_succ]; nlinarith [inv n, ih]

theorem Y_gt_X (n : ℕ) : X n + 2 ≤ Y n := by
  induction n with
  | zero => exact (by decide : X 0 + 2 ≤ Y 0)
  | succ n ih => rw [X_succ, Y_succ]; nlinarith [inv n, ih]

lemma aux_id (x y : ℤ) (h : y ^ 2 = 7 * x ^ 2 + 10 * x + 7) :
    2 * (5 * x ^ 2 + 7 * x + 5) ^ 2 - 1 = x ^ 4 + y ^ 4 := by
  have h2 : y ^ 4 = (7 * x ^ 2 + 10 * x + 7) ^ 2 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (7 * x ^ 2 + 10 * x + 7) ^ 2 := by rw [h]
  rw [h2]
  ring

theorem M_pos (n : ℕ) : 0 < M n := by
  show 0 < 5 * X n ^ 2 + 7 * X n + 5
  nlinarith [X_ge n]

theorem M_lt_succ (n : ℕ) : M n < M (n + 1) := by
  show 5 * X n ^ 2 + 7 * X n + 5 < 5 * X (n + 1) ^ 2 + 7 * X (n + 1) + 5
  rw [X_succ]
  nlinarith [X_ge n, inv n]

theorem M_strict : StrictMono M :=
  strictMono_nat_of_lt_succ M_lt_succ

theorem mem (n : ℕ) : OMA.S_oeis_a343913.S (M n) := by
  refine ⟨M_pos n, X n, Y n, ?_, ?_⟩
  · have h : (Y n : ℤ) ^ 2 = 7 * (X n : ℤ) ^ 2 + 10 * (X n : ℤ) + 7 := by
      exact_mod_cast inv n
    have := aux_id (X n : ℤ) (Y n : ℤ) h
    simpa [M] using this
  · have h2 : (Y n : ℤ) ≥ (X n : ℤ) + 2 := by exact_mod_cast Y_gt_X n
    rw [abs_of_neg (by linarith : (X n : ℤ) - (Y n : ℤ) < 0)]
    linarith

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a343913.main := by
  exact Set.infinite_of_injective_forall_mem OMA.Aux.M_strict.injective OMA.Aux.mem
```
