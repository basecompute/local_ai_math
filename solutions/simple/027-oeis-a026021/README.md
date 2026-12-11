# 027 · A026021: a(n) = T(n, [n/2]), where T is the array defined in A026009.

- **Problem id:** `oeis-a026021` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A026021
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a026021 (open at launch; first solved there 2026-11-28; reference proof 14 lines)
- **Exactly what the model saw:** [`problems/simple/027-oeis-a026021/`](../../../problems/simple/027-oeis-a026021/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: -(n+7)*(5*n-34)*a(n) + 8*(-n-14)*a(n-1) + (27*n^2-83*n-428)*a(n-2) + 8*(4*n+5)*a(n-3) 44*(n-3)*(7*n-27)*a(n-4) = 0.

## Lean target

`OMA.S_oeis_a026021.main` in `OMAStatements.S_oeis_a026021`:

```lean
theorem main : ∀ n : ℕ, 4 ≤ n →
    -((n : ℚ) + 7) * (5 * (n : ℚ) - 34) * a n + 8 * (-(n : ℚ) - 14) * a (n - 1)
      + (27 * (n : ℚ) ^ 2 - 83 * (n : ℚ) - 428) * a (n - 2)
      + 8 * (4 * (n : ℚ) + 5) * a (n - 3)
      - 4 * ((n : ℚ) - 3) * (7 * (n : ℚ) - 27) * a (n - 4) = 0
```

## Outcome

**Solved** on attempt 1 of 3 (166,378 output tokens, proof).

Totals over all attempts: 1 attempt(s), 304,692 output tokens, 10,324,362 total tokens, plus 2 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| – | infra_error | 138,124 | 191,467 | 3,559,543 | 39 | 40 | 0 |
| – | infra_error | 190 | 869 | 2,083 | 2 | 2 | 0 |
| 1 | solved | 166,378 | 220,934 | 6,762,736 | 58 | 58 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a026021

namespace OMA.Aux
open Nat
open OMA.S_oeis_a026021

lemma a_eq {n k : ℕ} (hk : n / 2 = k) (h3 : 3 ≤ k) :
    a n = (n.choose k : ℚ) - (n.choose (k - 3) : ℚ) := by
  show T n (n / 2) = _
  rw [hk, T, if_pos h3]

lemma chq {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℚ) = (n ! : ℚ) / ((k ! : ℚ) * ((n - k)! : ℚ)) := by
  rw [Nat.choose_eq_factorial_div_factorial h,
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial h) (by positivity), Nat.cast_mul]


lemma av0 : a 0 = (1 : ℚ) := by
  show T 0 0 = _
  rw [T, if_neg (by omega : ¬ (3 : ℕ) ≤ 0),
    show (Nat.choose 0 0 : ℚ) = 1 by norm_cast]
  norm_num
lemma av1 : a 1 = (1 : ℚ) := by
  show T 1 0 = _
  rw [T, if_neg (by omega : ¬ (3 : ℕ) ≤ 0),
    show (Nat.choose 1 0 : ℚ) = 1 by norm_cast]
  norm_num
lemma av2 : a 2 = (2 : ℚ) := by
  show T 2 1 = _
  rw [T, if_neg (by omega : ¬ (3 : ℕ) ≤ 1),
    show (Nat.choose 2 1 : ℚ) = 2 by norm_cast]
  norm_num
lemma av3 : a 3 = (3 : ℚ) := by
  show T 3 1 = _
  rw [T, if_neg (by omega : ¬ (3 : ℕ) ≤ 1),
    show (Nat.choose 3 1 : ℚ) = 3 by norm_cast]
  norm_num
lemma av4 : a 4 = (6 : ℚ) := by
  show T 4 2 = _
  rw [T, if_neg (by omega : ¬ (3 : ℕ) ≤ 2),
    show (Nat.choose 4 2 : ℚ) = 6 by norm_cast]
  norm_num
lemma av5 : a 5 = (10 : ℚ) := by
  show T 5 2 = _
  rw [T, if_neg (by omega : ¬ (3 : ℕ) ≤ 2),
    show (Nat.choose 5 2 : ℚ) = 10 by norm_cast]
  norm_num
lemma av6 : a 6 = (19 : ℚ) := by
  show T 6 3 = _
  rw [T, if_pos (by omega : (3 : ℕ) ≤ 3),
    show (Nat.choose 6 3 : ℚ) = 20 by norm_cast,
    show (Nat.choose 6 0 : ℚ) = 1 by norm_cast]
  norm_num
lemma av7 : a 7 = (34 : ℚ) := by
  show T 7 3 = _
  rw [T, if_pos (by omega : (3 : ℕ) ≤ 3),
    show (Nat.choose 7 3 : ℚ) = 35 by norm_cast,
    show (Nat.choose 7 0 : ℚ) = 1 by norm_cast]
  norm_num
lemma av8 : a 8 = (62 : ℚ) := by
  show T 8 4 = _
  rw [T, if_pos (by omega : (3 : ℕ) ≤ 4),
    show (Nat.choose 8 4 : ℚ) = 70 by norm_cast,
    show (Nat.choose 8 1 : ℚ) = 8 by norm_cast]
  norm_num
lemma av9 : a 9 = (117 : ℚ) := by
  show T 9 4 = _
  rw [T, if_pos (by omega : (3 : ℕ) ≤ 4),
    show (Nat.choose 9 4 : ℚ) = 126 by norm_cast,
    show (Nat.choose 9 1 : ℚ) = 9 by norm_cast]
  norm_num

lemma sc4 :
    -(((4 : ℕ) : ℚ) + 7) * (5 * ((4 : ℕ) : ℚ) - 34) * a 4
    + 8 * (-((4 : ℕ) : ℚ) - 14) * a (4 - 1)
    + (27 * ((4 : ℕ) : ℚ) ^ 2 - 83 * ((4 : ℕ) : ℚ) - 428) * a (4 - 2)
    + 8 * (4 * ((4 : ℕ) : ℚ) + 5) * a (4 - 3)
    - 4 * (((4 : ℕ) : ℚ) - 3) * (7 * ((4 : ℕ) : ℚ) - 27) * a (4 - 4)
    = 0 := by
  rw [show ((4 - 1 : ℕ)) = 3 by omega, show ((4 - 2 : ℕ)) = 2 by omega, show ((4 - 3 : ℕ)) = 1 by omega, show ((4 - 4 : ℕ)) = 0 by omega]
  rw [av4, av3, av2, av1, av0]
  norm_num
lemma sc5 :
    -(((5 : ℕ) : ℚ) + 7) * (5 * ((5 : ℕ) : ℚ) - 34) * a 5
    + 8 * (-((5 : ℕ) : ℚ) - 14) * a (5 - 1)
    + (27 * ((5 : ℕ) : ℚ) ^ 2 - 83 * ((5 : ℕ) : ℚ) - 428) * a (5 - 2)
    + 8 * (4 * ((5 : ℕ) : ℚ) + 5) * a (5 - 3)
    - 4 * (((5 : ℕ) : ℚ) - 3) * (7 * ((5 : ℕ) : ℚ) - 27) * a (5 - 4)
    = 0 := by
  rw [show ((5 - 1 : ℕ)) = 4 by omega, show ((5 - 2 : ℕ)) = 3 by omega, show ((5 - 3 : ℕ)) = 2 by omega, show ((5 - 4 : ℕ)) = 1 by omega]
  rw [av5, av4, av3, av2, av1]
  norm_num
lemma sc6 :
    -(((6 : ℕ) : ℚ) + 7) * (5 * ((6 : ℕ) : ℚ) - 34) * a 6
    + 8 * (-((6 : ℕ) : ℚ) - 14) * a (6 - 1)
    + (27 * ((6 : ℕ) : ℚ) ^ 2 - 83 * ((6 : ℕ) : ℚ) - 428) * a (6 - 2)
    + 8 * (4 * ((6 : ℕ) : ℚ) + 5) * a (6 - 3)
    - 4 * (((6 : ℕ) : ℚ) - 3) * (7 * ((6 : ℕ) : ℚ) - 27) * a (6 - 4)
    = 0 := by
  rw [show ((6 - 1 : ℕ)) = 5 by omega, show ((6 - 2 : ℕ)) = 4 by omega, show ((6 - 3 : ℕ)) = 3 by omega, show ((6 - 4 : ℕ)) = 2 by omega]
  rw [av6, av5, av4, av3, av2]
  norm_num
lemma sc7 :
    -(((7 : ℕ) : ℚ) + 7) * (5 * ((7 : ℕ) : ℚ) - 34) * a 7
    + 8 * (-((7 : ℕ) : ℚ) - 14) * a (7 - 1)
    + (27 * ((7 : ℕ) : ℚ) ^ 2 - 83 * ((7 : ℕ) : ℚ) - 428) * a (7 - 2)
    + 8 * (4 * ((7 : ℕ) : ℚ) + 5) * a (7 - 3)
    - 4 * (((7 : ℕ) : ℚ) - 3) * (7 * ((7 : ℕ) : ℚ) - 27) * a (7 - 4)
    = 0 := by
  rw [show ((7 - 1 : ℕ)) = 6 by omega, show ((7 - 2 : ℕ)) = 5 by omega, show ((7 - 3 : ℕ)) = 4 by omega, show ((7 - 4 : ℕ)) = 3 by omega]
  rw [av7, av6, av5, av4, av3]
  norm_num
lemma sc8 :
    -(((8 : ℕ) : ℚ) + 7) * (5 * ((8 : ℕ) : ℚ) - 34) * a 8
    + 8 * (-((8 : ℕ) : ℚ) - 14) * a (8 - 1)
    + (27 * ((8 : ℕ) : ℚ) ^ 2 - 83 * ((8 : ℕ) : ℚ) - 428) * a (8 - 2)
    + 8 * (4 * ((8 : ℕ) : ℚ) + 5) * a (8 - 3)
    - 4 * (((8 : ℕ) : ℚ) - 3) * (7 * ((8 : ℕ) : ℚ) - 27) * a (8 - 4)
    = 0 := by
  rw [show ((8 - 1 : ℕ)) = 7 by omega, show ((8 - 2 : ℕ)) = 6 by omega, show ((8 - 3 : ℕ)) = 5 by omega, show ((8 - 4 : ℕ)) = 4 by omega]
  rw [av8, av7, av6, av5, av4]
  norm_num
lemma sc9 :
    -(((9 : ℕ) : ℚ) + 7) * (5 * ((9 : ℕ) : ℚ) - 34) * a 9
    + 8 * (-((9 : ℕ) : ℚ) - 14) * a (9 - 1)
    + (27 * ((9 : ℕ) : ℚ) ^ 2 - 83 * ((9 : ℕ) : ℚ) - 428) * a (9 - 2)
    + 8 * (4 * ((9 : ℕ) : ℚ) + 5) * a (9 - 3)
    - 4 * (((9 : ℕ) : ℚ) - 3) * (7 * ((9 : ℕ) : ℚ) - 27) * a (9 - 4)
    = 0 := by
  rw [show ((9 - 1 : ℕ)) = 8 by omega, show ((9 - 2 : ℕ)) = 7 by omega, show ((9 - 3 : ℕ)) = 6 by omega, show ((9 - 4 : ℕ)) = 5 by omega]
  rw [av9, av8, av7, av6, av5]
  norm_num

set_option maxHeartbeats 100000000 in
theorem case_even (m : ℕ) (hm : 5 ≤ m) :
  -(((m + m : ℕ) : ℚ) + 7) * (5 * ((m + m : ℕ) : ℚ) - 34) * a (m + m)
  + 8 * (-((m + m : ℕ) : ℚ) - 14) * a (m + m - 1)
  + (27 * ((m + m : ℕ) : ℚ) ^ 2 - 83 * ((m + m : ℕ) : ℚ) - 428) * a (m + m - 2)
  + 8 * (4 * ((m + m : ℕ) : ℚ) + 5) * a (m + m - 3)
  - 4 * (((m + m : ℕ) : ℚ) - 3) * (7 * ((m + m : ℕ) : ℚ) - 27) * a (m + m - 4)
  = 0 := by
  obtain ⟨p, rfl⟩ : ∃ q, m = q + 5 := ⟨m - 5, by omega⟩
  rw [show ((p + 5) + (p + 5) : ℕ) = 2 * p + 10 by ring]
  rw [show (2 * p + 10 - 1 : ℕ) = 2 * p + 9 by omega]
  rw [show (2 * p + 10 - 2 : ℕ) = 2 * p + 8 by omega]
  rw [show (2 * p + 10 - 3 : ℕ) = 2 * p + 7 by omega]
  rw [show (2 * p + 10 - 4 : ℕ) = 2 * p + 6 by omega]
  have ha1 : a (2*p+10) = (Nat.choose (2*p+10) (p + 5) : ℚ) - (Nat.choose (2*p+10) (p + 2) : ℚ) := by
    rw [a_eq (by omega : (2*p+10) / 2 = p + 5) (by omega : 3 ≤ p + 5), show (p + 5 - 3 : ℕ) = p + 2 by omega]
  have ha2 : a (2*p+9) = (Nat.choose (2*p+9) (p + 4) : ℚ) - (Nat.choose (2*p+9) (p + 1) : ℚ) := by
    rw [a_eq (by omega : (2*p+9) / 2 = p + 4) (by omega : 3 ≤ p + 4), show (p + 4 - 3 : ℕ) = p + 1 by omega]
  have ha3 : a (2*p+8) = (Nat.choose (2*p+8) (p + 4) : ℚ) - (Nat.choose (2*p+8) (p + 1) : ℚ) := by
    rw [a_eq (by omega : (2*p+8) / 2 = p + 4) (by omega : 3 ≤ p + 4), show (p + 4 - 3 : ℕ) = p + 1 by omega]
  have ha4 : a (2*p+7) = (Nat.choose (2*p+7) (p + 3) : ℚ) - (Nat.choose (2*p+7) (p + 0) : ℚ) := by
    rw [a_eq (by omega : (2*p+7) / 2 = p + 3) (by omega : 3 ≤ p + 3), show (p + 3 - 3 : ℕ) = p + 0 by omega]
  have ha5 : a (2*p+6) = (Nat.choose (2*p+6) (p + 3) : ℚ) - (Nat.choose (2*p+6) (p + 0) : ℚ) := by
    rw [a_eq (by omega : (2*p+6) / 2 = p + 3) (by omega : 3 ≤ p + 3), show (p + 3 - 3 : ℕ) = p + 0 by omega]
  have hc6_0 : (Nat.choose (2*p+6) (p + 0) : ℚ) = ((2*p+6).factorial : ℚ) / (((p + 0).factorial : ℚ) * ((p + 6).factorial : ℚ)) := by
    rw [chq (by omega : (p + 0) ≤ 2*p+6), show (2*p+6 - (p + 0) : ℕ) = p + 6 by omega]
  have hc6_3 : (Nat.choose (2*p+6) (p + 3) : ℚ) = ((2*p+6).factorial : ℚ) / (((p + 3).factorial : ℚ) * ((p + 3).factorial : ℚ)) := by
    rw [chq (by omega : (p + 3) ≤ 2*p+6), show (2*p+6 - (p + 3) : ℕ) = p + 3 by omega]
  have hc7_0 : (Nat.choose (2*p+7) (p + 0) : ℚ) = ((2*p+7).factorial : ℚ) / (((p + 0).factorial : ℚ) * ((p + 7).factorial : ℚ)) := by
    rw [chq (by omega : (p + 0) ≤ 2*p+7), show (2*p+7 - (p + 0) : ℕ) = p + 7 by omega]
  have hc7_3 : (Nat.choose (2*p+7) (p + 3) : ℚ) = ((2*p+7).factorial : ℚ) / (((p + 3).factorial : ℚ) * ((p + 4).factorial : ℚ)) := by
    rw [chq (by omega : (p + 3) ≤ 2*p+7), show (2*p+7 - (p + 3) : ℕ) = p + 4 by omega]
  have hc8_1 : (Nat.choose (2*p+8) (p + 1) : ℚ) = ((2*p+8).factorial : ℚ) / (((p + 1).factorial : ℚ) * ((p + 7).factorial : ℚ)) := by
    rw [chq (by omega : (p + 1) ≤ 2*p+8), show (2*p+8 - (p + 1) : ℕ) = p + 7 by omega]
  have hc8_4 : (Nat.choose (2*p+8) (p + 4) : ℚ) = ((2*p+8).factorial : ℚ) / (((p + 4).factorial : ℚ) * ((p + 4).factorial : ℚ)) := by
    rw [chq (by omega : (p + 4) ≤ 2*p+8), show (2*p+8 - (p + 4) : ℕ) = p + 4 by omega]
  have hc9_1 : (Nat.choose (2*p+9) (p + 1) : ℚ) = ((2*p+9).factorial : ℚ) / (((p + 1).factorial : ℚ) * ((p + 8).factorial : ℚ)) := by
    rw [chq (by omega : (p + 1) ≤ 2*p+9), show (2*p+9 - (p + 1) : ℕ) = p + 8 by omega]
  have hc9_4 : (Nat.choose (2*p+9) (p + 4) : ℚ) = ((2*p+9).factorial : ℚ) / (((p + 4).factorial : ℚ) * ((p + 5).factorial : ℚ)) := by
    rw [chq (by omega : (p + 4) ≤ 2*p+9), show (2*p+9 - (p + 4) : ℕ) = p + 5 by omega]
  have hc10_2 : (Nat.choose (2*p+10) (p + 2) : ℚ) = ((2*p+10).factorial : ℚ) / (((p + 2).factorial : ℚ) * ((p + 8).factorial : ℚ)) := by
    rw [chq (by omega : (p + 2) ≤ 2*p+10), show (2*p+10 - (p + 2) : ℕ) = p + 8 by omega]
  have hc10_5 : (Nat.choose (2*p+10) (p + 5) : ℚ) = ((2*p+10).factorial : ℚ) / (((p + 5).factorial : ℚ) * ((p + 5).factorial : ℚ)) := by
    rw [chq (by omega : (p + 5) ≤ 2*p+10), show (2*p+10 - (p + 5) : ℕ) = p + 5 by omega]
  rw [ha1, ha2, ha3, ha4, ha5]
  rw [hc6_0, hc6_3, hc7_0, hc7_3, hc8_1, hc8_4, hc9_1, hc9_4, hc10_2, hc10_5]
  have F0 : ((p + 0).factorial : ℚ) = (p.factorial : ℚ) := by
    simp
  have F1 : ((p + 1).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) : ℚ) := by
    norm_cast; rw [show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F2 : ((p + 2).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) : ℚ) := by
    norm_cast; rw [show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F3 : ((p + 3).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) : ℚ) := by
    norm_cast; rw [show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F4 : ((p + 4).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) : ℚ) := by
    norm_cast; rw [show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F5 : ((p + 5).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) * (↑p + 5) : ℚ) := by
    norm_cast; rw [show (p + 5 : ℕ) = (p + 4) + 1 by omega, Nat.factorial_succ, show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F6 : ((p + 6).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) * (↑p + 5) * (↑p + 6) : ℚ) := by
    norm_cast; rw [show (p + 6 : ℕ) = (p + 5) + 1 by omega, Nat.factorial_succ, show (p + 5 : ℕ) = (p + 4) + 1 by omega, Nat.factorial_succ, show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F7 : ((p + 7).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) * (↑p + 5) * (↑p + 6) * (↑p + 7) : ℚ) := by
    norm_cast; rw [show (p + 7 : ℕ) = (p + 6) + 1 by omega, Nat.factorial_succ, show (p + 6 : ℕ) = (p + 5) + 1 by omega, Nat.factorial_succ, show (p + 5 : ℕ) = (p + 4) + 1 by omega, Nat.factorial_succ, show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F8 : ((p + 8).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) * (↑p + 5) * (↑p + 6) * (↑p + 7) * (↑p + 8) : ℚ) := by
    norm_cast; rw [show (p + 8 : ℕ) = (p + 7) + 1 by omega, Nat.factorial_succ, show (p + 7 : ℕ) = (p + 6) + 1 by omega, Nat.factorial_succ, show (p + 6 : ℕ) = (p + 5) + 1 by omega, Nat.factorial_succ, show (p + 5 : ℕ) = (p + 4) + 1 by omega, Nat.factorial_succ, show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F9 : ((p + 9).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) * (↑p + 5) * (↑p + 6) * (↑p + 7) * (↑p + 8) * (↑p + 9) : ℚ) := by
    norm_cast; rw [show (p + 9 : ℕ) = (p + 8) + 1 by omega, Nat.factorial_succ, show (p + 8 : ℕ) = (p + 7) + 1 by omega, Nat.factorial_succ, show (p + 7 : ℕ) = (p + 6) + 1 by omega, Nat.factorial_succ, show (p + 6 : ℕ) = (p + 5) + 1 by omega, Nat.factorial_succ, show (p + 5 : ℕ) = (p + 4) + 1 by omega, Nat.factorial_succ, show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have G7 : ((2 * p + 7).factorial : ℚ) = ((2 * p + 6).factorial : ℚ) * ((2 * ↑p + 7) : ℚ) := by
    norm_cast; rw [show (2 * p + 7 : ℕ) = (2 * p + 6) + 1 by omega, Nat.factorial_succ]; ring
  have G8 : ((2 * p + 8).factorial : ℚ) = ((2 * p + 6).factorial : ℚ) * ((2 * ↑p + 7) * (2 * ↑p + 8) : ℚ) := by
    norm_cast; rw [show (2 * p + 8 : ℕ) = (2 * p + 7) + 1 by omega, Nat.factorial_succ, show (2 * p + 7 : ℕ) = (2 * p + 6) + 1 by omega, Nat.factorial_succ]; ring
  have G9 : ((2 * p + 9).factorial : ℚ) = ((2 * p + 6).factorial : ℚ) * ((2 * ↑p + 7) * (2 * ↑p + 8) * (2 * ↑p + 9) : ℚ) := by
    norm_cast; rw [show (2 * p + 9 : ℕ) = (2 * p + 8) + 1 by omega, Nat.factorial_succ, show (2 * p + 8 : ℕ) = (2 * p + 7) + 1 by omega, Nat.factorial_succ, show (2 * p + 7 : ℕ) = (2 * p + 6) + 1 by omega, Nat.factorial_succ]; ring
  have G10 : ((2 * p + 10).factorial : ℚ) = ((2 * p + 6).factorial : ℚ) * ((2 * ↑p + 7) * (2 * ↑p + 8) * (2 * ↑p + 9) * (2 * ↑p + 10) : ℚ) := by
    norm_cast; rw [show (2 * p + 10 : ℕ) = (2 * p + 9) + 1 by omega, Nat.factorial_succ, show (2 * p + 9 : ℕ) = (2 * p + 8) + 1 by omega, Nat.factorial_succ, show (2 * p + 8 : ℕ) = (2 * p + 7) + 1 by omega, Nat.factorial_succ, show (2 * p + 7 : ℕ) = (2 * p + 6) + 1 by omega, Nat.factorial_succ]; ring
  have G11 : ((2 * p + 11).factorial : ℚ) = ((2 * p + 6).factorial : ℚ) * ((2 * ↑p + 7) * (2 * ↑p + 8) * (2 * ↑p + 9) * (2 * ↑p + 10) * (2 * ↑p + 11) : ℚ) := by
    norm_cast; rw [show (2 * p + 11 : ℕ) = (2 * p + 10) + 1 by omega, Nat.factorial_succ, show (2 * p + 10 : ℕ) = (2 * p + 9) + 1 by omega, Nat.factorial_succ, show (2 * p + 9 : ℕ) = (2 * p + 8) + 1 by omega, Nat.factorial_succ, show (2 * p + 8 : ℕ) = (2 * p + 7) + 1 by omega, Nat.factorial_succ, show (2 * p + 7 : ℕ) = (2 * p + 6) + 1 by omega, Nat.factorial_succ]; ring
  simp only [F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, G7, G8, G9, G10, G11]
  have hX : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hY : ((2 * p + 6).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * p + 6))
  push_cast
  field_simp [hX, hY]
  ring

set_option maxHeartbeats 100000000 in
theorem case_odd (m : ℕ) (hm : 5 ≤ m) :
  -(((2 * m + 1 : ℕ) : ℚ) + 7) * (5 * ((2 * m + 1 : ℕ) : ℚ) - 34) * a (2 * m + 1)
  + 8 * (-((2 * m + 1 : ℕ) : ℚ) - 14) * a (2 * m + 1 - 1)
  + (27 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 - 83 * ((2 * m + 1 : ℕ) : ℚ) - 428) * a (2 * m + 1 - 2)
  + 8 * (4 * ((2 * m + 1 : ℕ) : ℚ) + 5) * a (2 * m + 1 - 3)
  - 4 * (((2 * m + 1 : ℕ) : ℚ) - 3) * (7 * ((2 * m + 1 : ℕ) : ℚ) - 27) * a (2 * m + 1 - 4)
  = 0 := by
  obtain ⟨p, rfl⟩ : ∃ q, m = q + 5 := ⟨m - 5, by omega⟩
  rw [show (2 * (p + 5) + 1 : ℕ) = 2 * p + 11 by ring]
  rw [show (2 * p + 11 - 1 : ℕ) = 2 * p + 10 by omega]
  rw [show (2 * p + 11 - 2 : ℕ) = 2 * p + 9 by omega]
  rw [show (2 * p + 11 - 3 : ℕ) = 2 * p + 8 by omega]
  rw [show (2 * p + 11 - 4 : ℕ) = 2 * p + 7 by omega]
  have ha1 : a (2*p+11) = (Nat.choose (2*p+11) (p + 5) : ℚ) - (Nat.choose (2*p+11) (p + 2) : ℚ) := by
    rw [a_eq (by omega : (2*p+11) / 2 = p + 5) (by omega : 3 ≤ p + 5), show (p + 5 - 3 : ℕ) = p + 2 by omega]
  have ha2 : a (2*p+10) = (Nat.choose (2*p+10) (p + 5) : ℚ) - (Nat.choose (2*p+10) (p + 2) : ℚ) := by
    rw [a_eq (by omega : (2*p+10) / 2 = p + 5) (by omega : 3 ≤ p + 5), show (p + 5 - 3 : ℕ) = p + 2 by omega]
  have ha3 : a (2*p+9) = (Nat.choose (2*p+9) (p + 4) : ℚ) - (Nat.choose (2*p+9) (p + 1) : ℚ) := by
    rw [a_eq (by omega : (2*p+9) / 2 = p + 4) (by omega : 3 ≤ p + 4), show (p + 4 - 3 : ℕ) = p + 1 by omega]
  have ha4 : a (2*p+8) = (Nat.choose (2*p+8) (p + 4) : ℚ) - (Nat.choose (2*p+8) (p + 1) : ℚ) := by
    rw [a_eq (by omega : (2*p+8) / 2 = p + 4) (by omega : 3 ≤ p + 4), show (p + 4 - 3 : ℕ) = p + 1 by omega]
  have ha5 : a (2*p+7) = (Nat.choose (2*p+7) (p + 3) : ℚ) - (Nat.choose (2*p+7) (p + 0) : ℚ) := by
    rw [a_eq (by omega : (2*p+7) / 2 = p + 3) (by omega : 3 ≤ p + 3), show (p + 3 - 3 : ℕ) = p + 0 by omega]
  have hc7_0 : (Nat.choose (2*p+7) (p + 0) : ℚ) = ((2*p+7).factorial : ℚ) / (((p + 0).factorial : ℚ) * ((p + 7).factorial : ℚ)) := by
    rw [chq (by omega : (p + 0) ≤ 2*p+7), show (2*p+7 - (p + 0) : ℕ) = p + 7 by omega]
  have hc7_3 : (Nat.choose (2*p+7) (p + 3) : ℚ) = ((2*p+7).factorial : ℚ) / (((p + 3).factorial : ℚ) * ((p + 4).factorial : ℚ)) := by
    rw [chq (by omega : (p + 3) ≤ 2*p+7), show (2*p+7 - (p + 3) : ℕ) = p + 4 by omega]
  have hc8_1 : (Nat.choose (2*p+8) (p + 1) : ℚ) = ((2*p+8).factorial : ℚ) / (((p + 1).factorial : ℚ) * ((p + 7).factorial : ℚ)) := by
    rw [chq (by omega : (p + 1) ≤ 2*p+8), show (2*p+8 - (p + 1) : ℕ) = p + 7 by omega]
  have hc8_4 : (Nat.choose (2*p+8) (p + 4) : ℚ) = ((2*p+8).factorial : ℚ) / (((p + 4).factorial : ℚ) * ((p + 4).factorial : ℚ)) := by
    rw [chq (by omega : (p + 4) ≤ 2*p+8), show (2*p+8 - (p + 4) : ℕ) = p + 4 by omega]
  have hc9_1 : (Nat.choose (2*p+9) (p + 1) : ℚ) = ((2*p+9).factorial : ℚ) / (((p + 1).factorial : ℚ) * ((p + 8).factorial : ℚ)) := by
    rw [chq (by omega : (p + 1) ≤ 2*p+9), show (2*p+9 - (p + 1) : ℕ) = p + 8 by omega]
  have hc9_4 : (Nat.choose (2*p+9) (p + 4) : ℚ) = ((2*p+9).factorial : ℚ) / (((p + 4).factorial : ℚ) * ((p + 5).factorial : ℚ)) := by
    rw [chq (by omega : (p + 4) ≤ 2*p+9), show (2*p+9 - (p + 4) : ℕ) = p + 5 by omega]
  have hc10_2 : (Nat.choose (2*p+10) (p + 2) : ℚ) = ((2*p+10).factorial : ℚ) / (((p + 2).factorial : ℚ) * ((p + 8).factorial : ℚ)) := by
    rw [chq (by omega : (p + 2) ≤ 2*p+10), show (2*p+10 - (p + 2) : ℕ) = p + 8 by omega]
  have hc10_5 : (Nat.choose (2*p+10) (p + 5) : ℚ) = ((2*p+10).factorial : ℚ) / (((p + 5).factorial : ℚ) * ((p + 5).factorial : ℚ)) := by
    rw [chq (by omega : (p + 5) ≤ 2*p+10), show (2*p+10 - (p + 5) : ℕ) = p + 5 by omega]
  have hc11_2 : (Nat.choose (2*p+11) (p + 2) : ℚ) = ((2*p+11).factorial : ℚ) / (((p + 2).factorial : ℚ) * ((p + 9).factorial : ℚ)) := by
    rw [chq (by omega : (p + 2) ≤ 2*p+11), show (2*p+11 - (p + 2) : ℕ) = p + 9 by omega]
  have hc11_5 : (Nat.choose (2*p+11) (p + 5) : ℚ) = ((2*p+11).factorial : ℚ) / (((p + 5).factorial : ℚ) * ((p + 6).factorial : ℚ)) := by
    rw [chq (by omega : (p + 5) ≤ 2*p+11), show (2*p+11 - (p + 5) : ℕ) = p + 6 by omega]
  rw [ha1, ha2, ha3, ha4, ha5]
  rw [hc7_0, hc7_3, hc8_1, hc8_4, hc9_1, hc9_4, hc10_2, hc10_5, hc11_2, hc11_5]
  have F0 : ((p + 0).factorial : ℚ) = (p.factorial : ℚ) := by
    simp
  have F1 : ((p + 1).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) : ℚ) := by
    norm_cast; rw [show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F2 : ((p + 2).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) : ℚ) := by
    norm_cast; rw [show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F3 : ((p + 3).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) : ℚ) := by
    norm_cast; rw [show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F4 : ((p + 4).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) : ℚ) := by
    norm_cast; rw [show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F5 : ((p + 5).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) * (↑p + 5) : ℚ) := by
    norm_cast; rw [show (p + 5 : ℕ) = (p + 4) + 1 by omega, Nat.factorial_succ, show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F6 : ((p + 6).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) * (↑p + 5) * (↑p + 6) : ℚ) := by
    norm_cast; rw [show (p + 6 : ℕ) = (p + 5) + 1 by omega, Nat.factorial_succ, show (p + 5 : ℕ) = (p + 4) + 1 by omega, Nat.factorial_succ, show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F7 : ((p + 7).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) * (↑p + 5) * (↑p + 6) * (↑p + 7) : ℚ) := by
    norm_cast; rw [show (p + 7 : ℕ) = (p + 6) + 1 by omega, Nat.factorial_succ, show (p + 6 : ℕ) = (p + 5) + 1 by omega, Nat.factorial_succ, show (p + 5 : ℕ) = (p + 4) + 1 by omega, Nat.factorial_succ, show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F8 : ((p + 8).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) * (↑p + 5) * (↑p + 6) * (↑p + 7) * (↑p + 8) : ℚ) := by
    norm_cast; rw [show (p + 8 : ℕ) = (p + 7) + 1 by omega, Nat.factorial_succ, show (p + 7 : ℕ) = (p + 6) + 1 by omega, Nat.factorial_succ, show (p + 6 : ℕ) = (p + 5) + 1 by omega, Nat.factorial_succ, show (p + 5 : ℕ) = (p + 4) + 1 by omega, Nat.factorial_succ, show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have F9 : ((p + 9).factorial : ℚ) = (p.factorial : ℚ) * ((↑p + 1) * (↑p + 2) * (↑p + 3) * (↑p + 4) * (↑p + 5) * (↑p + 6) * (↑p + 7) * (↑p + 8) * (↑p + 9) : ℚ) := by
    norm_cast; rw [show (p + 9 : ℕ) = (p + 8) + 1 by omega, Nat.factorial_succ, show (p + 8 : ℕ) = (p + 7) + 1 by omega, Nat.factorial_succ, show (p + 7 : ℕ) = (p + 6) + 1 by omega, Nat.factorial_succ, show (p + 6 : ℕ) = (p + 5) + 1 by omega, Nat.factorial_succ, show (p + 5 : ℕ) = (p + 4) + 1 by omega, Nat.factorial_succ, show (p + 4 : ℕ) = (p + 3) + 1 by omega, Nat.factorial_succ, show (p + 3 : ℕ) = (p + 2) + 1 by omega, Nat.factorial_succ, show (p + 2 : ℕ) = (p + 1) + 1 by omega, Nat.factorial_succ, show (p + 1 : ℕ) = (p + 0) + 1 by omega, Nat.factorial_succ, Nat.add_zero p]; ring
  have G7 : ((2 * p + 7).factorial : ℚ) = ((2 * p + 6).factorial : ℚ) * ((2 * ↑p + 7) : ℚ) := by
    norm_cast; rw [show (2 * p + 7 : ℕ) = (2 * p + 6) + 1 by omega, Nat.factorial_succ]; ring
  have G8 : ((2 * p + 8).factorial : ℚ) = ((2 * p + 6).factorial : ℚ) * ((2 * ↑p + 7) * (2 * ↑p + 8) : ℚ) := by
    norm_cast; rw [show (2 * p + 8 : ℕ) = (2 * p + 7) + 1 by omega, Nat.factorial_succ, show (2 * p + 7 : ℕ) = (2 * p + 6) + 1 by omega, Nat.factorial_succ]; ring
  have G9 : ((2 * p + 9).factorial : ℚ) = ((2 * p + 6).factorial : ℚ) * ((2 * ↑p + 7) * (2 * ↑p + 8) * (2 * ↑p + 9) : ℚ) := by
    norm_cast; rw [show (2 * p + 9 : ℕ) = (2 * p + 8) + 1 by omega, Nat.factorial_succ, show (2 * p + 8 : ℕ) = (2 * p + 7) + 1 by omega, Nat.factorial_succ, show (2 * p + 7 : ℕ) = (2 * p + 6) + 1 by omega, Nat.factorial_succ]; ring
  have G10 : ((2 * p + 10).factorial : ℚ) = ((2 * p + 6).factorial : ℚ) * ((2 * ↑p + 7) * (2 * ↑p + 8) * (2 * ↑p + 9) * (2 * ↑p + 10) : ℚ) := by
    norm_cast; rw [show (2 * p + 10 : ℕ) = (2 * p + 9) + 1 by omega, Nat.factorial_succ, show (2 * p + 9 : ℕ) = (2 * p + 8) + 1 by omega, Nat.factorial_succ, show (2 * p + 8 : ℕ) = (2 * p + 7) + 1 by omega, Nat.factorial_succ, show (2 * p + 7 : ℕ) = (2 * p + 6) + 1 by omega, Nat.factorial_succ]; ring
  have G11 : ((2 * p + 11).factorial : ℚ) = ((2 * p + 6).factorial : ℚ) * ((2 * ↑p + 7) * (2 * ↑p + 8) * (2 * ↑p + 9) * (2 * ↑p + 10) * (2 * ↑p + 11) : ℚ) := by
    norm_cast; rw [show (2 * p + 11 : ℕ) = (2 * p + 10) + 1 by omega, Nat.factorial_succ, show (2 * p + 10 : ℕ) = (2 * p + 9) + 1 by omega, Nat.factorial_succ, show (2 * p + 9 : ℕ) = (2 * p + 8) + 1 by omega, Nat.factorial_succ, show (2 * p + 8 : ℕ) = (2 * p + 7) + 1 by omega, Nat.factorial_succ, show (2 * p + 7 : ℕ) = (2 * p + 6) + 1 by omega, Nat.factorial_succ]; ring
  simp only [F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, G7, G8, G9, G10, G11]
  have hX : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hY : ((2 * p + 6).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * p + 6))
  push_cast
  field_simp [hX, hY]
  ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a026021.main := by
  intro n hn
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ 10 ≤ n from by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | h10
  · exact OMA.Aux.sc4
  · exact OMA.Aux.sc5
  · exact OMA.Aux.sc6
  · exact OMA.Aux.sc7
  · exact OMA.Aux.sc8
  · exact OMA.Aux.sc9
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact OMA.Aux.case_even m (by omega)
    · exact OMA.Aux.case_odd m (by omega)
```
