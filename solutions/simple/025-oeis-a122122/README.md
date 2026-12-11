# 025 · A122122: a(0) = 1; for n>0, a(n) = 2*(n+2)*4^(n-2)-(n/4)*((3-4*n)/(1-2*n))*binomial(2*n,n).

- **Problem id:** `oeis-a122122` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A122122
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a122122 (open at launch; first solved there 2026-11-28; reference proof 13 lines)
- **Exactly what the model saw:** [`problems/simple/025-oeis-a122122/`](../../../problems/simple/025-oeis-a122122/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: n*(4*n^2-21*n+19)*a(n) +2*(-16*n^3+80*n^2-77*n+3)*a(n-1) +8*(2*n-3)*(4*n^2-13*n+2)*a(n-2)=0. · Conjecture: n*a(n) +2*(-4*n-1)*a(n-1) +72*a(n-2) +32*(4*n-15)*a(n-3) +128*(-2*n+7)*a(n-4)=0.

## Lean target

`OMA.S_oeis_a122122.main` in `OMAStatements.S_oeis_a122122`:

```lean
theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (n : ℚ) * (4 * (n : ℚ) ^ 2 - 21 * n + 19) * a (n + 1)
        + 2 * (-16 * (n : ℚ) ^ 3 + 80 * (n : ℚ) ^ 2 - 77 * n + 3) * a n
        + 8 * (2 * (n : ℚ) - 3) * (4 * (n : ℚ) ^ 2 - 13 * n + 2) * a (n - 1) = 0) ∧
    (∀ n : ℕ, 4 ≤ n →
      (n : ℚ) * a (n + 1) + 2 * (-4 * (n : ℚ) - 1) * a n + 72 * a (n - 1)
        + 32 * (4 * (n : ℚ) - 15) * a (n - 2) + 128 * (-2 * (n : ℚ) + 7) * a (n - 3) = 0)
```

## Outcome

**Solved** on attempt 1 of 3 (99,824 output tokens, proof).

Totals over all attempts: 1 attempt(s), 99,824 output tokens, 4,365,900 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 99,824 | 157,020 | 4,365,900 | 59 | 63 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a122122

open OMA.S_oeis_a122122

namespace OMA.Aux

lemma a_val (m : ℕ) (hm : 1 ≤ m) :
    a m = 2 * ((m : ℚ) + 2) * (4 : ℚ) ^ ((m : ℤ) - 2)
      - ((m : ℚ) / 4) * ((3 - 4 * (m : ℚ)) / (1 - 2 * (m : ℚ))) * (((2 * m).choose m : ℕ) : ℚ) := by
  unfold a
  rw [if_neg (by omega : m ≠ 0)]

lemma choose_up_nat (n : ℕ) :
    (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n :=
  calc
    (n + 1) * (2 * (n + 1)).choose (n + 1) = (2 * n + 2).choose (n + 1) * (n + 1) := mul_comm _ _
    _ = (2 * n + 1).choose n * (2 * n + 2) := by rw [Nat.choose_succ_right_eq, Nat.choose_mul_succ_eq]
    _ = 2 * ((2 * n + 1).choose n * (n + 1)) := by ring
    _ = 2 * ((2 * n + 1).choose n * (2 * n + 1 - n)) := by
      rw [Nat.two_mul n, Nat.add_assoc, Nat.add_sub_cancel_left]
    _ = 2 * ((2 * n).choose n * (2 * n + 1)) := by rw [Nat.choose_mul_succ_eq]
    _ = 2 * (2 * n + 1) * (2 * n).choose n := by rw [Nat.mul_assoc, Nat.mul_comm (2 * n + 1)]

lemma choose_up_qmul (n : ℕ) :
    ((n : ℚ) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) =
      (2 * (2 * (n : ℚ) + 1)) * (((2 * n).choose n : ℕ) : ℚ) := by
  norm_cast
  exact choose_up_nat n

lemma nonzero_n1 (n : ℕ) : ((n : ℚ) + 1) ≠ 0 := by
  have : (0 : ℚ) ≤ (n : ℚ) := by positivity
  linarith

lemma choose_up_qdiv (n : ℕ) :
    (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) =
      (2 * (2 * (n : ℚ) + 1) / ((n : ℚ) + 1)) * (((2 * n).choose n : ℕ) : ℚ) := by
  have hd : ((n : ℚ) + 1) ≠ 0 := nonzero_n1 n
  have h0 : ((n : ℚ) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) / ((n : ℚ) + 1)
      = (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) := mul_div_cancel_left₀ _ hd
  calc (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ)
      = ((n : ℚ) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) / ((n : ℚ) + 1) := h0.symm
    _ = (2 * (2 * (n : ℚ) + 1)) * (((2 * n).choose n : ℕ) : ℚ) / ((n : ℚ) + 1) := by
        rw [choose_up_qmul n]
    _ = (2 * (2 * (n : ℚ) + 1) / ((n : ℚ) + 1)) * (((2 * n).choose n : ℕ) : ℚ) := by
        rw [div_mul_eq_mul_div]

lemma cast_sub1 (m : ℕ) (hm : 1 ≤ m) : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
  rw [Nat.cast_sub hm, Nat.cast_one]

lemma choose_down_qmul (m : ℕ) (hm : 1 ≤ m) :
    (2 * (2 * (m : ℚ) - 1)) * (((2 * (m - 1)).choose (m - 1) : ℕ) : ℚ) =
      (m : ℚ) * (((2 * m).choose m : ℕ) : ℚ) := by
  have h := choose_up_qmul (m - 1)
  have h1 : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
    rw [cast_sub1 m hm]
    ring
  have h2 : (2 : ℚ) * ((m - 1 : ℕ) : ℚ) + 1 = 2 * (m : ℚ) - 1 := by
    rw [cast_sub1 m hm]; ring
  have h3 : (((2 * ((m - 1 : ℕ) + 1)).choose ((m - 1 : ℕ) + 1) : ℕ) : ℚ) =
      (((2 * m).choose m : ℕ) : ℚ) := by
    congr <;> omega
  rw [h1, h2, h3] at h
  rw [← h]

lemma nonzero_d (m : ℕ) (hm : 1 ≤ m) : (2 : ℚ) * (2 * (m : ℚ) - 1) ≠ 0 := by
  have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  linarith

lemma choose_down_qdiv (m : ℕ) (hm : 1 ≤ m) :
    (((2 * (m - 1)).choose (m - 1) : ℕ) : ℚ) =
      ((m : ℚ) / (2 * (2 * (m : ℚ) - 1))) * (((2 * m).choose m : ℕ) : ℚ) := by
  have hd : (2 : ℚ) * (2 * (m : ℚ) - 1) ≠ 0 := nonzero_d m hm
  have h0 : (2 * (2 * (m : ℚ) - 1)) * (((2 * (m - 1)).choose (m - 1) : ℕ) : ℚ)
      / (2 * (2 * (m : ℚ) - 1)) = (((2 * (m - 1)).choose (m - 1) : ℕ) : ℚ) :=
    mul_div_cancel_left₀ _ hd
  calc (((2 * (m - 1)).choose (m - 1) : ℕ) : ℚ)
      = (2 * (2 * (m : ℚ) - 1)) * (((2 * (m - 1)).choose (m - 1) : ℕ) : ℚ)
          / (2 * (2 * (m : ℚ) - 1)) := h0.symm
    _ = (m : ℚ) * (((2 * m).choose m : ℕ) : ℚ) / (2 * (2 * (m : ℚ) - 1)) := by
        rw [choose_down_qmul m hm]
    _ = ((m : ℚ) / (2 * (2 * (m : ℚ) - 1))) * (((2 * m).choose m : ℕ) : ℚ) := by
        rw [div_mul_eq_mul_div]

lemma pow4_up (n : ℕ) :
    (4 : ℚ) ^ ((((n + 1 : ℕ) : ℤ)) - 2) = (4 : ℚ) ^ ((n : ℤ) - 2) * 4 := by
  have h : (((n + 1 : ℕ) : ℤ) - 2 : ℤ) = ((n : ℤ) - 2) + 1 := by omega
  rw [h, zpow_add_one₀ (by norm_num : (4 : ℚ) ≠ 0)]

lemma pow4_down (n k : ℕ) (hk : k ≤ n) :
    (4 : ℚ) ^ ((((n - k : ℕ) : ℤ)) - 2) = (4 : ℚ) ^ ((n : ℤ) - 2) / (4 : ℚ) ^ k := by
  have h : (((n - k : ℕ) : ℤ) - 2 : ℤ) = ((n : ℤ) - 2) - (k : ℤ) := by omega
  rw [h, zpow_sub₀ (by norm_num : (4 : ℚ) ≠ 0)]
  simp [div_eq_mul_inv]

lemma pow4_down1 (n : ℕ) (hn : 1 ≤ n) :
    (4 : ℚ) ^ ((((n - 1 : ℕ) : ℤ)) - 2) = (4 : ℚ) ^ ((n : ℤ) - 2) / 4 := by
  rw [pow4_down n 1 hn]
  norm_num

lemma pow4_down2 (n : ℕ) (hn : 2 ≤ n) :
    (4 : ℚ) ^ ((((n - 2 : ℕ) : ℤ)) - 2) = (4 : ℚ) ^ ((n : ℤ) - 2) / 16 := by
  rw [pow4_down n 2 hn]
  norm_num

lemma pow4_down3 (n : ℕ) (hn : 3 ≤ n) :
    (4 : ℚ) ^ ((((n - 3 : ℕ) : ℤ)) - 2) = (4 : ℚ) ^ ((n : ℤ) - 2) / 64 := by
  rw [pow4_down n 3 hn]
  norm_num


lemma cast_add1 (n : ℕ) : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by
  rw [Nat.cast_add, Nat.cast_one]

lemma cast_sub2 (n : ℕ) (hn : 2 ≤ n) : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
  rw [Nat.cast_sub hn, Nat.cast_ofNat]

lemma cast_sub3 (n : ℕ) (hn : 3 ≤ n) : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
  rw [Nat.cast_sub hn, Nat.cast_ofNat]

/-- B_{n-2} in terms of B_n. -/
lemma choose_down2_qdiv (n : ℕ) (hn : 2 ≤ n) :
    (((2 * (n - 2)).choose (n - 2) : ℕ) : ℚ)
      = ((n : ℚ) - 1) / (2 * (2 * ((n : ℚ) - 1) - 1)) *
          ((n : ℚ) / (2 * (2 * (n : ℚ) - 1)) * (((2 * n).choose n : ℕ) : ℚ)) := by
  have h1 : (((2 * (n - 2)).choose (n - 2) : ℕ) : ℚ)
      = (((2 * ((n - 1) - 1)).choose ((n - 1) - 1) : ℕ) : ℚ) := by
    rw [show (2 * (n - 2) : ℕ) = 2 * ((n - 1) - 1) by omega,
      show (n - 2 : ℕ) = (n - 1) - 1 by omega]
  rw [h1, choose_down_qdiv (n - 1) (by omega : 1 ≤ n - 1), cast_sub1 n (by omega : 1 ≤ n)]
  rw [choose_down_qdiv n (by omega : 1 ≤ n)]

/-- B_{n-3} in terms of B_n. -/
lemma choose_down3_qdiv (n : ℕ) (hn : 3 ≤ n) :
    (((2 * (n - 3)).choose (n - 3) : ℕ) : ℚ)
      = ((n : ℚ) - 2) / (2 * (2 * ((n : ℚ) - 2) - 1)) *
          (((n : ℚ) - 1) / (2 * (2 * ((n : ℚ) - 1) - 1)) *
            ((n : ℚ) / (2 * (2 * (n : ℚ) - 1)) * (((2 * n).choose n : ℕ) : ℚ))) := by
  have h1 : (((2 * (n - 3)).choose (n - 3) : ℕ) : ℚ)
      = (((2 * ((n - 2) - 1)).choose ((n - 2) - 1) : ℕ) : ℚ) := by
    rw [show (2 * (n - 3) : ℕ) = 2 * ((n - 2) - 1) by omega,
      show (n - 3 : ℕ) = (n - 2) - 1 by omega]
  rw [h1, choose_down_qdiv (n - 2) (by omega : 1 ≤ n - 2)]
  rw [show (((n - 2 : ℕ) : ℚ)) = (n : ℚ) - 2 by rw [cast_sub2 n (by omega : 2 ≤ n)]]
  rw [choose_down2_qdiv n (by omega : 2 ≤ n)]

end OMA.Aux

open OMA.Aux OMA.S_oeis_a122122

theorem part1 (n : ℕ) (hn : 2 ≤ n) :
    (n : ℚ) * (4 * (n : ℚ) ^ 2 - 21 * n + 19) * a (n + 1)
      + 2 * (-16 * (n : ℚ) ^ 3 + 80 * (n : ℚ) ^ 2 - 77 * n + 3) * a n
      + 8 * (2 * (n : ℚ) - 3) * (4 * (n : ℚ) ^ 2 - 13 * n + 2) * a (n - 1) = 0 := by
  rw [a_val (n + 1) (by omega), a_val n (by omega), a_val (n - 1) (by omega)]
  rw [pow4_up n, pow4_down1 n (by omega)]
  rw [choose_up_qdiv n, choose_down_qdiv n (by omega)]
  rw [cast_add1 n, cast_sub1 n (by omega)]
  have hnq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (1 : ℚ) - 2 * ((n : ℚ) + 1) ≠ 0 := by linarith
  have h2 : (2 : ℚ) * (n : ℚ) + 1 ≠ 0 := by linarith
  have h3 : (1 : ℚ) - 2 * (n : ℚ) ≠ 0 := by linarith
  have h4 : (2 : ℚ) * (n : ℚ) - 1 ≠ 0 := by linarith
  have h5 : (1 : ℚ) - 2 * ((n : ℚ) - 1) ≠ 0 := by linarith
  have h6 : (2 : ℚ) * ((n : ℚ) - 1) - 1 ≠ 0 := by linarith
  have h7 : (n : ℚ) + 1 ≠ 0 := by linarith
  generalize (4 : ℚ) ^ ((n : ℤ) - 2) = X
  generalize (((2 * n).choose n : ℕ) : ℚ) = C
  field_simp [h1, h2, h3, h4, h5, h6, h7]
  field_simp [h1, h2, h3, h4, h5, h6, h7]
  ring

theorem part2 (n : ℕ) (hn : 4 ≤ n) :
    (n : ℚ) * a (n + 1) + 2 * (-4 * (n : ℚ) - 1) * a n + 72 * a (n - 1)
      + 32 * (4 * (n : ℚ) - 15) * a (n - 2) + 128 * (-2 * (n : ℚ) + 7) * a (n - 3) = 0 := by
  rw [a_val (n + 1) (by omega), a_val n (by omega), a_val (n - 1) (by omega),
    a_val (n - 2) (by omega), a_val (n - 3) (by omega)]
  rw [pow4_up n, pow4_down1 n (by omega), pow4_down2 n (by omega), pow4_down3 n (by omega)]
  rw [choose_up_qdiv n, choose_down_qdiv n (by omega), choose_down2_qdiv n (by omega),
    choose_down3_qdiv n (by omega)]
  rw [cast_add1 n, cast_sub1 n (by omega), cast_sub2 n (by omega), cast_sub3 n (by omega)]

  have hnq : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (1 : ℚ) - 2 * ((n : ℚ) + 1) ≠ 0 := by linarith
  have h2 : (2 : ℚ) * (n : ℚ) + 1 ≠ 0 := by linarith
  have h3 : (1 : ℚ) - 2 * (n : ℚ) ≠ 0 := by linarith
  have h4 : (2 : ℚ) * (n : ℚ) - 1 ≠ 0 := by linarith
  have h5 : (1 : ℚ) - 2 * ((n : ℚ) - 1) ≠ 0 := by linarith
  have h6 : (2 : ℚ) * ((n : ℚ) - 1) - 1 ≠ 0 := by linarith
  have h7 : (1 : ℚ) - 2 * ((n : ℚ) - 2) ≠ 0 := by linarith
  have h8 : (2 : ℚ) * ((n : ℚ) - 2) - 1 ≠ 0 := by linarith
  have h9 : (1 : ℚ) - 2 * ((n : ℚ) - 3) ≠ 0 := by linarith
  have h10 : (2 : ℚ) * ((n : ℚ) - 3) - 1 ≠ 0 := by linarith
  have h11 : (n : ℚ) + 1 ≠ 0 := by linarith
  generalize (4 : ℚ) ^ ((n : ℤ) - 2) = X
  generalize (((2 * n).choose n : ℕ) : ℚ) = C
  field_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  field_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a122122.main := by
  exact ⟨part1, part2⟩
```
