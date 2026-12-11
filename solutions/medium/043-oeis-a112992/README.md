# 043 · A112992: Numbers k such that ceiling(2^(2^k mod k)/3) is odd.

- **Problem id:** `oeis-a112992` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A112992
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a112992 (open at launch; first solved there 2026-11-27; reference proof 30 lines)
- **Exactly what the model saw:** [`problems/medium/043-oeis-a112992/`](../../../problems/medium/043-oeis-a112992/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: the odd values of ceiling(2^(2^k mod k)/3) are Jacobsthal numbers (and the even values are 1 plus a Jacobsthal number).

## Lean target

`OMA.S_oeis_a112992.main` in `OMAStatements.S_oeis_a112992`:

```lean
theorem main :
    ∀ k : ℕ, 1 ≤ k →
      (Odd (c k) → ∃ j : ℕ, c k = (J j : ℤ)) ∧
      (Even (c k) → ∃ j : ℕ, c k = (J j : ℤ) + 1)
```

## Outcome

**Solved** on attempt 1 of 3 (50,527 output tokens, proof).

Totals over all attempts: 1 attempt(s), 50,527 output tokens, 707,777 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 50,527 | 65,378 | 707,777 | 24 | 25 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a112992
import Mathlib

open OMA.S_oeis_a112992

namespace OMA.Aux

lemma J_rec (n : ℕ) : J (n + 2) = J (n + 1) + 2 * J n := rfl

lemma J_pos_odd (n : ℕ) : Odd (J (n + 1)) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [J_rec]
    obtain ⟨a, ha⟩ := ih
    exact ⟨a + J k, by omega⟩

lemma J_odd_of_pos : ∀ m : ℕ, 1 ≤ m → Odd (J m) := by
  intro m hm
  cases m with
  | zero => contradiction
  | succ p => exact J_pos_odd p

lemma ceil_add_third (a : ℤ) : ⌈((a : ℚ) + (1 : ℚ) / 3)⌉ = a + 1 := by
  rw [Int.ceil_eq_iff]
  constructor <;> norm_num

lemma ceil_sub_third (a : ℤ) : ⌈((a : ℚ) - (1 : ℚ) / 3)⌉ = a := by
  rw [Int.ceil_eq_iff]
  constructor <;> norm_num

lemma pow2_pair : ∀ n : ℕ,
    (((2 : ℚ) ^ (2 * n)) = 3 * (J (2 * n) : ℚ) + 1) ∧
      (((2 : ℚ) ^ (2 * n + 1)) = 3 * (J (2 * n + 1) : ℚ) - 1) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> norm_num [J]
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    have r1 : ((J (2 * (k + 1)) : ℚ)) = (J (2 * k + 1) : ℚ) + 2 * (J (2 * k) : ℚ) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, J_rec (2 * k)]
      push_cast
      ring
    have r2 : ((J (2 * (k + 1) + 1) : ℚ)) = (J (2 * k + 2) : ℚ) + 2 * (J (2 * k + 1) : ℚ) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, J_rec (2 * k + 1),
        show 2 * k + 1 + 1 = 2 * k + 2 by ring]
      push_cast
      ring
    have r3 : ((J (2 * k + 2) : ℚ)) = (J (2 * k + 1) : ℚ) + 2 * (J (2 * k) : ℚ) := by
      rw [J_rec (2 * k)]
      push_cast
      ring
    have pw0 : ((2 : ℚ) ^ (2 * k + 1)) = (2 : ℚ) ^ (2 * k) * 2 := by
      rw [pow_add]
      norm_num
    have pw1 : ((2 : ℚ) ^ (2 * (k + 1))) = (2 : ℚ) ^ (2 * k) * 4 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      norm_num
    have pw2 : ((2 : ℚ) ^ (2 * (k + 1) + 1)) = (2 : ℚ) ^ (2 * k + 1) * 4 := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add]
      norm_num
    refine ⟨?_, ?_⟩
    · rw [pw1, r1]
      linarith
    · rw [pw2, r2, r3]
      linarith

lemma div3_add (a : ℚ) : (3 * a + 1) / 3 = a + (1 : ℚ) / 3 := by
  field_simp

lemma div3_sub (a : ℚ) : (3 * a - 1) / 3 = a - (1 : ℚ) / 3 := by
  field_simp

lemma ceil_two_mul (n : ℕ) : ⌈((2 : ℚ) ^ (2 * n)) / 3⌉ = (J (2 * n) : ℤ) + 1 := by
  have h := (pow2_pair n).1
  rw [h, div3_add]
  exact ceil_add_third (J (2 * n))

lemma ceil_two_mul_add_one (n : ℕ) : ⌈((2 : ℚ) ^ (2 * n + 1)) / 3⌉ = (J (2 * n + 1) : ℤ) := by
  have h := (pow2_pair n).2
  rw [h, div3_sub]
  exact ceil_sub_third (J (2 * n + 1))

lemma odd_not_even (x : ℤ) (h1 : Odd x) (h2 : Even x) : False := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  omega

lemma even_add_one_of_odd (x : ℤ) (h : Odd x) : Even (x + 1) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a + 1, by omega⟩

lemma key (m : ℕ) :
    (Odd ⌈((2 : ℚ) ^ m) / 3⌉ → ∃ j : ℕ, ⌈((2 : ℚ) ^ m) / 3⌉ = (J j : ℤ)) ∧
      (Even ⌈((2 : ℚ) ^ m) / 3⌉ → ∃ j : ℕ, ⌈((2 : ℚ) ^ m) / 3⌉ = (J j : ℤ) + 1) := by
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [← two_mul, ceil_two_mul] at hodd ⊢
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exact ⟨1, rfl⟩
      · exfalso
        have ho : Odd ((J (2 * n) : ℕ) : ℤ) := by
          obtain ⟨t, ht⟩ := J_odd_of_pos (2 * n) (by omega)
          exact ⟨(t : ℤ), by rw [ht]; push_cast; rfl⟩
        exact odd_not_even _ hodd (even_add_one_of_odd _ ho)
    · rw [ceil_two_mul_add_one]
      exact ⟨2 * n + 1, rfl⟩
  · rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [← two_mul]
      exact ⟨2 * n, ceil_two_mul n⟩
    · rw [ceil_two_mul_add_one] at heven ⊢
      exfalso
      have ho : Odd ((J (2 * n + 1) : ℕ) : ℤ) := by
        obtain ⟨t, ht⟩ := J_odd_of_pos (2 * n + 1) (by omega)
        exact ⟨(t : ℤ), by rw [ht]; push_cast; rfl⟩
      exact odd_not_even _ ho heven

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a112992.main := by
  intro k hk
  exact OMA.Aux.key (2 ^ k % k)
```
