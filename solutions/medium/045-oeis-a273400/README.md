# 045 · A273400: a(n) = Catalan(Catalan(Catalan(n))).

- **Problem id:** `oeis-a273400` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A273400
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a273400 (open at launch; first solved there 2026-11-27; reference proof 32 lines)
- **Exactly what the model saw:** [`problems/medium/045-oeis-a273400/`](../../../problems/medium/045-oeis-a273400/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture. The number of digits of a(n) grows asymptotically faster than Catalan(n), i.e., only a finite number of terms of a(n) has the number of digits less than the value of Catalan(n).

## Lean target

`OMA.S_oeis_a273400.main` in `OMAStatements.S_oeis_a273400`:

```lean
theorem main : {n : ℕ | (Nat.digits 10 (a n)).length < catalan n}.Finite
```

## Outcome

**Solved** on attempt 2 of 3 (89,973 output tokens, proof).

Totals over all attempts: 2 attempt(s), 94,560 output tokens, 2,978,787 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | timeout | 4,587 | 8,452 | 27,631 | 5 | 5 | 0 |
| 2 | solved | 89,973 | 134,783 | 2,951,156 | 49 | 49 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a273400
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Finitely many Catalan triple iterates have fewer decimal digits than `catalan n`

We show that for every `n ≥ 4` the number of decimal digits of
`a n = catalan (catalan (catalan n))` is at least `catalan n`; hence the set of
exceptional indices is contained in `{0, 1, 2, 3}`, which is finite.
-/

namespace OMA
open Nat Finset

/-- Extract one summand of a sum of nonnegative terms. -/
lemma oma_single_le_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (a : ι)
    (ha : a ∈ s) : f a ≤ s.sum f := by
  rw [← Finset.sum_erase_add s f ha]
  exact Nat.le_add_left _ _

/-- `catalan (n + 1) ≥ 2 * catalan n` for `n ≥ 1`. -/
lemma cat_double : ∀ n, 1 ≤ n → 2 * catalan n ≤ catalan (n + 1) := by
  intro n hn
  rw [catalan_succ']
  have h1 : ((0, n) : ℕ × ℕ) ∈ Finset.antidiagonal n := by
    simp [Finset.mem_antidiagonal]
  have hne : ((n, 0) : ℕ × ℕ) ≠ (0, n) := by
    intro h; have := congrArg Prod.fst h; simp at this; omega
  have h2 : ((n, 0) : ℕ × ℕ) ∈ Finset.erase (Finset.antidiagonal n) ((0, n) : ℕ × ℕ) :=
    Finset.mem_erase.mpr ⟨hne, by simp [Finset.mem_antidiagonal]⟩
  have key :
      catalan n * catalan 0 ≤
        Finset.sum (Finset.erase (Finset.antidiagonal n) ((0, n) : ℕ × ℕ))
          (fun ij => catalan ij.1 * catalan ij.2) :=
    oma_single_le_sum _ (fun ij => catalan ij.1 * catalan ij.2) _ h2
  rw [← Finset.sum_erase_add (Finset.antidiagonal n) (fun ij => catalan ij.1 * catalan ij.2) h1]
  have hz : catalan 0 = 1 := catalan_zero
  rw [hz] at key ⊢
  ring_nf at key ⊢
  omega

/-- `1 ≤ catalan m` for every `m`. -/
lemma catalan_pos' (m : ℕ) : 1 ≤ catalan m := by
  cases m with
  | zero => rw [catalan_zero]
  | succ k =>
      refine Nat.le_induction (m := 1) (P := fun n _ => 1 ≤ catalan n) (by rw [catalan_one]) ?_
        (k + 1) (by omega)
      intro j hj hle
      have h := cat_double j hj
      omega

/-- Catalan is monotone on `{1, 2, …}`. -/
lemma cat_mono (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : catalan a ≤ catalan b := by
  refine Nat.le_induction (m := a) (P := fun n _ => catalan a ≤ catalan n) le_rfl ?_ b hab
  intro k hk hle
  exact Nat.le_trans hle (Nat.le_trans (by omega : catalan k ≤ 2 * catalan k)
    (cat_double k (Nat.le_trans ha hk)))

/-- `2 ^ m ≤ catalan m` for `m ≥ 6`. -/
lemma pow_le_cat : ∀ m, 6 ≤ m → 2 ^ m ≤ catalan m := by
  intro m hm
  refine Nat.le_induction (m := 6) (P := fun n _ => 2 ^ n ≤ catalan n) ?_ ?_ m hm
  · norm_num [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  · intro k hk hle
    calc
      2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      _ ≤ 2 * catalan k := Nat.mul_le_mul_left 2 hle
      _ ≤ catalan (k + 1) := cat_double k (by omega)

/-- `6 ≤ catalan n` for `n ≥ 4`. -/
lemma cat_ge_six (n : ℕ) (hn : 4 ≤ n) : 6 ≤ catalan n := by
  have h := cat_mono 4 n (by decide) hn
  have h4 : catalan 4 = 14 := by norm_num [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  omega

/-- `4 * k ≤ 2 ^ k` for `k ≥ 4`. -/
lemma four_le_pow : ∀ k, 4 ≤ k → 4 * k ≤ 2 ^ k := by
  intro k hk
  refine Nat.le_induction (m := 4) (P := fun n _ => 4 * n ≤ 2 ^ n) (by decide) ?_ k hk
  intro n hn hle
  have hp : (4 : ℕ) ≤ 2 ^ n :=
    Nat.le_trans (by decide : (4 : ℕ) ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega))
  calc
    4 * (n + 1) = 4 * n + 4 := by ring
    _ ≤ 2 ^ n + 4 := Nat.add_le_add_right hle 4
    _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left hp _
    _ = 2 ^ (n + 1) := by rw [Nat.pow_succ]; ring

/-- `log₂ m ≤ 4 · (number of decimal digits of m)`. -/
lemma log2_le_four_digits (m : ℕ) (hm : m ≠ 0) :
    Nat.log 2 m ≤ 4 * (Nat.digits 10 m).length := by
  rw [Nat.length_digits 10 m (by norm_num) hm]
  have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
  have h2 : m < 10 ^ (Nat.log 10 m + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < (10 : ℕ)) m
  have h3 : (10 : ℕ) ^ (Nat.log 10 m + 1) ≤ 2 ^ (4 * (Nat.log 10 m + 1)) := by
    calc (10 : ℕ) ^ (Nat.log 10 m + 1) ≤ (2 ^ 4) ^ (Nat.log 10 m + 1) :=
        Nat.pow_le_pow_left (by norm_num : (10 : ℕ) ≤ 2 ^ 4) _
      _ = 2 ^ (4 * (Nat.log 10 m + 1)) := by rw [Nat.pow_mul]
  have h4 : 2 ^ Nat.log 2 m < 2 ^ (4 * (Nat.log 10 m + 1)) :=
    Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
  have h5 : Nat.log 2 m < 4 * (Nat.log 10 m + 1) :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp h4
  exact Nat.le_of_lt h5

/-- The crucial estimate: for `n ≥ 4` the number of digits of `a n` dominates `catalan n`. -/
theorem digits_ge_cat (n : ℕ) (hn : 4 ≤ n) :
    catalan n ≤ (Nat.digits 10 (OMA.S_oeis_a273400.a n)).length := by
  have hx : 6 ≤ catalan n := cat_ge_six n hn
  have h1 : 2 ^ catalan n ≤ catalan (catalan n) := pow_le_cat _ hx
  have h2 : 6 ≤ catalan (catalan n) :=
    Nat.le_trans (by decide : (6 : ℕ) ≤ 2 ^ 6)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hx) h1)
  have h3 : 2 ^ catalan (catalan n) ≤ catalan (catalan (catalan n)) := pow_le_cat _ h2
  have h4 : catalan (catalan n) ≤ Nat.log 2 (catalan (catalan (catalan n))) :=
    Nat.le_log_of_pow_le Nat.one_lt_two h3
  have h5 : 4 * catalan n ≤ 2 ^ catalan n := four_le_pow _ (by omega)
  have h6 : 4 * catalan n ≤ Nat.log 2 (catalan (catalan (catalan n))) :=
    Nat.le_trans (Nat.le_trans h5 h1) h4
  have h7 : Nat.log 2 (catalan (catalan (catalan n))) ≤
      4 * (Nat.digits 10 (catalan (catalan (catalan n)))).length :=
    log2_le_four_digits _ (Nat.ne_of_gt (catalan_pos' _))
  have h8 : 4 * catalan n ≤
      4 * (Nat.digits 10 (catalan (catalan (catalan n)))).length := Nat.le_trans h6 h7
  have h9 : OMA.S_oeis_a273400.a n = catalan (catalan (catalan n)) := rfl
  have h10 : (Nat.digits 10 (catalan (catalan (catalan n)))).length =
      (Nat.digits 10 (OMA.S_oeis_a273400.a n)).length := by rw [h9]
  rw [h10] at h8
  omega

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a273400.main := by
  refine Set.Finite.subset (Set.finite_Iic 3) ?_
  intro k hk
  have hkm : (Nat.digits 10 (OMA.S_oeis_a273400.a k)).length < catalan k := hk
  by_contra hnot
  have h4 : 4 ≤ k := by
    simp only [Set.mem_Iic] at hnot
    omega
  have hge : catalan k ≤ (Nat.digits 10 (OMA.S_oeis_a273400.a k)).length :=
    OMA.digits_ge_cat k h4
  omega
```
