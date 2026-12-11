# 035 · A037301: Numbers whose base-2 and base-3 expansions have the same digit sum.

- **Problem id:** `oeis-a037301` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A037301
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a037301 (open at launch; first solved there 2026-11-27; reference proof 21 lines)
- **Exactly what the model saw:** [`problems/medium/035-oeis-a037301/`](../../../problems/medium/035-oeis-a037301/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

a(5) = 10, a(6) = 11, a(7) = 12 and a(8) = 13 is the first time that four consecutive terms appear in this sequence. Conjecture: There is no occurrence of five or more consecutive terms of a(n). Tested by exhaustive search up to a(n) = 3^29.

## Lean target

`OMA.S_oeis_a037301.main` in `OMAStatements.S_oeis_a037301`:

```lean
theorem main :
    (∀ n : ℕ, ¬ (∀ i : ℕ, i < 5 → equalDigitSums (n + i))) ∧
    (∀ i : ℕ, i < 4 → equalDigitSums (10 + i))
```

## Outcome

**Solved** on attempt 1 of 3 (30,462 output tokens, proof).

Totals over all attempts: 1 attempt(s), 30,462 output tokens, 416,841 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 30,462 | 47,435 | 416,841 | 22 | 25 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a037301

namespace OMA.Aux

open Nat

abbrev eqDS (n : ℕ) : Prop := OMA.S_oeis_a037301.equalDigitSums n

/-- `ofDigits 3 l` and the digit sum of `l` have the same parity. -/
lemma parity_ofDigits3 (l : List ℕ) : (Nat.ofDigits 3 l) % 2 = l.sum % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Nat.ofDigits_cons, List.sum_cons]; omega

/-- The ternary digit sum of `n` has the same parity as `n` (since `3 ≡ 1 (mod 2)`). -/
lemma ds3_parity (n : ℕ) : (Nat.digits 3 n).sum % 2 = n % 2 := by
  have h := parity_ofDigits3 (Nat.digits 3 n)
  rw [Nat.ofDigits_digits] at h
  exact h.symm

/-- Binary digit sum of `2 * j` equals that of `j`. -/
lemma ds2_double (j : ℕ) : (Nat.digits 2 (2 * j)).sum = (Nat.digits 2 j).sum := by
  rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · have h1 : 2 * j = 0 + 2 * j := by omega
    rw [h1, Nat.digits_add 2 (by decide) 0 j (by decide) (Or.inr hj)]
    simp

/-- Binary digit sum of `2 * j + 1` equals that of `j`, plus one. -/
lemma ds2_succ_double (j : ℕ) : (Nat.digits 2 (2 * j + 1)).sum = (Nat.digits 2 j).sum + 1 := by
  have h1 : 2 * j + 1 = 1 + 2 * j := by omega
  rw [h1, Nat.digits_add 2 (by decide) 1 j (by decide) (Or.inl (by decide))]
  simp
  omega

/-- Every number is twice something, or twice something plus one. -/
lemma parity_split (m : ℕ) : (∃ k : ℕ, m = 2 * k) ∨ (∃ k : ℕ, m = 2 * k + 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨k, by omega⟩
  · exact Or.inr ⟨k, rfl⟩

/-- If `2 * j` lies in the sequence, the binary digit sum of `j` is even. -/
lemma ds_even_of_even (j : ℕ) (h : eqDS (2 * j)) : (Nat.digits 2 j).sum % 2 = 0 := by
  have p := ds3_parity (2 * j)
  have h' : (Nat.digits 2 (2 * j)).sum = (Nat.digits 3 (2 * j)).sum := h
  rw [ds2_double] at h'
  omega

/-- If `2 * j + 1` lies in the sequence, the binary digit sum of `j` is even. -/
lemma ds_even_of_odd (j : ℕ) (h : eqDS (2 * j + 1)) : (Nat.digits 2 j).sum % 2 = 0 := by
  have p := ds3_parity (2 * j + 1)
  have h' : (Nat.digits 2 (2 * j + 1)).sum = (Nat.digits 3 (2 * j + 1)).sum := h
  rw [ds2_succ_double] at h'
  omega

/-- Among any three consecutive integers, one has an odd binary digit sum. -/
lemma not_three_even (m : ℕ) :
    ¬ ((Nat.digits 2 m).sum % 2 = 0 ∧ (Nat.digits 2 (m + 1)).sum % 2 = 0 ∧
      (Nat.digits 2 (m + 2)).sum % 2 = 0) := by
  intro ⟨h1, h2, h3⟩
  rcases parity_split m with ⟨k, hm⟩ | ⟨k, hm⟩
  · -- m = 2 * k, so m + 1 = 2 * k + 1
    rw [hm] at h1 h2 h3
    rw [ds2_double k] at h1
    rw [ds2_succ_double k] at h2
    omega
  · -- m = 2 * k + 1, so m + 1 = 2 * (k + 1) and m + 2 = 2 * (k + 1) + 1
    rw [hm] at h1 h2 h3
    have e2 : (Nat.digits 2 (2 * (k + 1))).sum % 2 = 0 := by
      have : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [this]
      exact h2
    have e3 : (Nat.digits 2 (2 * (k + 1) + 1)).sum % 2 = 0 := by
      have : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
      rw [this]
      exact h3
    rw [ds2_double (k + 1)] at e2
    rw [ds2_succ_double (k + 1)] at e3
    omega

/-- No five consecutive integers all lie in the sequence. -/
lemma no_run5 (n : ℕ) (h : ∀ i : ℕ, i < 5 → eqDS (n + i)) : False := by
  rcases parity_split n with ⟨k, hn⟩ | ⟨k, hn⟩
  · -- n = 2 * k: the members n, n + 2, n + 4 are 2*k, 2*(k+1), 2*(k+2)
    rw [hn] at h
    refine not_three_even k ⟨ds_even_of_even k (h 0 (by omega)),
      ds_even_of_even (k + 1) (h 2 (by omega)), ds_even_of_even (k + 2) (h 4 (by omega))⟩
  · -- n = 2 * k + 1: the members n, n + 2, n + 4 are 2*k+1, 2*(k+1)+1, 2*(k+2)+1
    rw [hn] at h
    refine not_three_even k ⟨ds_even_of_odd k (h 0 (by omega)),
      ds_even_of_odd (k + 1) (h 2 (by omega)), ds_even_of_odd (k + 2) (h 4 (by omega))⟩

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a037301.main := by
  refine ⟨fun n hn => OMA.Aux.no_run5 n hn, fun i hi => ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  all_goals exact rfl
```
