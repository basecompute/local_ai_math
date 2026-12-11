# 062 · A054118: Subdiagonal T(n,n-3), array T as in A054115.

- **Problem id:** `oeis-a054118` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A054118
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a054118 (open at launch; first solved there 2026-11-28; reference proof 66 lines)
- **Exactly what the model saw:** [`problems/medium/062-oeis-a054118/`](../../../problems/medium/062-oeis-a054118/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: a(n) = (n+1)*a(n-1) - n*a(n-2) for n>=6.

## Lean target

`OMA.S_oeis_a054118.main` in `OMAStatements.S_oeis_a054118`:

```lean
theorem main : ∀ n : ℕ, 6 ≤ n →
    (a n : ℤ) = ((n : ℤ) + 1) * a (n - 1) - (n : ℤ) * a (n - 2)
```

## Outcome

**Solved** on attempt 1 of 3 (81,928 output tokens, proof).

Totals over all attempts: 1 attempt(s), 81,928 output tokens, 1,467,254 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 81,928 | 105,838 | 1,467,254 | 22 | 22 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a054118

open OMA.S_oeis_a054118

namespace OMA.Aux

def r (h : ℕ) : ℕ := ∑ j ∈ Finset.range (h + 1), T h j

lemma T0 (k : ℕ) : T 0 k = 1 := by simp [T]
lemma T1 (n : ℕ) : T (n+1) 0 = 1 := by simp [T]
lemma T2 (n : ℕ) : T (n+1) 1 = r n := by simp [T, r]
lemma T3 (n k : ℕ) : T (n+1) (k+2) = T (n+1) (k+1) + r (n+1 - (k+2)) := by simp [T, r]

lemma r_zero : r 0 = 1 := by
  show ∑ j ∈ Finset.range 1, T 0 j = 1
  simp [T0]

lemma sum_range_succ_first (n : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ Finset.range (n+1), f k) = f 0 + ∑ k ∈ Finset.range n, f (k+1) := by
  rw [Finset.sum_range_succ', add_comm]

lemma sum_Ico_first (a b : ℕ) (h : a < b) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.Ico a b, f x) = f a + ∑ x ∈ Finset.Ico (a+1) b, f x := by
  have key : Finset.Ico a b = insert a (Finset.Ico (a+1) b) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have notm : a ∉ Finset.Ico (a+1) b := by
    simp only [Finset.mem_Ico]
    omega
  rw [key, Finset.sum_insert notm]

lemma sum_Ico_last (a b : ℕ) (h : a ≤ b) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.Ico a (b+1), f x) = (∑ x ∈ Finset.Ico a b, f x) + f b := by
  have key : Finset.Ico a (b+1) = Finset.Ico a b ∪ {(b : ℕ)} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
    omega
  have dj : Disjoint (Finset.Ico a b) ({(b : ℕ)} : Finset ℕ) := by
    simp only [Finset.disjoint_left, Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [key, Finset.sum_union dj, Finset.sum_singleton]

lemma sum_Ico_last' (a n : ℕ) (h : a < n) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.Ico a n, f x) = (∑ x ∈ Finset.Ico a (n-1), f x) + f (n-1) := by
  have key : Finset.Ico a n = Finset.Ico a (n-1) ∪ {(n-1 : ℕ)} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
    omega
  have dj : Disjoint (Finset.Ico a (n-1)) ({(n-1 : ℕ)} : Finset ℕ) := by
    simp only [Finset.disjoint_left, Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [key, Finset.sum_union dj, Finset.sum_singleton]

/-- Closed form for entries of the triangle, in terms of row sums. -/
lemma T_closed : ∀ (m k : ℕ), 1 ≤ k → k ≤ m →
    T m k = ∑ j ∈ Finset.Ico (m - k) m, r j := by
  intro m
  cases m with
  | zero => intro k h1 h2; omega
  | succ M =>
    intro k
    induction k with
    | zero => intro h1 h2; omega
    | succ k ih =>
      intro h1 h2
      cases k with
      | zero =>
        have hset : Finset.Ico (M+1-1) (M+1) = {(M : ℕ)} := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_singleton]
          omega
        rw [hset, Finset.sum_singleton, T2]
      | succ p =>
        have hn : p + 1 + 1 = p + 2 := by omega
        rw [hn] at *
        rw [T3 M p, ih (by omega) (by omega)]
        have hidx : M + 1 - (p+1) = M + 1 - (p+2) + 1 := by omega
        rw [hidx, sum_Ico_first (M+1-(p+2)) (M+1) (by omega)]
        omega

lemma row_split (m : ℕ) : r m = 1 + ∑ k ∈ Finset.range m, T m (k+1) := by
  have h0 : T m 0 = 1 := by
    cases m with
    | zero => exact T0 0
    | succ n => exact T1 n
  calc r m = ∑ k ∈ Finset.range (m+1), T m k := rfl
    _ = (∑ k ∈ Finset.range m, T m (k+1)) + T m 0 := by rw [Finset.sum_range_succ']
    _ = 1 + ∑ k ∈ Finset.range m, T m (k+1) := by rw [h0]; omega

/-- re-indexing identity comparing two consecutive rows -/
lemma aux_sum (m : ℕ) :
    1 + ∑ k ∈ Finset.range (m+1), ∑ j ∈ Finset.Ico (m - k) m, r j = r m := by
  have h : ∑ k ∈ Finset.range (m+1), ∑ j ∈ Finset.Ico (m - k) m, r j
      = ∑ k ∈ Finset.range m, T m (k+1) := by
    rw [sum_range_succ_first m (fun k => (∑ j ∈ Finset.Ico (m - k) m, r j : ℕ))]
    have h0 : ∑ j ∈ Finset.Ico (m - 0) m, r j = 0 := by
      rw [show m - 0 = m by omega, Finset.Ico_self, Finset.sum_empty]
    rw [h0, Nat.zero_add]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    exact (T_closed m (k+1) (by omega) (by omega)).symm
  rw [h, ← row_split m]

lemma aux_sum' (n : ℕ) (h : 1 ≤ n) :
    1 + ∑ k ∈ Finset.range n, ∑ j ∈ Finset.Ico (n-1-k) (n-1), r j = r (n-1) := by
  have hn : (n-1)+1 = n := by omega
  rw [← hn]
  exact aux_sum (n-1)

lemma r_rec (n : ℕ) (h : 1 ≤ n) : r n = (n+1) * r (n-1) := by
  have key : ∑ k ∈ Finset.range n, T n (k+1)
      = ∑ k ∈ Finset.range n, (r (n-1) + ∑ j ∈ Finset.Ico (n-1-k) (n-1), r j) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    rw [T_closed n (k+1) (by omega) (by omega)]
    rw [show n - (k+1) = n-1-k from by omega, sum_Ico_last' (n-1-k) n (by omega) r]
    omega
  have hs : ∑ k ∈ Finset.range n, r (n-1) = n * r (n-1) := by
    rw [Finset.sum_const, Finset.card_range]
    exact Nat.nsmul_eq_mul n (r (n-1))
  have hA := aux_sum' n h
  rw [row_split n, key, Finset.sum_add_distrib, hs, Nat.add_mul, Nat.one_mul]
  omega

lemma r_fact : ∀ n : ℕ, r n = Nat.factorial (n+1) := by
  intro n
  induction n with
  | zero => rw [r_zero]; rfl
  | succ n ih =>
    have hc : n + 1 - 1 = n := by omega
    rw [r_rec (n+1) (by omega), hc, ih]
    exact (Nat.factorial_succ (n+1)).symm

lemma a_eq (n : ℕ) (h : 4 ≤ n) : a n = ∑ j ∈ Finset.Ico 3 n, r j := by
  show T n (n-3) = _
  rw [T_closed n (n-3) (by omega) (by omega)]
  rw [show n - (n-3) = 3 from by omega]

lemma a_diff (n : ℕ) (h : 5 ≤ n) : a n = a (n-1) + r (n-1) := by
  rw [a_eq n (by omega), a_eq (n-1) (by omega), sum_Ico_last' 3 n (by omega) r]

end OMA.Aux

open OMA.Aux


theorem a_diff_int (n : ℕ) (h : 5 ≤ n) :
    (a n : ℤ) = (a (n-1) : ℤ) + (r (n-1) : ℤ) := by
  exact_mod_cast a_diff n h

theorem r_step_int (n : ℕ) (h : 2 ≤ n) : (r (n-1) : ℤ) = (n : ℤ) * (r (n-2) : ℤ) := by
  have t : r (n-1) = n * r (n-2) := by
    have := r_rec (n-1) (by omega)
    rw [show n-1+1 = n by omega, show n-1-1 = n-2 by omega] at this
    exact this
  exact_mod_cast t

theorem OMA.solution : type_of% @OMA.S_oeis_a054118.main := by
  intro n hn
  have h1 : (a n : ℤ) = (a (n-1) : ℤ) + (r (n-1) : ℤ) := a_diff_int n (by omega)
  have h2 : (a (n-1) : ℤ) = (a (n-2) : ℤ) + (r (n-2) : ℤ) := a_diff_int (n-1) (by omega)
  have h3 : (r (n-1) : ℤ) = (n : ℤ) * (r (n-2) : ℤ) := r_step_int n (by omega)
  rw [h1, h3]
  have h2' : (r (n-2) : ℤ) = (a (n-1) : ℤ) - (a (n-2) : ℤ) := by linarith
  rw [h2']
  ring
```
