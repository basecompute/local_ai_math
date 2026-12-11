# 023 · A201686: a(n) = binomial(n, [n/2]) - 2.

- **Problem id:** `oeis-a201686` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A201686
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a201686 (open at launch; first solved there 2026-11-27; reference proof 12 lines)
- **Exactly what the model saw:** [`problems/simple/023-oeis-a201686/`](../../../problems/simple/023-oeis-a201686/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: +(n+1)*a(n) +2*(-n-1)*a(n-1) +(-3*n+7)*a(n-2) +2*(4*n-9)*a(n-3) +4*(-n+3)*a(n-4)=0.

## Lean target

`OMA.S_oeis_a201686.main` in `OMAStatements.S_oeis_a201686`:

```lean
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 1) * a n + 2 * (-(n : ℤ) - 1) * a (n - 1) + (-3 * (n : ℤ) + 7) * a (n - 2) +
      2 * (4 * (n : ℤ) - 9) * a (n - 3) + 4 * (-(n : ℤ) + 3) * a (n - 4) = 0
```

## Outcome

**Solved** on attempt 1 of 3 (104,908 output tokens, proof).

Totals over all attempts: 1 attempt(s), 104,908 output tokens, 3,463,324 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 104,908 | 141,264 | 3,463,324 | 42 | 44 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a201686

open Nat
open OMA.S_oeis_a201686

namespace OMA.Aux

/-- Pascal + symmetry: `choose (2j) j = 2 * choose (2j-1) (j-1)` for `j ≥ 1`. -/
lemma choose_double (j : ℕ) (hj : 1 ≤ j) :
    (2 * j).choose j = 2 * (2 * j - 1).choose (j - 1) := by
  have hp : (2 * j).choose j = (2 * j - 1).choose (j - 1) + (2 * j - 1).choose j := by
    have h := choose_succ_succ (2 * j - 1) (j - 1)
    simp only [Nat.succ_eq_add_one] at h
    rw [show (j - 1) + 1 = j by omega] at h
    rw [show 2 * j - 1 + 1 = 2 * j by omega] at h
    exact h
  have hs : (2 * j - 1).choose j = (2 * j - 1).choose (j - 1) :=
    choose_symm_of_eq_add (by omega : 2 * j - 1 = j + (j - 1))
  rw [hp, hs]
  ring

lemma double2 (m : ℕ) (hm : 2 ≤ m) :
    (2 * m - 2).choose (m - 1) = 2 * (2 * m - 3).choose (m - 2) := by
  have h := choose_double (m - 1) (by omega)
  rw [show 2 * (m - 1) = 2 * m - 2 by omega] at h
  rw [show 2 * m - 2 - 1 = 2 * m - 3 by omega] at h
  rw [show (m - 1) - 1 = m - 2 by omega] at h
  exact h

/-- `C1 * (2m-1) = C0 * m` in ℚ. -/
lemma ratio1 (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m - 2).choose (m - 1) : ℚ) * (2 * (m : ℚ) - 1) =
      ((2 * m - 1).choose (m - 1) : ℚ) * (m : ℚ) := by
  have hn : (2 * m - 2).choose (m - 1) * (2 * m - 1) = (2 * m - 1).choose (m - 1) * m := by
    have h1 := choose_mul_succ_eq (2 * m - 2) (m - 1)
    rw [show (2 * m - 2) + 1 = 2 * m - 1 from by omega] at h1
    rw [show (2 * m - 1) - (m - 1) = m from by omega] at h1
    exact h1
  have hq : (((2 * m - 2).choose (m - 1) * (2 * m - 1) : ℕ) : ℚ) =
      (((2 * m - 1).choose (m - 1) * m : ℕ) : ℚ) := by
    exact congrArg (fun t : ℕ => (t : ℚ)) hn
  rw [Nat.cast_mul, Nat.cast_mul] at hq
  rw [Nat.cast_sub (show (1 : ℕ) ≤ 2 * m by omega)] at hq
  push_cast at hq
  exact hq

/-- `C3 * (2m-3) = C2 * (m-1)` in ℚ. -/
lemma ratio2 (m : ℕ) (hm : 2 ≤ m) :
    ((2 * m - 4).choose (m - 2) : ℚ) * (2 * (m : ℚ) - 3) =
      ((2 * m - 3).choose (m - 2) : ℚ) * ((m : ℚ) - 1) := by
  have hn : (2 * m - 4).choose (m - 2) * (2 * m - 3) = (2 * m - 3).choose (m - 2) * (m - 1) := by
    have h1 := choose_mul_succ_eq (2 * m - 4) (m - 2)
    rw [show (2 * m - 4) + 1 = 2 * m - 3 from by omega] at h1
    rw [show (2 * m - 3) - (m - 2) = m - 1 from by omega] at h1
    exact h1
  have hq : (((2 * m - 4).choose (m - 2) * (2 * m - 3) : ℕ) : ℚ) =
      (((2 * m - 3).choose (m - 2) * (m - 1) : ℕ) : ℚ) := by
    exact congrArg (fun t : ℕ => (t : ℚ)) hn
  rw [Nat.cast_mul, Nat.cast_mul] at hq
  rw [Nat.cast_sub (show (3 : ℕ) ≤ 2 * m by omega),
      Nat.cast_sub (show (1 : ℕ) ≤ m by omega)] at hq
  push_cast at hq
  exact hq

/-- `C * (2m+1) = C(2m+1,m) * (m+1)` in ℚ. -/
lemma ratio3 (m : ℕ) :
    ((2 * m).choose m : ℚ) * (2 * (m : ℚ) + 1) =
      ((2 * m + 1).choose m : ℚ) * ((m : ℚ) + 1) := by
  have hn : (2 * m).choose m * (2 * m + 1) = (2 * m + 1).choose m * (m + 1) := by
    have h1 := choose_mul_succ_eq (2 * m) m
    rw [show (2 * m + 1) - m = m + 1 from by omega] at h1
    exact h1
  exact_mod_cast hn

abbrev CC (m : ℕ) : ℚ := ((2 * m).choose m : ℚ)

lemma hC (m : ℕ) (hm : 1 ≤ m) : CC m = 2 * ((2 * m - 1).choose (m - 1) : ℚ) := by
  exact_mod_cast choose_double m hm

lemma hb (m : ℕ) (hm : 2 ≤ m) :
    ((2 * m - 2).choose (m - 1) : ℚ) = 2 * ((2 * m - 3).choose (m - 2) : ℚ) := by
  exact_mod_cast double2 m hm

-- denominator nonzeroness
lemma hd1 (m : ℕ) (hm : 1 ≤ m) : (2 * (m : ℚ) - 1) ≠ 0 := by
  have h : (1 : ℚ) ≤ m := by exact_mod_cast hm
  linarith

lemma hd3 (m : ℕ) (hm : 2 ≤ m) : (2 * (m : ℚ) - 3) ≠ 0 := by
  have h : (2 : ℚ) ≤ m := by exact_mod_cast hm
  linarith

lemma hp1 (m : ℕ) : ((m : ℚ) + 1) ≠ 0 := by
  have h : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  linarith

-- multiplicative closed forms
lemma qm0 (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m - 1).choose (m - 1) : ℚ) * 2 = CC m := by
  rw [mul_comm, hC m hm]

lemma qm1 (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m - 2).choose (m - 1) : ℚ) * (2 * (2 * (m : ℚ) - 1)) = (m : ℚ) * CC m := by
  have hA := ratio1 m hm
  have h0 := hC m hm
  calc
    ((2 * m - 2).choose (m - 1) : ℚ) * (2 * (2 * (m : ℚ) - 1))
        = 2 * (((2 * m - 2).choose (m - 1) : ℚ) * (2 * (m : ℚ) - 1)) := by ring
    _ = 2 * (((2 * m - 1).choose (m - 1) : ℚ) * (m : ℚ)) := by rw [hA]
    _ = (m : ℚ) * (2 * ((2 * m - 1).choose (m - 1) : ℚ)) := by ring
    _ = (m : ℚ) * CC m := by rw [h0]

lemma qm2 (m : ℕ) (hm : 2 ≤ m) :
    ((2 * m - 3).choose (m - 2) : ℚ) * (4 * (2 * (m : ℚ) - 1)) = (m : ℚ) * CC m := by
  have hA := ratio1 m (by omega)
  have h0 := hC m (by omega)
  have hbb := hb m hm
  calc
    ((2 * m - 3).choose (m - 2) : ℚ) * (4 * (2 * (m : ℚ) - 1))
        = 2 * (2 * ((2 * m - 3).choose (m - 2) : ℚ)) * (2 * (m : ℚ) - 1) := by ring
    _ = 2 * ((2 * m - 2).choose (m - 1) : ℚ) * (2 * (m : ℚ) - 1) := by rw [hbb]
    _ = 2 * (((2 * m - 2).choose (m - 1) : ℚ) * (2 * (m : ℚ) - 1)) := by ring
    _ = 2 * (((2 * m - 1).choose (m - 1) : ℚ) * (m : ℚ)) := by rw [hA]
    _ = (m : ℚ) * (2 * ((2 * m - 1).choose (m - 1) : ℚ)) := by ring
    _ = (m : ℚ) * CC m := by rw [h0]

lemma qm3 (m : ℕ) (hm : 2 ≤ m) :
    ((2 * m - 4).choose (m - 2) : ℚ) * (4 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3)) =
      (m : ℚ) * ((m : ℚ) - 1) * CC m := by
  have hR := ratio2 m hm
  have h2 := qm2 m hm
  have h2' : (4 * (2 * (m : ℚ) - 1)) * ((2 * m - 3).choose (m - 2) : ℚ) = (m : ℚ) * CC m := by
    rw [mul_comm, h2]
  calc
    ((2 * m - 4).choose (m - 2) : ℚ) * (4 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3))
        = (2 * (m : ℚ) - 1) * 2 * 2 * (((2 * m - 4).choose (m - 2) : ℚ) * (2 * (m : ℚ) - 3)) := by
      ring
    _ = (2 * (m : ℚ) - 1) * 2 * 2 * (((2 * m - 3).choose (m - 2) : ℚ) * ((m : ℚ) - 1)) := by
      rw [hR]
    _ = ((m : ℚ) - 1) * (4 * (2 * (m : ℚ) - 1) * ((2 * m - 3).choose (m - 2) : ℚ)) := by ring
    _ = ((m : ℚ) - 1) * ((m : ℚ) * CC m) := by rw [h2']
    _ = (m : ℚ) * ((m : ℚ) - 1) * CC m := by ring

lemma qm4 (m : ℕ) :
    ((2 * m + 1).choose m : ℚ) * ((m : ℚ) + 1) = (2 * (m : ℚ) + 1) * CC m := by
  have h3 := ratio3 m
  calc
    ((2 * m + 1).choose m : ℚ) * ((m : ℚ) + 1) = CC m * (2 * (m : ℚ) + 1) := h3.symm
    _ = (2 * (m : ℚ) + 1) * CC m := by ring

-- division forms
lemma q0 (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m - 1).choose (m - 1) : ℚ) = CC m / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)]
  exact qm0 m hm

lemma q1 (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m - 2).choose (m - 1) : ℚ) = (m : ℚ) * CC m / (2 * (2 * (m : ℚ) - 1)) := by
  rw [eq_div_iff (mul_ne_zero (by norm_num) (hd1 m hm))]
  exact qm1 m hm

lemma q2 (m : ℕ) (hm : 2 ≤ m) :
    ((2 * m - 3).choose (m - 2) : ℚ) = (m : ℚ) * CC m / (4 * (2 * (m : ℚ) - 1)) := by
  rw [eq_div_iff (mul_ne_zero (by norm_num) (hd1 m (by omega)))]
  exact qm2 m hm

lemma q3 (m : ℕ) (hm : 2 ≤ m) :
    ((2 * m - 4).choose (m - 2) : ℚ) =
      (m : ℚ) * ((m : ℚ) - 1) * CC m / (4 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3)) := by
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (hd1 m (by omega))) (hd3 m hm))]
  exact qm3 m hm

lemma q4 (m : ℕ) :
    ((2 * m + 1).choose m : ℚ) = (2 * (m : ℚ) + 1) * CC m / ((m : ℚ) + 1) := by
  rw [eq_div_iff (hp1 m)]
  exact qm4 m


-- values of a at the relevant points, in ℚ
lemma ha0 (m : ℕ) : (a (2 * m) : ℚ) = CC m - 2 := by
  have hd : (2 * m) / 2 = m := by omega
  have hz : a (2 * m) = ((2 * m).choose m : ℤ) - 2 := by
    show (((2 * m).choose ((2 * m) / 2) : ℕ) : ℤ) - 2 = ((2 * m).choose m : ℤ) - 2
    rw [hd]
  rw [hz]
  push_cast
  ring

lemma ha1 (m : ℕ) (hm : 1 ≤ m) :
    (a (2 * m - 1) : ℚ) = ((2 * m - 1).choose (m - 1) : ℚ) - 2 := by
  have hd : (2 * m - 1) / 2 = m - 1 := by omega
  have hz : a (2 * m - 1) = ((2 * m - 1).choose (m - 1) : ℤ) - 2 := by
    show (((2 * m - 1).choose ((2 * m - 1) / 2) : ℕ) : ℤ) - 2 = ((2 * m - 1).choose (m - 1) : ℤ) - 2
    rw [hd]
  rw [hz]
  push_cast
  ring

lemma ha2 (m : ℕ) (hm : 1 ≤ m) :
    (a (2 * m - 2) : ℚ) = ((2 * m - 2).choose (m - 1) : ℚ) - 2 := by
  have hd : (2 * m - 2) / 2 = m - 1 := by omega
  have hz : a (2 * m - 2) = ((2 * m - 2).choose (m - 1) : ℤ) - 2 := by
    show (((2 * m - 2).choose ((2 * m - 2) / 2) : ℕ) : ℤ) - 2 = ((2 * m - 2).choose (m - 1) : ℤ) - 2
    rw [hd]
  rw [hz]
  push_cast
  ring

lemma ha3 (m : ℕ) (hm : 2 ≤ m) :
    (a (2 * m - 3) : ℚ) = ((2 * m - 3).choose (m - 2) : ℚ) - 2 := by
  have hd : (2 * m - 3) / 2 = m - 2 := by omega
  have hz : a (2 * m - 3) = ((2 * m - 3).choose (m - 2) : ℤ) - 2 := by
    show (((2 * m - 3).choose ((2 * m - 3) / 2) : ℕ) : ℤ) - 2 = ((2 * m - 3).choose (m - 2) : ℤ) - 2
    rw [hd]
  rw [hz]
  push_cast
  ring

lemma ha4 (m : ℕ) (hm : 2 ≤ m) :
    (a (2 * m - 4) : ℚ) = ((2 * m - 4).choose (m - 2) : ℚ) - 2 := by
  have hd : (2 * m - 4) / 2 = m - 2 := by omega
  have hz : a (2 * m - 4) = ((2 * m - 4).choose (m - 2) : ℤ) - 2 := by
    show (((2 * m - 4).choose ((2 * m - 4) / 2) : ℕ) : ℤ) - 2 = ((2 * m - 4).choose (m - 2) : ℤ) - 2
    rw [hd]
  rw [hz]
  push_cast
  ring

lemma hg0 (m : ℕ) : (a (2 * m + 1) : ℚ) = ((2 * m + 1).choose m : ℚ) - 2 := by
  have hd : (2 * m + 1) / 2 = m := by omega
  have hz : a (2 * m + 1) = ((2 * m + 1).choose m : ℤ) - 2 := by
    show (((2 * m + 1).choose ((2 * m + 1) / 2) : ℕ) : ℤ) - 2 = ((2 * m + 1).choose m : ℤ) - 2
    rw [hd]
  rw [hz]
  push_cast
  ring

/-- The recurrence for even indices, in ℚ. -/
lemma even_q (m : ℕ) (hm : 2 ≤ m) :
    (((2 * m : ℕ) : ℚ) + 1) * (a (2 * m) : ℚ) + 2 * (-((2 * m : ℕ) : ℚ) - 1) * (a (2 * m - 1) : ℚ) +
      (-3 * ((2 * m : ℕ) : ℚ) + 7) * (a (2 * m - 2) : ℚ) +
      2 * (4 * ((2 * m : ℕ) : ℚ) - 9) * (a (2 * m - 3) : ℚ) +
      4 * (-((2 * m : ℕ) : ℚ) + 3) * (a (2 * m - 4) : ℚ) = 0 := by
  rw [ha0 m, ha1 m (by omega), ha2 m (by omega), ha3 m hm, ha4 m hm]
  rw [q0 m (by omega), q1 m (by omega), q2 m hm, q3 m hm]
  push_cast
  field_simp [hd1 m (by omega), hd3 m hm]
  ring

/-- The recurrence for odd indices, in ℚ. -/
lemma odd_q (m : ℕ) (hm : 2 ≤ m) :
    (((2 * m + 1 : ℕ) : ℚ) + 1) * (a (2 * m + 1) : ℚ) +
      2 * (-((2 * m + 1 : ℕ) : ℚ) - 1) * (a (2 * m) : ℚ) +
      (-3 * ((2 * m + 1 : ℕ) : ℚ) + 7) * (a (2 * m - 1) : ℚ) +
      2 * (4 * ((2 * m + 1 : ℕ) : ℚ) - 9) * (a (2 * m - 2) : ℚ) +
      4 * (-((2 * m + 1 : ℕ) : ℚ) + 3) * (a (2 * m - 3) : ℚ) = 0 := by
  rw [hg0 m, ha0 m, ha1 m (by omega), ha2 m (by omega), ha3 m hm]
  rw [q4 m, q0 m (by omega), q1 m (by omega), q2 m hm]
  push_cast
  field_simp [hd1 m (by omega), hp1 m]
  ring

/-- Integer version, even case. -/
lemma case_even (m : ℕ) (hm : 2 ≤ m) :
    (((2 * m : ℕ) : ℤ) + 1) * a (2 * m) + 2 * (-((2 * m : ℕ) : ℤ) - 1) * a (2 * m - 1) +
      (-3 * ((2 * m : ℕ) : ℤ) + 7) * a (2 * m - 2) +
      2 * (4 * ((2 * m : ℕ) : ℤ) - 9) * a (2 * m - 3) +
      4 * (-((2 * m : ℕ) : ℤ) + 3) * a (2 * m - 4) = 0 := by
  exact_mod_cast even_q m hm

/-- Integer version, odd case. -/
lemma case_odd (m : ℕ) (hm : 2 ≤ m) :
    (((2 * m + 1 : ℕ) : ℤ) + 1) * a (2 * m + 1) +
      2 * (-((2 * m + 1 : ℕ) : ℤ) - 1) * a (2 * m) +
      (-3 * ((2 * m + 1 : ℕ) : ℤ) + 7) * a (2 * m - 1) +
      2 * (4 * ((2 * m + 1 : ℕ) : ℤ) - 9) * a (2 * m - 2) +
      4 * (-((2 * m + 1 : ℕ) : ℤ) + 3) * a (2 * m - 3) = 0 := by
  exact_mod_cast odd_q m hm

end OMA.Aux


theorem OMA.solution : type_of% @OMA.S_oeis_a201686.main := by
  intro n hn
  have h : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  cases h with
  | inl h0 =>
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      exact OMA.Aux.case_even m (by omega)
  | inr h1 =>
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      exact OMA.Aux.case_odd m (by omega)
```
