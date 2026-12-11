# 024 · A121285: a(0) = 1; for n>0, a(n) = (n+3)*2^(n-2)-n*binomial(n-1, floor( (n-1)/2 ))-(n-1)*binomial(n-2,floor((n-2)/2)).

- **Problem id:** `oeis-a121285` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A121285
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a121285 (open at launch; first solved there 2026-11-28; reference proof 13 lines)
- **Exactly what the model saw:** [`problems/simple/024-oeis-a121285/`](../../../problems/simple/024-oeis-a121285/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: -(n-1)*(3*n^2-27*n+56)*a(n) +2*(n-5)*(3*n^2-12*n+5)*a(n-1) +4*(3*n^3-33*n^2+110*n-118)*a(n-2) -8*(n-3)*(3*n^2-21*n+32)*a(n-3)=0.

## Lean target

`OMA.S_oeis_a121285.main` in `OMAStatements.S_oeis_a121285`:

```lean
theorem main : ∀ n : ℕ, 3 ≤ n →
    -((n : ℚ) - 1) * (3 * (n : ℚ) ^ 2 - 27 * (n : ℚ) + 56) * a n
      + 2 * ((n : ℚ) - 5) * (3 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5) * a (n - 1)
      + 4 * (3 * (n : ℚ) ^ 3 - 33 * (n : ℚ) ^ 2 + 110 * (n : ℚ) - 118) * a (n - 2)
      - 8 * ((n : ℚ) - 3) * (3 * (n : ℚ) ^ 2 - 21 * (n : ℚ) + 32) * a (n - 3) = 0
```

## Outcome

**Solved** on attempt 1 of 3 (132,289 output tokens, proof).

Totals over all attempts: 1 attempt(s), 132,289 output tokens, 4,835,184 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 132,289 | 186,031 | 4,835,184 | 59 | 59 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a121285
import Mathlib

/-!
# Mathar's order-three recurrence for OEIS A121285

The sequence satisfies, for `n ≥ 1`,
```
a n = (n + 3) * 2^n / 4 - n * choose (n-1) ((n-1)/2) - (n-1) * choose (n-2) ((n-2)/2).
```
Writing `C k = Nat.centralBinom k = choose (2k) k` for the central binomial coefficient,
the parity closed forms are
```
a (2k+1) = (2k+4) * 2^(2k+1)/4 - (3k+1) * C k,
a (2k+2) = (2k+5) * 2^(2k+2)/4 - 3(k+1)/2 * C (k+1).
```
They are derived from `2 * choose (2k+1) k = C (k+1)` and from the recurrence
`(k+1) * C (k+1) = 2 (2k+1) * C k` (`Nat.succ_mul_centralBinom_succ`).
Substituting these closed forms into the recurrence, all central binomial coefficients
collapse to a single one, and all powers of two collapse to a single one; what remains is
a polynomial identity in `ℚ`, discharged by `field_simp` and `ring`.
-/

namespace OMA.Aux
open OMA.S_oeis_a121285

/-- The central binomial coefficient, as a rational number. -/
def CB (n : ℕ) : ℚ := (Nat.centralBinom n : ℚ)

lemma CB_choose (k : ℕ) : CB k = (Nat.choose (2 * k) k : ℚ) := rfl

/-- `2 * choose (2k+1) k = centralBinom (k+1)`. -/
lemma two_mul_choose_CB (k : ℕ) :
    2 * Nat.choose (2 * k + 1) k = Nat.centralBinom (k + 1) := by
  have hsucc : Nat.choose (2 * k + 2) (k + 1)
      = Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
  have hsymm : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1), show 2 * k + 1 - (k + 1) = k by omega]
  have hc : Nat.centralBinom (k + 1) = Nat.choose (2 * (k + 1)) (k + 1) := rfl
  rw [hc, show 2 * (k + 1) = 2 * k + 2 by ring, hsucc, hsymm]
  omega

/-- `(2 : ℚ) * choose (2k+1) k = CB (k+1)`. -/
lemma two_mul_choose_CBq (k : ℕ) :
    (2 : ℚ) * (Nat.choose (2 * k + 1) k : ℚ) = CB (k + 1) := by
  have := two_mul_choose_CB k
  show (2 : ℚ) * (Nat.choose (2 * k + 1) k : ℚ) = (Nat.centralBinom (k + 1) : ℚ)
  exact_mod_cast this

/-- `(2j) * choose (2j-1) ((2j-1)/2) = j * CB j`, valid for every `j`. -/
lemma two_mul_choose_CB' (j : ℕ) :
    (2 * (j : ℚ)) * (Nat.choose (2 * j - 1) ((2 * j - 1) / 2) : ℚ) = (j : ℚ) * CB j := by
  cases j with
  | zero => simp [CB]
  | succ j =>
      have hdiv : (2 * (j + 1) - 1 : ℕ) / 2 = j := by omega
      have hsub : (2 * (j + 1) - 1 : ℕ) = 2 * j + 1 := by omega
      rw [hdiv, hsub]
      push_cast
      rw [← two_mul_choose_CBq j]
      ring

/-- The basic recurrence for central binomial coefficients, in `ℚ`. -/
lemma cb_rec (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * CB (k + 1) = 2 * ((2 * k + 1 : ℕ) : ℚ) * CB k := by
  rw [show CB (k + 1) = (Nat.centralBinom (k + 1) : ℚ) from rfl,
    show CB k = (Nat.centralBinom k : ℚ) from rfl]
  exact_mod_cast Nat.succ_mul_centralBinom_succ k

/-- The same recurrence solved for `CB (k+1)`. -/
lemma CB_step (k : ℕ) :
    CB (k + 1) = (2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 1)) * CB k := by
  have hne : ((k : ℚ) + 1) ≠ 0 := by
    have : (0 : ℚ) < k + 1 := by positivity
    linarith
  have h : ((k : ℚ) + 1) * CB (k + 1) = 2 * (2 * (k : ℚ) + 1) * CB k := by
    have hk := cb_rec k
    push_cast at hk ⊢
    exact hk
  refine (mul_right_inj' hne).1 ?_
  rw [h]
  field_simp [hne]

/-- Closed form of `a` on odd arguments. -/
lemma CF_odd (k : ℕ) :
    a (2 * k + 1) = ((2 * (k : ℚ) + 4) * (2 : ℚ) ^ (2 * k + 1) / 4)
      - (3 * (k : ℚ) + 1) * CB k := by
  have hne : (2 * k + 1 : ℕ) ≠ 0 := by omega
  rw [a, if_neg hne]
  rw [show (2 * k + 1 - 1 : ℕ) = 2 * k by omega,
    show (2 * k + 1 - 2 : ℕ) = 2 * k - 1 by omega,
    show (2 * k : ℕ) / 2 = k by omega]
  push_cast
  rw [show (Nat.choose (2 * k) k : ℚ) = CB k from (CB_choose k).symm]
  have hc : (2 * (k : ℚ) + 1 - 1 : ℚ) = 2 * (k : ℚ) := by ring
  rw [hc, two_mul_choose_CB' k]
  ring

/-- Closed form of `a` on even arguments. -/
lemma CF_even (k : ℕ) :
    a (2 * k + 2) = ((2 * (k : ℚ) + 5) * (2 : ℚ) ^ (2 * k + 2) / 4)
      - (3 * ((k : ℚ) + 1) / 2) * CB (k + 1) := by
  have hne : (2 * k + 2 : ℕ) ≠ 0 := by omega
  rw [a, if_neg hne]
  rw [show (2 * k + 2 - 1 : ℕ) = 2 * k + 1 by omega,
    show (2 * k + 2 - 2 : ℕ) = 2 * k by omega,
    show (2 * k + 1 : ℕ) / 2 = k by omega,
    show (2 * k : ℕ) / 2 = k by omega]
  push_cast
  rw [show (Nat.choose (2 * k) k : ℚ) = CB k from (CB_choose k).symm]
  have h2 : (2 * (k : ℚ) + 2) * (Nat.choose (2 * k + 1) k : ℚ) = ((k : ℚ) + 1) * CB (k + 1) := by
    rw [show (2 * (k : ℚ) + 2 : ℚ) = ((k : ℚ) + 1) * 2 by ring, ← two_mul_choose_CBq k]
    ring
  rw [h2]
  rw [CB_step k]
  field_simp
  ring

/-- The left hand side of the recurrence, as a function of `n`. -/
def Lhs (n : ℕ) : ℚ :=
  -((n : ℚ) - 1) * (3 * (n : ℚ) ^ 2 - 27 * (n : ℚ) + 56) * a n
    + 2 * ((n : ℚ) - 5) * (3 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5) * a (n - 1)
    + 4 * (3 * (n : ℚ) ^ 3 - 33 * (n : ℚ) ^ 2 + 110 * (n : ℚ) - 118) * a (n - 2)
    - 8 * ((n : ℚ) - 3) * (3 * (n : ℚ) ^ 2 - 21 * (n : ℚ) + 32) * a (n - 3)

lemma p2 (x : ℕ) : (2 : ℚ) ^ (x + 1) = 2 * (2 : ℚ) ^ x := by
  rw [pow_add]; norm_num; ring
lemma p4 (x : ℕ) : (2 : ℚ) ^ (x + 2) = 4 * (2 : ℚ) ^ x := by
  rw [pow_add]; norm_num; ring
lemma p8 (x : ℕ) : (2 : ℚ) ^ (x + 3) = 8 * (2 : ℚ) ^ x := by
  rw [pow_add]; norm_num; ring

/-- The recurrence at `n = 3`, verified by computation. -/
lemma lhs_three : Lhs 3 = 0 := by
  unfold Lhs
  norm_num [a]

/-- The recurrence at even arguments `n = 2j + 4`. -/
lemma lhs_even (j : ℕ) : Lhs (2 * j + 4) = 0 := by
  unfold Lhs
  rw [show (2 * j + 4 - 1 : ℕ) = 2 * j + 3 by omega,
    show (2 * j + 4 - 2 : ℕ) = 2 * j + 2 by omega,
    show (2 * j + 4 - 3 : ℕ) = 2 * j + 1 by omega]
  rw [show (2 * j + 4 : ℕ) = 2 * (j + 1) + 2 by omega, CF_even (j + 1),
    show (2 * j + 3 : ℕ) = 2 * (j + 1) + 1 by omega, CF_odd (j + 1),
    show (2 * j + 2 : ℕ) = 2 * j + 2 by rfl, CF_even j,
    CF_odd j]
  push_cast
  rw [CB_step (j + 1), CB_step j]
  rw [show (2 * (j + 1) + 2 : ℕ) = 2 * j + 1 + 3 by omega, p8,
    show (2 * (j + 1) + 1 : ℕ) = 2 * j + 1 + 2 by omega, p4,
    show (2 * j + 2 : ℕ) = 2 * j + 1 + 1 by omega, p2]
  push_cast
  field_simp
  ring

/-- The recurrence at odd arguments `n = 2j + 5`. -/
lemma lhs_odd (j : ℕ) : Lhs (2 * j + 5) = 0 := by
  unfold Lhs
  rw [show (2 * j + 5 - 1 : ℕ) = 2 * j + 4 by omega,
    show (2 * j + 5 - 2 : ℕ) = 2 * j + 3 by omega,
    show (2 * j + 5 - 3 : ℕ) = 2 * j + 2 by omega]
  rw [show (2 * j + 5 : ℕ) = 2 * (j + 2) + 1 by omega, CF_odd (j + 2),
    show (2 * j + 4 : ℕ) = 2 * (j + 1) + 2 by omega, CF_even (j + 1),
    show (2 * j + 3 : ℕ) = 2 * (j + 1) + 1 by omega, CF_odd (j + 1),
    CF_even j]
  push_cast
  rw [CB_step (j + 1), CB_step j]
  rw [show (2 * (j + 2) + 1 : ℕ) = 2 * j + 2 + 3 by omega, p8,
    show (2 * (j + 1) + 2 : ℕ) = 2 * j + 2 + 2 by omega, p4,
    show (2 * (j + 1) + 1 : ℕ) = 2 * j + 2 + 1 by omega, p2]
  push_cast
  field_simp
  ring

lemma lhs_evenM (m : ℕ) (hm : 2 ≤ m) : Lhs (2 * m) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  rw [show (2 * (j + 2) : ℕ) = 2 * j + 4 by omega]
  exact lhs_even j

lemma lhs_oddM (m : ℕ) (hm : 1 ≤ m) : Lhs (2 * m + 1) = 0 := by
  rcases m with _|⟨l⟩
  · omega
  · rw [show (2 * (l + 1) + 1 : ℕ) = 2 * l + 3 by omega]
    rcases l with _|⟨p⟩
    · exact lhs_three
    · rw [show (2 * (p + 1) + 3 : ℕ) = 2 * p + 5 by omega]
      exact lhs_odd p

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a121285.main := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, show (m + m : ℕ) = 2 * m by omega]
    exact OMA.Aux.lhs_evenM m (by omega)
  · rw [hm]
    exact OMA.Aux.lhs_oddM m (by omega)
```
