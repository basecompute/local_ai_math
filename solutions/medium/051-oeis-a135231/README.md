# 051 · A135231: Row sums of triangle A135230.

- **Problem id:** `oeis-a135231` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A135231
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a135231 (open at launch; first solved there 2026-11-28; reference proof 41 lines)
- **Exactly what the model saw:** [`problems/medium/051-oeis-a135231/`](../../../problems/medium/051-oeis-a135231/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjectures from Chai Wah Wu, Aug 31 2023: a(n) = 2*a(n-1) + a(n-2) - 2*a(n-3) for n > 3. G.f.: (-2*x^3 - x^2 + 1)/((x - 1)*(x + 1)*(2*x - 1)). · Equivalent conjecture: a(n) = A128209(n+1) for n>0.

## Lean target

`OMA.S_oeis_a135231.main` in `OMAStatements.S_oeis_a135231`:

```lean
theorem main :
    PowerSeries.mk a * ((X - 1) * (X + 1) * (2 * X - 1) : PowerSeries ℤ) =
      -2 * X ^ 3 - X ^ 2 + 1 ∧
    (∀ n : ℕ, 3 < n → a n = 2 * a (n - 1) + a (n - 2) - 2 * a (n - 3)) ∧
    (∀ n : ℕ, 0 < n → a n = A001045 (n + 1) + 1)
```

## Outcome

**Solved** on attempt 1 of 3 (115,059 output tokens, proof).

Totals over all attempts: 1 attempt(s), 115,059 output tokens, 5,021,567 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 115,059 | 180,236 | 5,021,567 | 71 | 71 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a135231

namespace OMA.Aux
open OMA.S_oeis_a135231 PowerSeries

lemma choose_sum_eq (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (j.choose k : ℤ) = (2 : ℤ) ^ j := by
  have h1 : ∑ k ∈ Finset.range (n + 1), (j.choose k : ℤ)
      = ∑ k ∈ Finset.range (j + 1), (j.choose k : ℤ) +
        ∑ k ∈ Finset.Ico (j + 1) (n + 1), (j.choose k : ℤ) := by
    rw [← Finset.sum_range_add_sum_Ico (fun k => (j.choose k : ℤ)) (by omega : j + 1 ≤ n + 1)]
  rw [h1]
  have h2 : ∑ k ∈ Finset.Ico (j + 1) (n + 1), (j.choose k : ℤ) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : k > j)]
    simp
  rw [h2, add_zero, ← Nat.cast_sum, Nat.sum_range_choose]
  norm_cast

lemma a_simp (n : ℕ) : a n =
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), A103451 n i * S i j * (2 : ℤ) ^ j := by
  unfold a T
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => ?_))
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h1 : (∑ x ∈ Finset.range (n + 1), A103451 n i * S i j * ↑(j.choose x))
      = ∑ x ∈ Finset.range (n + 1), A103451 n i * (S i j * ↑(j.choose x)) :=
      Finset.sum_congr rfl (fun x _ => mul_assoc _ _ _)
  rw [h1, ← Finset.mul_sum, ← Finset.mul_sum, choose_sum_eq n j hjn, ← mul_assoc]

lemma a_closed (n : ℕ) (hn : 1 ≤ n) :
    a n = 1 + ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (2 : ℤ) ^ j := by
  rw [a_simp]
  have hmem : ∀ i ∈ Finset.range (n + 1),
      A103451 n i = if i ∈ ({0, n} : Finset ℕ) then (1 : ℤ) else 0 := by
    intro i hi
    have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases h : i ∈ ({0, n} : Finset ℕ)
    · rw [if_pos h]
      have h2 : i = 0 ∨ i = n := by simpa [Finset.mem_insert, Finset.mem_singleton] using h
      rw [A103451, if_pos ⟨hle, h2⟩]
    · rw [if_neg h]
      have h2 : ¬ (i ≤ n ∧ (i = 0 ∨ i = n)) := by
        rintro ⟨_, h3⟩
        exact h (by simpa [Finset.mem_insert, Finset.mem_singleton] using h3)
      rw [A103451, if_neg h2]
  have hsum : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), A103451 n i * S i j * (2 : ℤ) ^ j
      = ∑ i ∈ Finset.range (n + 1),
        if i ∈ ({0, n} : Finset ℕ) then ∑ j ∈ Finset.range (n + 1), S i j * (2 : ℤ) ^ j else 0 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hA : ∑ j ∈ Finset.range (n + 1), A103451 n i * S i j * (2 : ℤ) ^ j
        = A103451 n i * ∑ j ∈ Finset.range (n + 1), S i j * (2 : ℤ) ^ j := by
      have h1 : (∑ j ∈ Finset.range (n + 1), A103451 n i * S i j * (2 : ℤ) ^ j)
          = ∑ j ∈ Finset.range (n + 1), A103451 n i * (S i j * (2 : ℤ) ^ j) :=
          Finset.sum_congr rfl (fun j _ => mul_assoc _ _ _)
      rw [h1, ← Finset.mul_sum]
    rw [hA, hmem i hi]
    split <;> simp
  rw [hsum, ← Finset.sum_filter]
  have h3 : Finset.filter (fun i => i ∈ ({0, n} : Finset ℕ)) (Finset.range (n + 1))
      = ({0, n} : Finset ℕ) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [h3, Finset.sum_pair (show (0 : ℕ) ≠ n by omega)]
  have hS0 : ∑ j ∈ Finset.range (n + 1), S 0 j * (2 : ℤ) ^ j = (1 : ℤ) := by
    have h : ∀ j ∈ Finset.range (n + 1), S 0 j * (2 : ℤ) ^ j
        = if j = 0 then (2 : ℤ) ^ j else 0 := by
      intro j _
      by_cases hj : j = 0
      · rw [if_pos hj]
        have h1 : S 0 j = (1 : ℤ) := by
          rw [S, if_pos (by omega : (j : ℕ) ≤ 0), hj, Nat.sub_self, pow_zero]
        rw [h1, one_mul]
      · rw [if_neg hj]
        have h1 : S 0 j = (0 : ℤ) := by rw [S, if_neg (by omega : ¬ (j ≤ 0))]
        rw [h1, zero_mul]
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
    simp
  have hSn : ∑ j ∈ Finset.range (n + 1), S n j * (2 : ℤ) ^ j
      = ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (2 : ℤ) ^ j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hs : S n j = (-1 : ℤ) ^ (n - j) := by
      rw [S, if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hs]
  rw [hS0, hSn]

/-- the alternating sum of powers of 2: A001045 (n+1) -/
def JB (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (2 : ℤ) ^ j

lemma JB_succ (n : ℕ) : JB (n + 1) = (2 : ℤ) ^ (n + 1) - JB n := by
  have h : ∀ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 - j) * (2 : ℤ) ^ j
      = -((-1 : ℤ) ^ (n - j) * (2 : ℤ) ^ j) := by
    intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h1 : n + 1 - j = n - j + 1 := by omega
    have h2 : (-1 : ℤ) ^ (n + 1 - j) = -((-1 : ℤ) ^ (n - j)) := by
      rw [h1, pow_add, pow_one]
      ring
    rw [h2, neg_mul]
  unfold JB
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h, Finset.sum_neg_distrib]
  have h3 : (-1 : ℤ) ^ (n + 1 - (n + 1)) * (2 : ℤ) ^ (n + 1) = (2 : ℤ) ^ (n + 1) := by simp
  rw [h3]
  ring

lemma JB_rec (n : ℕ) : JB (n + 2) = JB (n + 1) + 2 * JB n := by
  have h1 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ]; ring
  have h2 : (2 : ℤ) ^ (n + 2) = 4 * (2 : ℤ) ^ n := by
    rw [show (n + 2 : ℕ) = n + 1 + 1 by omega, pow_add, pow_one, h1]
    ring
  rw [JB_succ, JB_succ, h1, h2]
  ring

lemma JB_eq (n : ℕ) : JB n = A001045 (n + 1) := by
  have key : ∀ n : ℕ, JB n = A001045 (n + 1) ∧ JB (n + 1) = A001045 (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨by decide, by decide⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨h2, ?_⟩
      rw [JB_rec, h2, h1]
      rfl
  exact (key n).1

lemma a_jac (n : ℕ) (hn : 0 < n) : a n = A001045 (n + 1) + 1 := by
  rw [a_closed n hn, ← JB_eq n]
  unfold JB
  ring

lemma recurrence (n : ℕ) (hn : 3 < n) : a n = 2 * a (n - 1) + a (n - 2) - 2 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show (m + 4 - 1 : ℕ) = m + 3 from by omega, show (m + 4 - 2 : ℕ) = m + 2 from by omega,
    show (m + 4 - 3 : ℕ) = m + 1 from by omega,
    a_jac (m + 4) (by omega), a_jac (m + 3) (by omega), a_jac (m + 2) (by omega),
    a_jac (m + 1) (by omega)]
  have hA : A001045 (m + 5) = A001045 (m + 4) + 2 * A001045 (m + 3) := rfl
  have hB : A001045 (m + 4) = A001045 (m + 3) + 2 * A001045 (m + 2) := rfl
  linarith

end OMA.Aux

namespace OMA.Aux
open OMA.S_oeis_a135231 PowerSeries

lemma coeff_mk_mul' (b : ℕ → ℤ) (r : ℤ) (d n : ℕ) :
    coeff n (PowerSeries.mk b * (C r * X ^ d)) = (if d ≤ n then b (n - d) else 0) * r := by
  rw [← mul_assoc, PowerSeries.coeff_mul_X_pow' (PowerSeries.mk b * C r) d n,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
  split_ifs <;> simp

lemma hD : ((X - 1) * (X + 1) * (2 * X - 1) : PowerSeries ℤ)
    = C (2 : ℤ) * X ^ 3 - X ^ 2 - C (2 : ℤ) * X + 1 := by
  rw [show ((X - 1) * (X + 1) * (2 * X - 1) : PowerSeries ℤ) = (2 : PowerSeries ℤ) * X ^ 3 - X ^ 2
      - (2 : PowerSeries ℤ) * X + 1 from by ring, show (2 : PowerSeries ℤ) = C (2 : ℤ) from rfl]

lemma coeff_prod (n : ℕ) :
    coeff n (PowerSeries.mk a * ((X - 1) * (X + 1) * (2 * X - 1) : PowerSeries ℤ)) =
      a n - (if 1 ≤ n then 2 * a (n - 1) else 0) - (if 2 ≤ n then a (n - 2) else 0)
        + (if 3 ≤ n then 2 * a (n - 3) else 0) := by
  rw [hD, mul_add, mul_sub, mul_sub, mul_one, map_add, map_sub, map_sub]
  rw [coeff_mk_mul' a 2 3 n,
    show PowerSeries.mk a * X ^ 2 = PowerSeries.mk a * (C (1 : ℤ) * X ^ 2) from
      congrArg (PowerSeries.mk a * ·) ((one_mul _).symm), coeff_mk_mul' a 1 2 n,
    show PowerSeries.mk a * (C (2 : ℤ) * X) = PowerSeries.mk a * (C (2 : ℤ) * X ^ 1) from
      congrArg (PowerSeries.mk a * ·) (congrArg (C (2 : ℤ) * ·) ((pow_one _).symm)),
    coeff_mk_mul' a 2 1 n,
    show PowerSeries.mk a = PowerSeries.mk a * (C (1 : ℤ) * X ^ 0) by
      simp, coeff_mk_mul' a 1 0 n]
  rcases n with (_ | _ | _ | _ | m)
  · simp
  · simp
    ring
  · simp
    ring
  · simp
    ring
  · simp [show (m + 4 - 1 : ℕ) = m + 3 from by omega, show (m + 4 - 2 : ℕ) = m + 2 from by omega,
      show (m + 4 - 3 : ℕ) = m + 1 from by omega]
    ring


lemma rhs_eq : (-2 * X ^ 3 - X ^ 2 + 1 : PowerSeries ℤ) = C (-2 : ℤ) * X ^ 3 - X ^ 2 + C (1 : ℤ) := by
  show (-(2 : PowerSeries ℤ)) * X ^ 3 - X ^ 2 + (1 : PowerSeries ℤ) = _
  rw [show ((2 : PowerSeries ℤ) = C (2 : ℤ)) from rfl,
      show ((1 : PowerSeries ℤ) = C (1 : ℤ)) from rfl, ← map_neg (f := PowerSeries.C (R := ℤ))]

lemma coeff_rhs (n : ℕ) : coeff n (-2 * X ^ 3 - X ^ 2 + 1 : PowerSeries ℤ)
    = if n = 0 then (1 : ℤ) else if n = 1 then 0 else if n = 2 then -1 else if n = 3 then -2 else 0 := by
  rw [rhs_eq, map_add, map_sub, coeff_C_mul_X_pow, coeff_X_pow, coeff_C]
  rcases n with (_ | _ | _ | _ | m) <;> simp

lemma gf : PowerSeries.mk a * ((X - 1) * (X + 1) * (2 * X - 1) : PowerSeries ℤ)
    = -2 * X ^ 3 - X ^ 2 + 1 := by
  refine PowerSeries.ext (fun n => ?_)
  have hcase : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  rcases hcase with rfl | rfl | rfl | rfl | hn
  · rw [coeff_prod, coeff_rhs]
    norm_num [show a 0 = (1 : ℤ) from by decide]
  · rw [coeff_prod, coeff_rhs]
    norm_num [show a 0 = (1 : ℤ) from by decide, show a 1 = (2 : ℤ) from by decide]
  · rw [coeff_prod, coeff_rhs]
    norm_num [show a 0 = (1 : ℤ) from by decide, show a 1 = (2 : ℤ) from by decide,
      show a 2 = (4 : ℤ) from by decide]
  · rw [coeff_prod, coeff_rhs]
    norm_num [show a 0 = (1 : ℤ) from by decide, show a 1 = (2 : ℤ) from by decide,
      show a 2 = (4 : ℤ) from by decide, show a 3 = (6 : ℤ) from by decide]
  · rw [coeff_prod, coeff_rhs]
    rw [if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n), if_pos (by omega : 3 ≤ n),
        if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2),
        if_neg (by omega : n ≠ 3)]
    have hrec := recurrence n hn
    linarith

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a135231.main :=
  ⟨OMA.Aux.gf, OMA.Aux.recurrence, OMA.Aux.a_jac⟩
```
