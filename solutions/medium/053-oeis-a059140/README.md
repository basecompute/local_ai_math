# 053 · A059140: A hierarchical sequence (S(W2{2}*c) - see A059126).

- **Problem id:** `oeis-a059140` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A059140
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a059140 (open at launch; first solved there 2026-11-28; reference proof 51 lines)
- **Exactly what the model saw:** [`problems/medium/053-oeis-a059140/`](../../../problems/medium/053-oeis-a059140/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjectures from Colin Barker, Oct 07 2015: a(n) = 2*(-5 + 7*2^n) - 3*n. a(n) = 4*a(n-1) - 5*a(n-2) + 2*a(n-3) for n > 2. G.f.: (x-4) / ((x-1)^2*(2*x-1)).

## Lean target

`OMA.S_oeis_a059140.main` in `OMAStatements.S_oeis_a059140`:

```lean
theorem main :
    (∀ n : ℕ, (a n : ℤ) = 2 * (-5 + 7 * 2 ^ n) - 3 * n) ∧
    (∀ n : ℕ, 3 ≤ n → (a n : ℤ) = 4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (2 * X - 1)) = X - 4
```

## Outcome

**Solved** on attempt 1 of 3 (148,853 output tokens, proof).

Totals over all attempts: 1 attempt(s), 173,082 output tokens, 6,491,237 total tokens, plus 1 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| – | infra_error | 24,229 | 26,049 | 194,514 | 14 | 18 | 0 |
| 1 | solved | 148,853 | 199,710 | 6,296,723 | 52 | 56 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a059140
import Mathlib

open BigOperators Finset PowerSeries
open OMA.S_oeis_a059140

namespace OMA.Aux

private def g (k : ℕ) : ℤ := (padicValNat 2 (k + 1) : ℤ)

private def V (m : ℕ) : ℤ := ∑ k ∈ Finset.range (2 ^ m), g k

private def F (m : ℕ) : ℤ := ∑ k ∈ Finset.range (2 ^ m - 1), (3 * g k + 4)

private lemma g_even (i : ℕ) : g (2 * i) = 0 := by
  have h : ¬ 2 ∣ 2 * i + 1 := by omega
  show (padicValNat 2 (2 * i + 1) : ℤ) = 0
  rw [padicValNat.eq_zero_of_not_dvd h]
  norm_num

private lemma g_odd (i : ℕ) : g (2 * i + 1) = g i + 1 := by
  show (padicValNat 2 (2 * i + 1 + 1) : ℤ) = (padicValNat 2 (i + 1) : ℤ) + 1
  rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring]
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self]
  omega

private lemma inj2 : Function.Injective (fun i : ℕ => 2 * i) := by
  intro a b h
  simp only [] at h
  omega

private lemma inj21 : Function.Injective (fun i : ℕ => 2 * i + 1) := by
  intro a b h
  simp only [] at h
  omega

private lemma range_split (m : ℕ) :
    Finset.range (2 ^ (m + 1)) =
      (Finset.range (2 ^ m)).image (fun i => 2 * i) ∪ (Finset.range (2 ^ m)).image (fun i => 2 * i + 1) := by
  apply Finset.ext
  intro k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one k with hh | hh
    · left
      exact ⟨k / 2, by omega, by omega⟩
    · right
      exact ⟨k / 2, by omega, by omega⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega

private lemma range_disjoint (m : ℕ) :
    Disjoint ((Finset.range (2 ^ m)).image (fun i => 2 * i))
      ((Finset.range (2 ^ m)).image (fun i => 2 * i + 1)) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
  omega

private lemma V_step (m : ℕ) : V (m + 1) = V m + (2 ^ m : ℤ) := by
  show (∑ k ∈ Finset.range (2 ^ (m + 1)), g k) = (∑ k ∈ Finset.range (2 ^ m), g k) + (2 ^ m : ℤ)
  classical
  rw [range_split, Finset.sum_union (range_disjoint m)]
  rw [Finset.sum_image (inj2.injOn), Finset.sum_image (inj21.injOn)]
  rw [funext g_odd]
  rw [Finset.sum_add_distrib]
  have h0 : (fun k => g (2 * k)) = fun _ => (0 : ℤ) := funext (fun i => g_even i)
  rw [h0, Finset.sum_const_zero]
  rw [show (fun k => (1 : ℤ)) = fun _ => (1 : ℤ) from rfl, Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma V_closed (m : ℕ) : V m = (2 : ℤ) ^ m - 1 := by
  induction m with
  | zero => show (g 0 : ℤ) = (2 : ℤ) ^ 0 - 1; simp [g]
  | succ m ih => rw [V_step, ih]; ring

private lemma coll (k : ℕ) : collapsed k = 3 * padicValNat 2 k + 4 := by
  unfold collapsed phrase ruler
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  ring

private lemma g_two_pow_sub (m : ℕ) : g (2 ^ m - 1) = (m : ℤ) := by
  show (padicValNat 2 (2 ^ m - 1 + 1) : ℤ) = (m : ℤ)
  have h : 2 ^ m - 1 + 1 = 2 ^ m :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
  rw [h, padicValNat.prime_pow]

private lemma V_range_sub (m : ℕ) :
    V m = (∑ k ∈ Finset.range (2 ^ m - 1), g k) + g (2 ^ m - 1) := by
  show (∑ k ∈ Finset.range (2 ^ m), g k) = _
  rw [← Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num) : (1 : ℕ) ≤ 2 ^ m),
    Finset.sum_range_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num) : (1 : ℕ) ≤ 2 ^ m)]

private lemma F_eq (m : ℕ) : F m = 7 * (2 : ℤ) ^ m - 3 * m - 7 := by
  unfold F
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  have h1 : (∑ k ∈ Finset.range (2 ^ m - 1), (3 : ℤ) * g k) = (3 : ℤ) * ∑ k ∈ Finset.range (2 ^ m - 1), g k :=
    (Finset.mul_sum _ _ _).symm
  rw [h1]
  have h2 : (∑ k ∈ Finset.range (2 ^ m - 1), g k) = V m - g (2 ^ m - 1) := by
    rw [V_range_sub]; omega
  rw [h2, V_closed, g_two_pow_sub]
  simp only [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num) : (1 : ℕ) ≤ 2 ^ m), Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat, nsmul_eq_mul]
  ring

private lemma an_F (n : ℕ) : (a n : ℤ) = F (n + 1) := by
  unfold a F
  push_cast
  simp only [coll, g, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private lemma part1 (n : ℕ) : (a n : ℤ) = 2 * (-5 + 7 * 2 ^ n) - 3 * n := by
  rw [an_F, F_eq]
  rw [show (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n by rw [pow_succ]; ring]
  push_cast
  ring

private lemma haq (n : ℕ) : (a n : ℚ) = 14 * (2 : ℚ) ^ n - 3 * n - 10 := by
  have h : (a n : ℚ) = (2 : ℚ) * (-5 + 7 * (2 : ℚ) ^ n) - 3 * (n : ℚ) := by
    exact_mod_cast part1 n
  rw [h]
  ring

private lemma part2 (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℤ) = 4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [part1, part1, part1, part1]
  push_cast
  rw [show ((2 : ℤ) : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m by rw [pow_succ]; ring,
    show ((2 : ℤ) : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m by rw [show (m + 2 : ℕ) = m + 1 + 1 by ring, pow_add]; ring,
    show ((2 : ℤ) : ℤ) ^ (m + 3) = 8 * (2 : ℤ) ^ m by rw [show (m + 3 : ℕ) = m + 1 + 2 by ring, pow_add]; ring]
  ring

end OMA.Aux


namespace OMA.Aux

noncomputable section

private def AS : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
private def PS : PowerSeries ℚ := (PowerSeries.X - 1) ^ 2 * (2 * PowerSeries.X - 1)

private lemma PS_eq : PS = C 2 * X ^ 3 - C 5 * X ^ 2 + C 4 * X - C 1 := by
  show (X - 1) ^ 2 * (2 * X - 1) = _
  rw [show ((X - 1 : PowerSeries ℚ) ^ 2 * (2 * X - 1)) = 2 * X ^ 3 - 5 * X ^ 2 + 4 * X - 1 by ring,
    ← (show (2 : PowerSeries ℚ) = C 2 from (map_natCast C 2).symm),
    ← (show (5 : PowerSeries ℚ) = C 5 from (map_natCast C 5).symm),
    ← (show (4 : PowerSeries ℚ) = C 4 from (map_natCast C 4).symm),
    ← (show (1 : PowerSeries ℚ) = C 1 from (map_natCast C 1).symm)]

private lemma APSE_eq : AS * PS = C 2 * X ^ 3 * AS - C 5 * X ^ 2 * AS + C 4 * X ^ 1 * AS - C 1 * AS := by
  rw [PS_eq]
  ring

private lemma coeff_AS (k : ℕ) : coeff k AS = (a k : ℚ) := coeff_mk k _

private lemma cseq (n : ℕ) :
    coeff n (AS * PS) =
      (2 : ℚ) * (if 3 ≤ n then (a (n - 3) : ℚ) else 0) -
        (5 : ℚ) * (if 2 ≤ n then (a (n - 2) : ℚ) else 0) +
          (4 : ℚ) * (if 1 ≤ n then (a (n - 1) : ℚ) else 0) - (1 : ℚ) * (a n : ℚ) := by
  rw [APSE_eq]
  simp only [mul_assoc, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_AS]

private lemma c0 : coeff 0 (AS * PS) = (-4 : ℚ) := by
  rw [cseq, haq 0]; norm_num
private lemma c1 : coeff 1 (AS * PS) = (1 : ℚ) := by
  rw [cseq, haq 0, haq 1]; norm_num
private lemma c2 : coeff 2 (AS * PS) = (0 : ℚ) := by
  rw [cseq, haq 0, haq 1, haq 2]; norm_num
private lemma c3 (m : ℕ) : coeff (m + 3) (AS * PS) = (0 : ℚ) := by
  rw [cseq, show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 1 = m + 2 by omega, if_pos (show (3 : ℕ) ≤ m + 3 by omega),
    if_pos (show (2 : ℕ) ≤ m + 3 by omega), if_pos (show (1 : ℕ) ≤ m + 3 by omega),
    haq m, haq (m + 1), haq (m + 2), haq (m + 3)]
  push_cast
  ring

private lemma rx4 (n : ℕ) :
    coeff n (PowerSeries.X - 4 : PowerSeries ℚ) =
      (if n = 0 then (-4 : ℚ) else if n = 1 then 1 else 0) := by
  rw [show ((4 : PowerSeries ℚ) = C 4) from (map_natCast C 4).symm, map_sub, coeff_X, coeff_C]
  rcases n with (_ | _ | m)
  · simp
  · simp
  · rw [if_neg (by omega : ¬(m + 1 + 1 = 1)), if_neg (by omega : ¬(m + 1 + 1 = 0))]
    norm_num

private lemma part3 :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((PowerSeries.X - 1) ^ 2 * (2 * PowerSeries.X - 1)) =
      PowerSeries.X - 4 := by
  show AS * PS = X - 4
  apply PowerSeries.ext
  intro n
  match n with
  | 0 => rw [c0, rx4]; try norm_num
  | 1 => rw [c1, rx4]; try norm_num
  | 2 => rw [c2, rx4]; try norm_num
  | (m + 3) =>
      rw [c3 m, rx4, if_neg (by omega : ¬(m + 3 = 0)), if_neg (by omega : ¬(m + 3 = 1))]
      try norm_num

end

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a059140.main :=
  ⟨OMA.Aux.part1, OMA.Aux.part2, OMA.Aux.part3⟩
```
