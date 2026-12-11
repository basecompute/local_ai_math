# 046 · A291520: The arithmetic function uhat(n,4,2).

- **Problem id:** `oeis-a291520` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A291520
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a291520 (open at launch; first solved there 2026-11-28; reference proof 33 lines)
- **Exactly what the model saw:** [`problems/medium/046-oeis-a291520/`](../../../problems/medium/046-oeis-a291520/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjectures from Chai Wah Wu, Jun 10 2025: a(n) = a(n-2) for n > 5. G.f.: x*(-2*x^4 - 2*x^3 - 2*x^2 - 2*x - 1)/(x^2 - 1).

## Lean target

`OMA.S_oeis_a291520.main` in `OMAStatements.S_oeis_a291520`:

```lean
theorem main :
    (∀ n : ℕ, 5 < n → a n = a (n - 2)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (X ^ 2 - 1) =
      X * (-2 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1)
```

## Outcome

**Solved** on attempt 2 of 3 (106,700 output tokens, proof).

Totals over all attempts: 2 attempt(s), 306,718 output tokens, 12,924,449 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 200,018 | 274,034 | 9,100,515 | 82 | 85 | 0 |
| 2 | solved | 106,700 | 150,642 | 3,823,934 | 56 | 56 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a291520

namespace OMA.Aux
open PowerSeries OMA.S_oeis_a291520

-- Values of val n 4 2 d

theorem tval1 (n : ℕ) : val n 4 2 1 = min (n : ℤ) 5 := by
  have c4 : ⌈((4:ℚ)/(1:ℚ))⌉ = (4:ℤ) := by norm_num
  have c2 : ⌈((2:ℚ)/(1:ℚ))⌉ = (2:ℤ) := by norm_num
  simp [val, delta, c4, c2]

theorem tval2 (n : ℕ) : val n 4 2 2 = min (n : ℤ) 4 := by
  have c4 : ⌈((4:ℚ)/(2:ℚ))⌉ = (2:ℤ) := by norm_num
  have c2 : ⌈((2:ℚ)/(2:ℚ))⌉ = (1:ℤ) := by norm_num
  simp [val, delta, c4, c2]

theorem tval3 (n : ℕ) : val n 4 2 3 = min (n : ℤ) 6 := by
  have c4 : ⌈((4:ℚ)/(3:ℚ))⌉ = (2:ℤ) := by norm_num
  have c2 : ⌈((2:ℚ)/(3:ℚ))⌉ = (1:ℤ) := by norm_num
  simp [val, delta, c4, c2]

theorem tval4 (n : ℕ) : val n 4 2 4 = min (n : ℤ) 4 := by
  have c4 : ⌈((4:ℚ)/(4:ℚ))⌉ = (1:ℤ) := by norm_num
  have c2 : ⌈((2:ℚ)/(4:ℚ))⌉ = (1:ℤ) := by norm_num
  simp [val, delta, c4, c2]

theorem ceil_four {d : ℕ} (hd : 5 ≤ d) : ⌈((4:ℚ)/(d:ℚ))⌉ = (1:ℤ) := by
  rw [Int.ceil_eq_iff]
  constructor
  · rw [show ((1:ℤ):ℚ) - 1 = (0:ℚ) by norm_num]
    exact div_pos (by norm_num) (by positivity)
  · rw [show ((1:ℤ):ℚ) = (1:ℚ) by norm_num, div_le_one (by positivity)]
    exact_mod_cast (by omega : (4:ℕ) ≤ d)

theorem ceil_two {d : ℕ} (hd : 2 ≤ d) : ⌈((2:ℚ)/(d:ℚ))⌉ = (1:ℤ) := by
  rw [Int.ceil_eq_iff]
  constructor
  · rw [show ((1:ℤ):ℚ) - 1 = (0:ℚ) by norm_num]
    exact div_pos (by norm_num) (by positivity)
  · rw [show ((1:ℤ):ℚ) = (1:ℚ) by norm_num, div_le_one (by positivity)]
    exact_mod_cast (by omega : (2:ℕ) ≤ d)

theorem tvalge (n d : ℕ) (hd : 5 ≤ d) : val n 4 2 d = min (n : ℤ) 5 := by
  have c4 := ceil_four hd
  have c2 := ceil_two (by omega : 2 ≤ d)
  simp only [val, c4, c2, Nat.cast_ofNat]
  norm_num
  split_ifs with h
  · rw [min_eq_right (by exact_mod_cast (by omega : 5 ≤ d) : (5:ℤ) ≤ (d:ℤ))]
  · omega

theorem val_cases {n d : ℕ} (hd : 1 ≤ d) :
    val n 4 2 d = min (n : ℤ) 5 ∨ val n 4 2 d = min (n : ℤ) 4 ∨ val n 4 2 d = min (n : ℤ) 6 := by
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d := by omega
  rcases h with rfl | rfl | rfl | rfl | h
  · left; exact tval1 n
  · right; left; exact tval2 n
  · right; right; exact tval3 n
  · right; left; exact tval4 n
  · left; exact tvalge n d h

-- Folds of min

theorem fold_ge {α : Type} [DecidableEq α] (f : α → ℤ) (b c : ℤ) (h1 : c ≤ b) :
    ∀ s : Finset α, (∀ a ∈ s, c ≤ f a) → c ≤ s.fold min b f :=
  Finset.induction (motive := fun s => (∀ a ∈ s, c ≤ f a) → c ≤ s.fold min b f)
    (fun _ => by simpa using h1)
    (fun a s' ha ih h2 => by
      rw [Finset.fold_insert ha]
      exact le_min (h2 a (Finset.mem_insert_self a s'))
        (ih (fun x hx => h2 x (Finset.mem_insert_of_mem hx))))

theorem fold_le {α : Type} [DecidableEq α] (f : α → ℤ) (b : ℤ) :
    ∀ s : Finset α, ∀ a : α, a ∈ s → s.fold min b f ≤ f a :=
  Finset.induction (motive := fun s => ∀ a : α, a ∈ s → s.fold min b f ≤ f a)
    (fun a ha => absurd ha (by simp))
    (fun a s' ha ih x hx => by
      rw [Finset.fold_insert ha]
      cases Finset.mem_insert.mp hx with
      | inl h =>
          subst h
          exact min_le_left _ _
      | inr h =>
          exact (min_le_right _ _).trans (ih x h))

theorem fold_eq {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℤ) (b c : ℤ)
    (h1 : c ≤ b) (h2 : ∀ a ∈ s, c ≤ f a) (h3 : ∃ a ∈ s, f a = c) : s.fold min b f = c := by
  obtain ⟨a, ha, hf⟩ := h3
  refine le_antisymm ((fold_le f b s a ha).trans hf.le) (fold_ge f b c h1 s h2)

-- The closed form of a n

theorem a_eq {n : ℕ} {c : ℤ} (hc1 : c ≤ (n : ℤ)) (hc2 : ∀ d ∈ Nat.divisors n, c ≤ val n 4 2 d)
    (hc3 : ∃ d ∈ Nat.divisors n, val n 4 2 d = c) : a n = c := by
  unfold a uhat
  exact fold_eq (Nat.divisors n) (fun d => val n 4 2 d) (n : ℤ) c hc1 hc2 hc3

theorem odd_dvd {n d : ℕ} (hd : d ∣ n) (ho : Odd n) : Odd d := by
  obtain ⟨e, he⟩ := hd
  have h2 : Odd (d * e) := by rw [← he]; exact ho
  rw [Nat.odd_mul] at h2
  exact h2.1

theorem a_even {n : ℕ} (hn : 4 ≤ n) (he : Even n) : a n = 4 := by
  have hn' : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  refine a_eq hn' (fun d hd => ?_)
    ⟨2, Nat.mem_divisors.mpr ⟨(by obtain ⟨k, rfl⟩ := he; exact ⟨k, by ring⟩ : 2 ∣ n), by omega⟩,
      by rw [tval2]; exact min_eq_right hn'⟩
  · have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have h1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    rcases val_cases (n := n) (d := d) h1 with h | h | h
    · rw [h]; exact le_min hn' (by norm_num)
    · rw [h]; exact le_min hn' (by norm_num)
    · rw [h]; exact le_min hn' (by norm_num)

theorem a_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) : a n = 5 := by
  have hn' : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  refine a_eq hn' (fun d hd => ?_)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩, by rw [tval1]; exact min_eq_right hn'⟩
  · have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hodd : Odd d := odd_dvd hdvd ho
    have h1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hpar : d % 2 = 1 := Nat.odd_iff.mp hodd
    have hc : d = 1 ∨ d = 3 ∨ 5 ≤ d := by omega
    rcases hc with rfl | rfl | h
    · rw [tval1]; exact le_min hn' (by norm_num)
    · rw [tval3]; exact le_min hn' (by norm_num)
    · rw [tvalge n d h]; exact le_min hn' (by norm_num)

theorem a_one : a 1 = 1 := by
  refine a_eq (by norm_num) (fun d hd => ?_)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd 1, by decide⟩, by rw [tval1]; norm_num⟩
  · rw [Nat.divisors_one] at hd
    simp only [Finset.mem_singleton] at hd
    rcases hd with rfl
    rw [tval1]
    norm_num

theorem a_two : a 2 = 2 := by
  refine a_eq (by norm_num) (fun d hd => ?_)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd 2, by decide⟩, by rw [tval1]; norm_num⟩
  · have hdvd : d ∣ 2 := (Nat.mem_divisors.mp hd).1
    have := (by decide : Nat.Prime 2).eq_one_or_self_of_dvd d hdvd
    rcases this with rfl | rfl
    · rw [tval1]; norm_num
    · rw [tval2]; norm_num

theorem a_three : a 3 = 3 := by
  refine a_eq (by norm_num) (fun d hd => ?_)
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd 3, by decide⟩, by rw [tval1]; norm_num⟩
  · have hdvd : d ∣ 3 := (Nat.mem_divisors.mp hd).1
    have := (by decide : Nat.Prime 3).eq_one_or_self_of_dvd d hdvd
    rcases this with rfl | rfl
    · rw [tval1]; norm_num
    · rw [tval3]; norm_num

theorem a_four : a 4 = 4 := a_even (by decide) (by decide)

theorem a_five : a 5 = 5 := a_odd (by decide) (by decide)

theorem recurrence : ∀ n : ℕ, 5 < n → a n = a (n - 2) := by
  intro n hn
  rcases Nat.even_or_odd n with h | h
  · have h0 : n % 2 = 0 := Nat.even_iff.mp h
    have g0 : (n - 2) % 2 = 0 := by omega
    rw [a_even (by omega) h, a_even (by omega) (Nat.even_iff.mpr g0)]
  · have h1 : n % 2 = 1 := Nat.odd_iff.mp h
    have g1 : (n - 2) % 2 = 1 := by omega
    rw [a_odd (by omega) h, a_odd (by omega) (Nat.odd_iff.mpr g1)]

-- The generating function

theorem coeff_shift (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (X ^ 2 * f) = if n < 2 then 0 else coeff (n - 2) f := by
  have hX2 : X ^ 2 * f = X * (X * f) := by rw [pow_two, mul_assoc]
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [if_pos h]
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · rw [hX2]
      exact coeff_zero_X_mul _
    · rw [hX2, coeff_succ_X_mul, coeff_zero_X_mul]
  · rw [if_neg (by omega : ¬ n < 2)]
    have := coeff_X_pow_mul f 2 (n - 2)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at this
    exact this

theorem coeff_rhs (n : ℕ) :
    coeff n ((X : PowerSeries ℤ) * (-2 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1)) =
      if n = 0 then 0 else if n = 1 then -1 else if n ≤ 5 then -2 else 0 := by
  have hx : (X : PowerSeries ℤ) * (-2 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1)
      = C (-2) * X ^ 5 + C (-2) * X ^ 4 + C (-2) * X ^ 3 + C (-2) * X ^ 2 + C (-1) * X := by
    simp only [show (C (-2) : PowerSeries ℤ) = (-2 : PowerSeries ℤ) from by simp,
      show (C (-1) : PowerSeries ℤ) = (-1 : PowerSeries ℤ) from by simp]
    ring
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n from by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | hn
  all_goals
    rw [hx]
    simp only [map_add, coeff_C_mul, coeff_X_pow, coeff_X]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h5 : ¬(n = (5:ℕ)) := by omega
    have h4 : ¬(n = 4) := by omega
    have h3 : ¬(n = 3) := by omega
    have h2 : ¬(n = 2) := by omega
    have h1 : ¬(n = 1) := by omega
    have h0 : ¬(n = 0) := by omega
    have hle : ¬(n ≤ 5) := by omega
    simp only [h0, h1, h2, h3, h4, h5, hle]
    norm_num

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (X ^ 2 - 1)
    = X * (-2 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  refine PowerSeries.ext (fun n => ?_)
  have hL : coeff n (A * (X ^ 2 - 1))
      = (if n < 2 then 0 else coeff (n - 2) A) - coeff n A := by
    rw [mul_sub, mul_one, LinearMap.map_sub, mul_comm A (X ^ 2), coeff_shift]
  have hA' : ∀ m : ℕ, coeff m A = (if m = 0 then (0 : ℤ) else a m) := by
    intro m
    rw [hA, PowerSeries.coeff_mk]
  rw [hL]
  simp only [hA']
  rw [coeff_rhs n]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n from by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | hn
  · norm_num
  · norm_num [a_one]
  · norm_num [a_two]
  · norm_num [a_one, a_three]
  · norm_num [a_two, a_four]
  · norm_num [a_three, a_five]
  · have hn0 : ¬(n - 2 = 0) := by omega
    have hn1 : ¬(n = 0) := by omega
    have hn2 : ¬(n = 1) := by omega
    have hn5 : ¬(n ≤ 5) := by omega
    have hs : ¬(n < 2) := by omega
    simp only [hs, hn0, hn1, hn2, hn5]
    rw [recurrence n (by omega : 5 < n)]
    simp

theorem solution_pair :
    (∀ n : ℕ, 5 < n → a n = a (n - 2)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (X ^ 2 - 1)
      = X * (-2 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1) :=
  ⟨recurrence, gf⟩

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a291520.main := by
  exact OMA.Aux.solution_pair
```
