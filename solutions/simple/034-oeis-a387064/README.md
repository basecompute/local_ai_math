# 034 · A387064: Total number of entries in rows 0 to n of Pascal's triangle multiple of n.

- **Problem id:** `oeis-a387064` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A387064
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a387064 (open at launch; first solved there 2026-11-28; reference proof 15 lines)
- **Exactly what the model saw:** [`problems/simple/034-oeis-a387064/`](../../../problems/simple/034-oeis-a387064/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

a(p) = p-1, a(p^2) = p*(p-1) for p prime. Conjecture: a(p^k) = (p-1)*p^(k-1) for p prime.

## Lean target

`OMA.S_oeis_a387064.main` in `OMAStatements.S_oeis_a387064`:

```lean
theorem main : ∀ p k : ℕ, p.Prime → 1 ≤ k → a (p ^ k) = (p - 1) * p ^ (k - 1)
```

## Outcome

**Solved** on attempt 1 of 3 (86,357 output tokens, proof).

Totals over all attempts: 1 attempt(s), 86,357 output tokens, 4,348,796 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 86,357 | 142,631 | 4,348,796 | 66 | 70 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a387064

namespace OMA.Aux

open scoped BigOperators
open Finset Nat

theorem Ico_card_eq (a b : ℕ) (hab : a ≤ b) : (Finset.Ico a b).card = b - a := by
  have h : Finset.Ico a b = Finset.image (fun i => i + a) (Finset.range (b - a)) := by
    ext i
    simp only [mem_Ico, mem_image, mem_range]
    constructor
    · intro hi
      exact ⟨i - a, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      omega
  rw [h]
  rw [Finset.card_image_of_injective _ (fun _ _ h2 => Nat.add_right_cancel h2)]
  rw [Finset.card_range]

/-- If `r < p^k` then no entry of row `r` is divisible by `p^k`. -/
theorem row_not_dvd (p k r j : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hr : r < p ^ k) (hj : j ≤ r) :
    ¬ (p ^ k ∣ Nat.choose r j) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hlog : Nat.log p r < k := by
    by_cases hr0 : r = 0
    · rw [hr0, Nat.log_zero_right]
      omega
    · exact (Nat.log_lt_iff_lt_pow hp.one_lt hr0).mpr hr
  have hnz : Nat.choose r j ≠ 0 := Nat.choose_ne_zero hj
  have hv : padicValNat p (Nat.choose r j) =
      #{i ∈ Finset.Ico 1 k | p ^ i ≤ j % p ^ i + (r - j) % p ^ i} :=
    padicValNat_choose hj hlog
  have hcard : #{i ∈ Finset.Ico 1 k | p ^ i ≤ j % p ^ i + (r - j) % p ^ i} ≤ k - 1 := by
    have h1 : (#{i ∈ Finset.Ico 1 k | p ^ i ≤ j % p ^ i + (r - j) % p ^ i} : ℕ) ≤
        (Finset.Ico 1 k).card :=
      Finset.card_filter_le (Finset.Ico 1 k) (fun i => p ^ i ≤ j % p ^ i + (r - j) % p ^ i)
    have h2 : (Finset.Ico 1 k).card = k - 1 := Ico_card_eq 1 k hk
    omega
  intro hd
  have hle : k ≤ padicValNat p (Nat.choose r j) := (padicValNat_dvd_iff_le hnz).mp hd
  omega

/-- Carry description for row `p^k`. -/
theorem carry_set (p k j : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j < p ^ k) :
    {i ∈ Finset.Ico 1 (k + 1) | p ^ i ≤ j % p ^ i + (p ^ k - j) % p ^ i} =
      Finset.Ico (padicValNat p j + 1) (k + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set t := padicValNat p j with htdef
  have htlt : t < k := by
    have hlog : Nat.log p j < k := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hj2
    have := padicValNat_le_nat_log (p := p) j
    omega
  have hdvd_char : ∀ i, i ≤ k → (p ^ i ∣ j ↔ i ≤ t) := by
    intro i hi
    constructor
    · intro hij
      by_contra h
      have hi2 : t + 1 ≤ i := by omega
      exact pow_succ_padicValNat_not_dvd (by omega) ((pow_dvd_pow p hi2).trans hij)
    · intro hi2
      exact (pow_dvd_pow p hi2).trans pow_padicValNat_dvd
  ext i
  simp only [mem_Ico, mem_filter, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hi : i ≤ k := h2
    have hpos : 0 < p ^ i := pow_pos hp.pos i
    have hgt : t < i := by
      by_contra hh
      have hij : p ^ i ∣ j := (hdvd_char i hi).mpr (by omega)
      have hmod : j % p ^ i = 0 := Nat.mod_eq_zero_of_dvd hij
      have hkn : p ^ i ∣ p ^ k - j := Nat.dvd_sub (pow_dvd_pow p (by omega)) hij
      have hmod2 : (p ^ k - j) % p ^ i = 0 := Nat.mod_eq_zero_of_dvd hkn
      omega
    exact ⟨by omega, hi⟩
  · rintro ⟨h1, h2⟩
    have hi : i ≤ k := by omega
    have hnd : ¬ p ^ i ∣ j := by
      intro h'
      have := (hdvd_char i hi).mp h'
      omega
    have hpos : 0 < p ^ i := pow_pos hp.pos i
    have hu : j % p ^ i < p ^ i := Nat.mod_lt j hpos
    have hne : j % p ^ i ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hpow : p ^ i ∣ p ^ k := pow_dvd_pow p hi
    have hD : p ^ i ∣ j - j % p ^ i := by
      have heq : j = j % p ^ i + p ^ i * (j / p ^ i) := by
        have h2 : p ^ i * (j / p ^ i) + j % p ^ i = j := Nat.div_add_mod j (p ^ i)
        omega
      exact ⟨j / p ^ i, by omega⟩
    have hM : p ^ i ∣ p ^ k - (j - j % p ^ i) := Nat.dvd_sub hpow hD
    have hjle : j ≤ p ^ k := Nat.le_of_lt hj2
    have hXpos : 0 < p ^ k - (j - j % p ^ i) := by
      have : j - j % p ^ i < p ^ k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj2
      omega
    have hMpos : p ^ i ≤ p ^ k - (j - j % p ^ i) := Nat.le_of_dvd hXpos hM
    have hdv2 : p ^ i ∣ p ^ k - (j - j % p ^ i) - p ^ i := Nat.dvd_sub hM (dvd_refl _)
    have hmodM : (p ^ k - (j - j % p ^ i) - p ^ i) % p ^ i = 0 :=
      Nat.mod_eq_zero_of_dvd hdv2
    have hm : (p ^ k - j) % p ^ i = p ^ i - j % p ^ i := by
      have e1 : p ^ k - j = (p ^ k - (j - j % p ^ i) - p ^ i) + (p ^ i - j % p ^ i) := by
        have : j % p ^ i ≤ j := Nat.mod_le j _
        omega
      rw [e1, Nat.add_mod, hmodM, Nat.zero_add]
      have hb : p ^ i - j % p ^ i < p ^ i := by omega
      rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hm]
    omega

/-- Divisibility of entries in row `p^k`. -/
theorem row_dvd_iff (p k j : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j < p ^ k) :
    (p ^ k ∣ Nat.choose (p ^ k) j) ↔ ¬ p ∣ j := by
  haveI : Fact p.Prime := ⟨hp⟩
  set t := padicValNat p j with htdef
  have htlt : t < k := by
    have hlog : Nat.log p j < k := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hj2
    have := padicValNat_le_nat_log (p := p) j
    omega
  have hnz : Nat.choose (p ^ k) j ≠ 0 := Nat.choose_ne_zero (Nat.le_of_lt hj2)
  have hv : padicValNat p (Nat.choose (p ^ k) j) =
      #{i ∈ Finset.Ico 1 (k + 1) | p ^ i ≤ j % p ^ i + (p ^ k - j) % p ^ i} :=
    padicValNat_choose (Nat.le_of_lt hj2) (by
      have : Nat.log p (p ^ k) = k := Nat.log_pow hp.one_lt k
      omega)
  have hc : #{i ∈ Finset.Ico 1 (k + 1) | p ^ i ≤ j % p ^ i + (p ^ k - j) % p ^ i} = k - t := by
    rw [carry_set p k j hp hk hj1 hj2]
    rw [Ico_card_eq (t + 1) (k + 1) (by omega)]
    omega
  constructor
  · intro h hd
    have hle := (padicValNat_dvd_iff_le hnz).mp h
    rw [hv, hc] at hle
    have : 1 ≤ t := one_le_padicValNat_of_dvd (by omega) hd
    omega
  · intro h
    have ht0 : t = 0 := padicValNat.eq_zero_of_not_dvd h
    have hc2 : #{i ∈ Finset.Ico 1 (k + 1) | p ^ i ≤ j % p ^ i + (p ^ k - j) % p ^ i} = k := by
      omega
    have hle : k ≤ padicValNat p (Nat.choose (p ^ k) j) := by omega
    exact (padicValNat_dvd_iff_le hnz).mpr hle

end OMA.Aux

namespace OMA.Aux

open scoped BigOperators
open Finset Nat

theorem hEq_pow (p k : ℕ) (hk : 1 ≤ k) : p * p ^ (k - 1) = p ^ k := by
  calc p * p ^ (k - 1) = p ^ (k - 1) * p := Nat.mul_comm _ _
    _ = p ^ ((k - 1) + 1) := (Nat.pow_succ p (k - 1)).symm
    _ = p ^ k := by rw [show (k - 1) + 1 = k by omega]

theorem dvd_set (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    (Finset.range (p ^ k + 1)).filter (fun j => p ∣ j) =
      Finset.image (fun m => p * m) (Finset.range (p ^ (k - 1) + 1)) := by
  have hEq : p * p ^ (k - 1) = p ^ k := hEq_pow p k hk
  ext j
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, rfl⟩ := h2
    have hle : c ≤ p ^ (k - 1) :=
      Nat.le_of_mul_le_mul_left (by omega) hp.pos
    exact ⟨c, by omega, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨?_, m, rfl⟩
    calc p * m ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p (by omega)
      _ = p ^ k := hEq
      _ < p ^ k + 1 := by omega

theorem count_not_dvd (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    ((Finset.range (p ^ k + 1)).filter (fun j => ¬ p ∣ j)).card = p ^ k - p ^ (k - 1) := by
  have hSc : (Finset.range (p ^ k + 1)).card = p ^ k + 1 := Finset.card_range _
  have hd : (Finset.range (p ^ k + 1)).filter (fun j => p ∣ j) =
      Finset.image (fun m => p * m) (Finset.range (p ^ (k - 1) + 1)) :=
    dvd_set p k hp hk
  have hd2 : ((Finset.range (p ^ k + 1)).filter (fun j => p ∣ j)).card = p ^ (k - 1) + 1 := by
    rw [hd, Finset.card_image_of_injective _ (fun _ _ => Nat.eq_of_mul_eq_mul_left hp.pos)]
    rw [Finset.card_range]
  have hcomp : (Finset.range (p ^ k + 1)).filter (fun j => ¬ p ∣ j) =
      Finset.range (p ^ k + 1) \ (Finset.range (p ^ k + 1)).filter (fun j => p ∣ j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hSc, hd2]
  omega

theorem a_eq (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    OMA.S_oeis_a387064.a (p ^ k) = p ^ k - p ^ (k - 1) := by
  have hk0 : k ≠ 0 := by omega
  have h1lt : 1 < p ^ k := Nat.one_lt_pow hk0 hp.one_lt
  have hne : ¬ (p ^ k ∣ 1) := by
    intro hd
    have hle := Nat.le_of_dvd Nat.one_pos hd
    omega
  simp only [OMA.S_oeis_a387064.a]
  rw [Finset.range_add_one, Finset.sum_insert (by simpa using (show ¬ (p ^ k < p ^ k) from lt_irrefl _))]
  have hz : ∀ r ∈ Finset.range (p ^ k),
      ((Finset.range (r + 1)).filter (fun j => p ^ k ∣ Nat.choose r j)).card = 0 := by
    intro r hr
    have hlt : r < p ^ k := Finset.mem_range.mp hr
    have hE : (Finset.range (r + 1)).filter (fun j => p ^ k ∣ Nat.choose r j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj
      exact row_not_dvd p k r j hp hk hlt (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [hE]
    simp
  rw [Finset.sum_eq_zero hz, add_zero]
  have hf : (Finset.range (p ^ k + 1)).filter (fun j => p ^ k ∣ Nat.choose (p ^ k) j) =
      (Finset.range (p ^ k + 1)).filter (fun j => ¬ p ∣ j) := by
    refine Finset.filter_congr ?_
    intro j hj
    simp only [Finset.mem_range] at hj
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Nat.choose_zero_right]
      exact ⟨fun h _ => hne h, fun h => absurd (dvd_zero p) h⟩
    · rcases eq_or_ne j (p ^ k) with rfl | hjn
      · rw [Nat.choose_self]
        exact ⟨fun h _ => hne h, fun h => absurd (dvd_pow_self p hk0) h⟩
      · have hj1 : 1 ≤ j := by omega
        have hj2 : j < p ^ k := by omega
        exact row_dvd_iff p k j hp hk hj1 hj2
  rw [hf, count_not_dvd p k hp hk]

theorem a_pow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    OMA.S_oeis_a387064.a (p ^ k) = (p - 1) * p ^ (k - 1) := by
  rw [a_eq p k hp hk, Nat.sub_mul, ← hEq_pow p k hk]
  omega

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a387064.main := by
  intro p k hp hk
  exact OMA.Aux.a_pow p k hp hk
```
