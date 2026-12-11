# 048 · A210374: Number of 2 X 2 matrices with all terms in {0,1,...,n} and (sum of terms) = n+2.

- **Problem id:** `oeis-a210374` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A210374
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a210374 (open at launch; first solved there 2026-11-28; reference proof 34 lines)
- **Exactly what the model saw:** [`problems/medium/048-oeis-a210374/`](../../../problems/medium/048-oeis-a210374/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjectures from Colin Barker, Dec 07 2017: G.f.: x*(4 + 3*x - 12*x^2 + 6*x^3) / (1 - x )^4. a(n) = (-36 + 47*n + 12*n^2 + n^3) / 6 for n>0. a(n) = 4*a(n-1) - 6*a(n-2) + 4*a(n-3) - a(n-4) for n>4.

## Lean target

`OMA.S_oeis_a210374.main` in `OMAStatements.S_oeis_a210374`:

```lean
theorem main : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 4 =
      PowerSeries.X * (4 + 3 * PowerSeries.X - 12 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3) ∧
    (∀ n : ℕ, 0 < n → (a n : ℚ) = (-36 + 47 * (n : ℚ) + 12 * (n : ℚ) ^ 2 + (n : ℚ) ^ 3) / 6) ∧
    (∀ n : ℕ, 4 < n →
      (a n : ℤ) = 4 * (a (n - 1) : ℤ) - 6 * (a (n - 2) : ℤ) + 4 * (a (n - 3) : ℤ)
        - (a (n - 4) : ℤ))
```

## Outcome

**Solved** on attempt 1 of 3 (191,055 output tokens, proof).

Totals over all attempts: 1 attempt(s), 191,055 output tokens, 16,441,567 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 191,055 | 307,088 | 16,441,567 | 132 | 134 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a210374

namespace OMA.Aux
open Finset

def tsum (t : ℕ × ℕ × ℕ) : ℕ := t.1 + t.2.1 + t.2.2
def qsum (t : ℕ × ℕ × ℕ × ℕ) : ℕ := t.1 + t.2.1 + t.2.2.1 + t.2.2.2

/-- pairs of naturals with given sum -/
def pset (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1)).image fun a => (a, m - a)

def tset (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ (Finset.range (m + 1) ×ˢ Finset.range (m + 1))).filter
    (fun t => tsum t = m)

def qset (m : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ
      (Finset.range (m + 1) ×ˢ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)))).filter
    fun t => qsum t = m

lemma mem_pset {m x y : ℕ} : (x, y) ∈ pset m ↔ x + y = m := by
  classical
  rw [pset]
  simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    omega
  · intro h
    exact ⟨x, by omega, rfl, by omega⟩

lemma card_pset (m : ℕ) : #(pset m) = m + 1 := by
  classical
  rw [pset]
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_range]
  · intro a b hab
    exact congrArg Prod.fst hab

lemma mem_tset {m : ℕ} {t : ℕ × ℕ × ℕ} : t ∈ tset m ↔ tsum t = m := by
  classical
  change t ∈ (Finset.range (m + 1) ×ˢ (Finset.range (m + 1) ×ˢ Finset.range (m + 1))).filter
      (fun x => tsum x = m) ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  simp only [tsum]
  omega

lemma mem_qset {m : ℕ} {t : ℕ × ℕ × ℕ × ℕ} : t ∈ qset m ↔ qsum t = m := by
  classical
  change t ∈ (Finset.range (m + 1) ×ˢ
      (Finset.range (m + 1) ×ˢ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)))).filter
      (fun x => qsum x = m) ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  simp only [qsum]
  omega

lemma biUnion_tset (m : ℕ) :
    tset m = (Finset.range (m + 1)).biUnion (fun b => (pset b).image fun p => (m - b, p.1, p.2)) := by
  classical
  ext t
  rw [Finset.mem_biUnion, mem_tset]
  simp only [Finset.mem_image, Prod.exists, mem_pset, tsum]
  constructor
  · intro h
    have h1 : m - (m - t.1) = t.1 := by omega
    refine ⟨m - t.1, ?_, t.2.1, t.2.2, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
    · rw [h1]
  · rintro ⟨b, hb, x, y, hxy, hEq⟩
    have hb' : b ≤ m := by simpa using hb
    subst hEq
    show (m - b) + x + y = m
    omega

lemma card_tset (m : ℕ) : #(tset m) = Nat.choose (m + 2) 2 := by
  classical
  have hd : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ)
      (fun b => (pset b).image fun p => (m - b, p.1, p.2)) := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨p, -, rfl⟩ := hx1
    obtain ⟨q, -, hq⟩ := hx2
    have hmeq : m - b = m - a := by
      show (m - b, q.1, q.2).1 = (m - a, p.1, p.2).1
      exact congrArg Prod.fst hq
    have ha' : a ≤ m := by simpa using ha
    have hb' : b ≤ m := by simpa using hb
    omega
  rw [biUnion_tset m, Finset.card_biUnion hd]
  have hcard :
      ∀ b ∈ Finset.range (m + 1), #((pset b).image fun p => (m - b, p.1, p.2)) = b + 1 := by
    intro b _
    rw [Finset.card_image_of_injective]
    · rw [card_pset]
    · intro p q hpq
      have h : (m - b, (p.1, p.2)) = (m - b, (q.1, q.2)) := hpq
      have h2 : (p.1, p.2) = (q.1, q.2) := congrArg Prod.snd h
      exact Prod.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)
  rw [Finset.sum_congr rfl hcard]
  have h3 : ∀ i : ℕ, i + 1 = Nat.choose (i + 1) 1 := by
    intro i
    rw [Nat.choose_one_right]
  refine (Finset.sum_congr rfl (fun i _ => h3 i)).trans ?_
  rw [Nat.sum_range_add_choose]

/-- quadruples of naturals with sum `m`, decomposed by the first coordinate -/
lemma biUnion_qset (m : ℕ) :
    qset m = (Finset.range (m + 1)).biUnion (fun b => (tset b).image fun t => (m - b, t)) := by
  classical
  ext t
  rw [Finset.mem_biUnion, mem_qset]
  simp only [Finset.mem_image, Prod.exists, mem_tset, tsum, qsum]
  constructor
  · intro h
    have h1 : m - (m - t.1) = t.1 := by omega
    refine ⟨m - t.1, ?_, t.2.1, t.2.2.1, t.2.2.2, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
    · rw [h1]
  · rintro ⟨b, hb, x, y, z, hxyz, hEq⟩
    have hb' : b ≤ m := by simpa using hb
    subst hEq
    show (m - b) + x + y + z = m
    omega

lemma card_qset (m : ℕ) : #(qset m) = Nat.choose (m + 3) 3 := by
  classical
  have hd : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ)
      (fun b => (tset b).image fun t => (m - b, t)) := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨p, -, rfl⟩ := hx1
    obtain ⟨q, -, hq⟩ := hx2
    have hmeq : m - b = m - a := by
      show (m - b, q).1 = (m - a, p).1
      exact congrArg Prod.fst hq
    have ha' : a ≤ m := by simpa using ha
    have hb' : b ≤ m := by simpa using hb
    omega
  rw [biUnion_qset m, Finset.card_biUnion hd]
  have hcard : ∀ b ∈ Finset.range (m + 1), #((tset b).image fun t => (m - b, t)) =
      Nat.choose (b + 2) 2 := by
    intro b _
    rw [Finset.card_image_of_injective]
    · rw [card_tset]
    · intro p q hpq
      have h : (m - b, p) = (m - b, q) := hpq
      exact congrArg Prod.snd h
  rw [Finset.sum_congr rfl hcard]
  rw [Nat.sum_range_add_choose]

def qc (b : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.Icc 0 b ×ˢ (Finset.Icc 0 b ×ˢ (Finset.Icc 0 b ×ˢ Finset.Icc 0 b))

lemma a_eq_card (n : ℕ) :
    OMA.S_oeis_a210374.a n = #((qc n).filter (fun t => qsum t = n + 2)) := rfl

lemma mem_qc {b : ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ qc b ↔ t.1 ≤ b ∧ t.2.1 ≤ b ∧ t.2.2.1 ≤ b ∧ t.2.2.2 ≤ b := by
  classical
  change t ∈ (Finset.Icc 0 b ×ˢ (Finset.Icc 0 b ×ˢ (Finset.Icc 0 b ×ˢ Finset.Icc 0 b))) ↔ _
  rw [Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
    Finset.mem_Icc, Finset.mem_Icc]
  omega

def bad1 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (qset (n + 2)).filter (fun t => n < t.1)
def bad2 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (qset (n + 2)).filter (fun t => n < t.2.1)
def bad3 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (qset (n + 2)).filter (fun t => n < t.2.2.1)
def bad4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (qset (n + 2)).filter (fun t => n < t.2.2.2)

lemma mem_bad1 {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ} : t ∈ bad1 n ↔ qsum t = n + 2 ∧ n < t.1 := by
  classical
  rw [bad1, Finset.mem_filter]
  exact ⟨fun h => ⟨mem_qset.mp h.1, h.2⟩, fun h => ⟨mem_qset.mpr h.1, h.2⟩⟩

lemma mem_bad2 {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ} : t ∈ bad2 n ↔ qsum t = n + 2 ∧ n < t.2.1 := by
  classical
  rw [bad2, Finset.mem_filter]
  exact ⟨fun h => ⟨mem_qset.mp h.1, h.2⟩, fun h => ⟨mem_qset.mpr h.1, h.2⟩⟩

lemma mem_bad3 {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ} : t ∈ bad3 n ↔ qsum t = n + 2 ∧ n < t.2.2.1 := by
  classical
  rw [bad3, Finset.mem_filter]
  exact ⟨fun h => ⟨mem_qset.mp h.1, h.2⟩, fun h => ⟨mem_qset.mpr h.1, h.2⟩⟩

lemma mem_bad4 {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ} : t ∈ bad4 n ↔ qsum t = n + 2 ∧ n < t.2.2.2 := by
  classical
  rw [bad4, Finset.mem_filter]
  exact ⟨fun h => ⟨mem_qset.mp h.1, h.2⟩, fun h => ⟨mem_qset.mpr h.1, h.2⟩⟩

lemma good_eq (n : ℕ) :
    (qc n).filter (fun t => qsum t = n + 2)
      = (qset (n + 2)).filter
        (fun t => t.1 ≤ n ∧ t.2.1 ≤ n ∧ t.2.2.1 ≤ n ∧ t.2.2.2 ≤ n) := by
  classical
  ext t
  rw [Finset.mem_filter, Finset.mem_filter, mem_qc, mem_qset]
  omega

lemma bad_union_eq (n : ℕ) :
    (qset (n + 2)).filter
      (fun t => ¬ (t.1 ≤ n ∧ t.2.1 ≤ n ∧ t.2.2.1 ≤ n ∧ t.2.2.2 ≤ n))
      = bad1 n ∪ bad2 n ∪ bad3 n ∪ bad4 n := by
  classical
  ext t
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_union, mem_bad1, mem_bad2,
    mem_bad3, mem_bad4, mem_qset]
  omega

lemma inj_f1 (n : ℕ) :
    Function.Injective fun u : ℕ × ℕ × ℕ × ℕ => (u.1 + n + 1, u.2.1, u.2.2.1, u.2.2.2) := by
  intro a b hab
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  simp only [Prod.mk.injEq] at hab ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hab
  exact ⟨by omega, h2, h3, h4⟩

lemma inj_f2 (n : ℕ) :
    Function.Injective fun u : ℕ × ℕ × ℕ × ℕ => (u.1, u.2.1 + n + 1, u.2.2.1, u.2.2.2) := by
  intro a b hab
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  simp only [Prod.mk.injEq] at hab ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hab
  exact ⟨h1, by omega, h3, h4⟩

lemma inj_f3 (n : ℕ) :
    Function.Injective fun u : ℕ × ℕ × ℕ × ℕ => (u.1, u.2.1, u.2.2.1 + n + 1, u.2.2.2) := by
  intro a b hab
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  simp only [Prod.mk.injEq] at hab ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hab
  exact ⟨h1, h2, by omega, h4⟩

lemma inj_f4 (n : ℕ) :
    Function.Injective fun u : ℕ × ℕ × ℕ × ℕ => (u.1, u.2.1, u.2.2.1, u.2.2.2 + n + 1) := by
  intro a b hab
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  simp only [Prod.mk.injEq] at hab ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hab
  exact ⟨h1, h2, h3, by omega⟩

lemma img_bad1 (n : ℕ) :
    bad1 n = (qset 1).image fun u : ℕ × ℕ × ℕ × ℕ => (u.1 + n + 1, u.2.1, u.2.2.1, u.2.2.2) := by
  classical
  ext t
  rcases t with ⟨t1, t2, t3, t4⟩
  rw [Finset.mem_image, mem_bad1]
  simp only [qsum, mem_qset, Prod.exists, Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨t1 - (n + 1), t2, t3, t4, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨u1, u2, u3, u4, hu, h1, h2, h3, h4⟩
    omega

lemma img_bad2 (n : ℕ) :
    bad2 n = (qset 1).image fun u : ℕ × ℕ × ℕ × ℕ => (u.1, u.2.1 + n + 1, u.2.2.1, u.2.2.2) := by
  classical
  ext t
  rcases t with ⟨t1, t2, t3, t4⟩
  rw [Finset.mem_image, mem_bad2]
  simp only [qsum, mem_qset, Prod.exists, Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨t1, t2 - (n + 1), t3, t4, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨u1, u2, u3, u4, hu, h1, h2, h3, h4⟩
    omega

lemma img_bad3 (n : ℕ) :
    bad3 n = (qset 1).image
      fun u : ℕ × ℕ × ℕ × ℕ => (u.1, u.2.1, u.2.2.1 + n + 1, u.2.2.2) := by
  classical
  ext t
  rcases t with ⟨t1, t2, t3, t4⟩
  rw [Finset.mem_image, mem_bad3]
  simp only [qsum, mem_qset, Prod.exists, Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨t1, t2, t3 - (n + 1), t4, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨u1, u2, u3, u4, hu, h1, h2, h3, h4⟩
    omega

lemma img_bad4 (n : ℕ) :
    bad4 n = (qset 1).image fun u : ℕ × ℕ × ℕ × ℕ => (u.1, u.2.1, u.2.2.1, u.2.2.2 + n + 1) := by
  classical
  ext t
  rcases t with ⟨t1, t2, t3, t4⟩
  rw [Finset.mem_image, mem_bad4]
  simp only [qsum, mem_qset, Prod.exists, Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨t1, t2, t3, t4 - (n + 1), by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨u1, u2, u3, u4, hu, h1, h2, h3, h4⟩
    omega

lemma card_bad1 (n : ℕ) : #(bad1 n) = #(qset 1) := by
  classical
  rw [img_bad1, Finset.card_image_of_injective]
  exact inj_f1 n

lemma card_bad2 (n : ℕ) : #(bad2 n) = #(qset 1) := by
  classical
  rw [img_bad2, Finset.card_image_of_injective]
  exact inj_f2 n

lemma card_bad3 (n : ℕ) : #(bad3 n) = #(qset 1) := by
  classical
  rw [img_bad3, Finset.card_image_of_injective]
  exact inj_f3 n

lemma card_bad4 (n : ℕ) : #(bad4 n) = #(qset 1) := by
  classical
  rw [img_bad4, Finset.card_image_of_injective]
  exact inj_f4 n

lemma a_zero : OMA.S_oeis_a210374.a 0 = 0 := by
  classical
  rw [a_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hsum
  rw [mem_qc] at ht
  simp only [qsum] at hsum ⊢
  omega

lemma card_qset_one : #(qset 1) = 4 := by
  rw [card_qset]
  norm_num

lemma card_bad_union (n : ℕ) (hn : 1 ≤ n) : #(bad1 n ∪ bad2 n ∪ bad3 n ∪ bad4 n) = 16 := by
  classical
  have h12 : Disjoint (bad1 n) (bad2 n) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht1 ht2
    rw [mem_bad1] at ht1
    rw [mem_bad2] at ht2
    simp only [qsum] at ht1 ht2 ⊢
    omega
  have h13 : Disjoint (bad1 n) (bad3 n) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht1 ht3
    rw [mem_bad1] at ht1
    rw [mem_bad3] at ht3
    simp only [qsum] at ht1 ht3 ⊢
    omega
  have h23 : Disjoint (bad2 n) (bad3 n) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht2 ht3
    rw [mem_bad2] at ht2
    rw [mem_bad3] at ht3
    simp only [qsum] at ht2 ht3 ⊢
    omega
  have h14 : Disjoint (bad1 n) (bad4 n) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht1 ht4
    rw [mem_bad1] at ht1
    rw [mem_bad4] at ht4
    simp only [qsum] at ht1 ht4 ⊢
    omega
  have h24 : Disjoint (bad2 n) (bad4 n) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht2 ht4
    rw [mem_bad2] at ht2
    rw [mem_bad4] at ht4
    simp only [qsum] at ht2 ht4 ⊢
    omega
  have h34 : Disjoint (bad3 n) (bad4 n) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht3 ht4
    rw [mem_bad3] at ht3
    rw [mem_bad4] at ht4
    simp only [qsum] at ht3 ht4 ⊢
    omega
  have h123 : Disjoint (bad1 n ∪ bad2 n) (bad3 n) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht12 ht3
    simp only [Finset.mem_union] at ht12
    rcases ht12 with ht1 | ht2
    · exact Finset.disjoint_left.mp h13 ht1 ht3
    · exact Finset.disjoint_left.mp h23 ht2 ht3
  have h1234 : Disjoint (bad1 n ∪ bad2 n ∪ bad3 n) (bad4 n) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht123 ht4
    simp only [Finset.mem_union] at ht123
    rcases ht123 with ht12 | ht3
    · rcases ht12 with ht1 | ht2
      · exact Finset.disjoint_left.mp h14 ht1 ht4
      · exact Finset.disjoint_left.mp h24 ht2 ht4
    · exact Finset.disjoint_left.mp h34 ht3 ht4
  rw [Finset.card_union_of_disjoint h1234, Finset.card_union_of_disjoint h123,
    Finset.card_union_of_disjoint h12]
  rw [card_bad1, card_bad2, card_bad3, card_bad4, card_qset_one]
  try norm_num

lemma choose_a (n : ℕ) (hn : 1 ≤ n) :
    Nat.choose (n + 5) 3 = OMA.S_oeis_a210374.a n + 16 := by
  classical
  have h :=
    Finset.card_filter_add_card_filter_not
      (fun t : ℕ × ℕ × ℕ × ℕ => t.1 ≤ n ∧ t.2.1 ≤ n ∧ t.2.2.1 ≤ n ∧ t.2.2.2 ≤ n)
      (s := qset (n + 2))
  rw [← good_eq, ← a_eq_card] at h
  rw [bad_union_eq, card_bad_union n hn, card_qset (n + 2)] at h
  rw [show (n + 2 + 3 : ℕ) = n + 5 from rfl] at h
  omega

lemma choose_two_Q (k : ℕ) :
    ((Nat.choose k 2 : ℕ) : ℚ) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

lemma choose_three_Q (k : ℕ) :
    ((Nat.choose k 3 : ℕ) : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, choose_two_Q k]
    push_cast
    ring

lemma closed_form (n : ℕ) (hn : 0 < n) :
    (OMA.S_oeis_a210374.a n : ℚ) =
      (-36 + 47 * (n : ℚ) + 12 * (n : ℚ) ^ 2 + (n : ℚ) ^ 3) / 6 := by
  have h1 : ((Nat.choose (n + 5) 3 : ℕ) : ℚ) =
      ((n : ℚ) + 5) * ((n : ℚ) + 4) * ((n : ℚ) + 3) / 6 := by
    rw [choose_three_Q]
    push_cast
    ring
  have h2 : ((Nat.choose (n + 5) 3 : ℕ) : ℚ) = ((OMA.S_oeis_a210374.a n + 16 : ℕ) : ℚ) := by
    exact_mod_cast choose_a n hn
  rw [h2] at h1
  push_cast at h1 ⊢
  have h3 : (-36 + 47 * (n : ℚ) + 12 * (n : ℚ) ^ 2 + (n : ℚ) ^ 3) / 6 =
      ((n : ℚ) + 5) * ((n : ℚ) + 4) * ((n : ℚ) + 3) / 6 - 16 := by ring
  linarith

lemma a0q : (OMA.S_oeis_a210374.a 0 : ℚ) = 0 := by
  norm_cast

lemma a1q : (OMA.S_oeis_a210374.a 1 : ℚ) = 4 := by
  rw [closed_form 1 Nat.one_pos]
  norm_num

lemma a2q : (OMA.S_oeis_a210374.a 2 : ℚ) = 19 := by
  rw [closed_form 2 (by norm_num)]
  norm_num

lemma a3q : (OMA.S_oeis_a210374.a 3 : ℚ) = 40 := by
  rw [closed_form 3 (by norm_num)]
  norm_num

lemma a4q : (OMA.S_oeis_a210374.a 4 : ℚ) = 68 := by
  rw [closed_form 4 (by norm_num)]
  norm_num

lemma rec_Q (k : ℕ) :
    (OMA.S_oeis_a210374.a (k + 5) : ℚ) - 4 * (OMA.S_oeis_a210374.a (k + 4) : ℚ)
        + 6 * (OMA.S_oeis_a210374.a (k + 3) : ℚ) - 4 * (OMA.S_oeis_a210374.a (k + 2) : ℚ)
        + (OMA.S_oeis_a210374.a (k + 1) : ℚ) = 0 := by
  rw [closed_form (k + 5) (by omega), closed_form (k + 4) (by omega),
    closed_form (k + 3) (by omega), closed_form (k + 2) (by omega),
    closed_form (k + 1) (by omega)]
  push_cast
  ring

lemma coeff_prod (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk (fun n => (OMA.S_oeis_a210374.a n : ℚ))
        * (1 - PowerSeries.X) ^ 4) =
      (OMA.S_oeis_a210374.a n : ℚ) - 4 * (OMA.S_oeis_a210374.a (n - 1) : ℚ)
        + 6 * (OMA.S_oeis_a210374.a (n - 2) : ℚ) - 4 * (OMA.S_oeis_a210374.a (n - 3) : ℚ)
        + (OMA.S_oeis_a210374.a (n - 4) : ℚ) := by
  classical
  set A : PowerSeries ℚ := PowerSeries.mk fun n => (OMA.S_oeis_a210374.a n : ℚ) with hA
  have hA0 : PowerSeries.coeff 0 A = 0 := by
    rw [hA, PowerSeries.coeff_mk, a0q]
  have hX : ∀ d : ℕ,
      PowerSeries.coeff n (A * PowerSeries.X ^ d) = PowerSeries.coeff (n - d) A := fun d => by
    rw [PowerSeries.coeff_mul_X_pow']
    rcases Nat.lt_or_ge n d with h | h
    · rw [if_neg (by omega)]
      have h1 : n - d = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h1, hA0]
    · rw [if_pos h]
  have hX1 : PowerSeries.coeff n (A * PowerSeries.X) = PowerSeries.coeff (n - 1) A := by
    simpa using hX 1
  have h3 : A * (1 - PowerSeries.X) ^ 4 =
      A - PowerSeries.C (4 : ℚ) * (A * PowerSeries.X)
        + PowerSeries.C (6 : ℚ) * (A * PowerSeries.X ^ 2)
        - PowerSeries.C (4 : ℚ) * (A * PowerSeries.X ^ 3) + A * PowerSeries.X ^ 4 := by
    rw [show (1 - PowerSeries.X : PowerSeries ℚ) ^ 4 =
        1 - 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4
      from by ring]
    simp only [show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ)
        from (map_ofNat (f := PowerSeries.C) 4).symm,
      show (6 : PowerSeries ℚ) = PowerSeries.C (6 : ℚ)
        from (map_ofNat (f := PowerSeries.C) 6).symm]
    ring
  rw [h3]
  simp only [LinearMap.map_add, LinearMap.map_sub, PowerSeries.coeff_C_mul]
  rw [hX1, hX 2, hX 3, hX 4]
  simp only [hA, PowerSeries.coeff_mk]

lemma coeff_rhs (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * (4 + 3 * PowerSeries.X - 12 * PowerSeries.X ^ 2
        + 6 * PowerSeries.X ^ 3)) =
      (if k = 1 then (4 : ℚ) else 0) + (if k = 2 then 3 else 0)
        - (if k = 3 then 12 else 0) + (if k = 4 then 6 else 0) := by
  classical
  rw [show PowerSeries.X * (4 + 3 * PowerSeries.X - 12 * PowerSeries.X ^ 2
      + 6 * PowerSeries.X ^ 3)
      = PowerSeries.C (4 : ℚ) * PowerSeries.X ^ 1 + PowerSeries.C (3 : ℚ) * PowerSeries.X ^ 2
        - PowerSeries.C (12 : ℚ) * PowerSeries.X ^ 3 + PowerSeries.C (6 : ℚ) * PowerSeries.X ^ 4
    from by
      rw [show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ)
          from (map_ofNat (f := PowerSeries.C) 4).symm,
        show (3 : PowerSeries ℚ) = PowerSeries.C (3 : ℚ)
          from (map_ofNat (f := PowerSeries.C) 3).symm,
        show (12 : PowerSeries ℚ) = PowerSeries.C (12 : ℚ)
          from (map_ofNat (f := PowerSeries.C) 12).symm,
        show (6 : PowerSeries ℚ) = PowerSeries.C (6 : ℚ)
          from (map_ofNat (f := PowerSeries.C) 6).symm]
      ring]
  simp only [LinearMap.map_add, LinearMap.map_sub, PowerSeries.coeff_C_mul_X_pow]

lemma coeff_diff (k : ℕ) :
    (OMA.S_oeis_a210374.a k : ℚ) - 4 * (OMA.S_oeis_a210374.a (k - 1) : ℚ)
        + 6 * (OMA.S_oeis_a210374.a (k - 2) : ℚ) - 4 * (OMA.S_oeis_a210374.a (k - 3) : ℚ)
        + (OMA.S_oeis_a210374.a (k - 4) : ℚ)
      = (if k = 1 then (4 : ℚ) else 0) + (if k = 2 then 3 else 0)
        - (if k = 3 then 12 else 0) + (if k = 4 then 6 else 0) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k from by omega) with
    rfl | rfl | rfl | rfl | rfl | h
  · norm_num [a0q]
  · norm_num [a0q, a1q]
  · norm_num [a0q, a1q, a2q]
  · norm_num [a0q, a1q, a2q, a3q]
  · norm_num [a0q, a1q, a2q, a3q, a4q]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    rw [show (j + 5 - 1 : ℕ) = j + 4 by omega, show (j + 5 - 2 : ℕ) = j + 3 by omega,
      show (j + 5 - 3 : ℕ) = j + 2 by omega, show (j + 5 - 4 : ℕ) = j + 1 by omega]
    rw [rec_Q j]
    have e1 : ¬ (j + 5 = 1) := by omega
    have e2 : ¬ (j + 5 = 2) := by omega
    have e3 : ¬ (j + 5 = 3) := by omega
    have e4 : ¬ (j + 5 = 4) := by omega
    simp only [e1, e2, e3, e4, if_false]
    norm_num

lemma part1 : PowerSeries.mk (fun n => (OMA.S_oeis_a210374.a n : ℚ))
      * (1 - PowerSeries.X) ^ 4 =
    PowerSeries.X * (4 + 3 * PowerSeries.X - 12 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3) := by
  classical
  apply PowerSeries.ext
  intro k
  rw [coeff_prod, coeff_rhs, coeff_diff]

lemma part2 : ∀ n : ℕ, 0 < n →
    (OMA.S_oeis_a210374.a n : ℚ) =
      (-36 + 47 * (n : ℚ) + 12 * (n : ℚ) ^ 2 + (n : ℚ) ^ 3) / 6 :=
  fun n hn => closed_form n hn

lemma part3 : ∀ n : ℕ, 4 < n →
    (OMA.S_oeis_a210374.a n : ℤ) = 4 * (OMA.S_oeis_a210374.a (n - 1) : ℤ)
      - 6 * (OMA.S_oeis_a210374.a (n - 2) : ℤ) + 4 * (OMA.S_oeis_a210374.a (n - 3) : ℤ)
      - (OMA.S_oeis_a210374.a (n - 4) : ℤ) := by
  intro n hn
  have h := rec_Q (n - 5)
  rw [show (n - 5 + 5 : ℕ) = n by omega, show (n - 5 + 4 : ℕ) = n - 1 by omega,
    show (n - 5 + 3 : ℕ) = n - 2 by omega, show (n - 5 + 2 : ℕ) = n - 3 by omega,
    show (n - 5 + 1 : ℕ) = n - 4 by omega] at h
  have h2 : (OMA.S_oeis_a210374.a n : ℚ) = 4 * (OMA.S_oeis_a210374.a (n - 1) : ℚ)
      - 6 * (OMA.S_oeis_a210374.a (n - 2) : ℚ) + 4 * (OMA.S_oeis_a210374.a (n - 3) : ℚ)
      - (OMA.S_oeis_a210374.a (n - 4) : ℚ) := by
    linarith
  exact_mod_cast h2

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a210374.main := by
  exact ⟨OMA.Aux.part1, OMA.Aux.part2, OMA.Aux.part3⟩
```
