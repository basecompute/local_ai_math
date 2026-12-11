# 080 · A221525: Number of 0..n arrays of length 5 with each element differing from at least one neighbor by 2 or more.

- **Problem id:** `oeis-a221525` · **Tier:** hard · **Source:** OEIS conjectures — https://oeis.org/A221525
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a221525 (open at launch; first solved there 2026-11-28; reference proof 290 lines)
- **Exactly what the model saw:** [`problems/hard/080-oeis-a221525/`](../../../problems/hard/080-oeis-a221525/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

Conjectures from Colin Barker, Aug 06 2018: G.f.: 2*x^2*(3 + 29*x + 31*x^2 + 7*x^3 - 11*x^4 + 2*x^5 - x^6) / (1 - x)^6. a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6) for n>8.

## Lean target

`OMA.S_oeis_a221525.main` in `OMAStatements.S_oeis_a221525`:

```lean
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 6 =
      2 * X ^ 2 * (3 + 29 * X + 31 * X ^ 2 + 7 * X ^ 3 - 11 * X ^ 4 + 2 * X ^ 5 - X ^ 6) ∧
    ∀ n : ℕ, 8 < n → (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) +
      6 * a (n - 5) - a (n - 6)
```

## Outcome

**Solved** on attempt 2 of 3 (328,178 output tokens, proof).

Totals over all attempts: 2 attempt(s), 828,231 output tokens, 160,777,956 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 500,053 | 775,928 | 121,762,125 | 336 | 340 | 0 |
| 2 | solved | 328,178 | 470,181 | 39,015,831 | 169 | 172 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a221525

namespace OMA.Aux
open Finset
open scoped BigOperators

/-! The two relations -/

abbrev d2 (a b : ℕ) : Prop := a + 2 ≤ b ∨ b + 2 ≤ a
abbrev nr (a b : ℕ) : Prop := a ≤ b + 1 ∧ b ≤ a + 1

lemma d2c (a b : ℕ) : d2 a b ↔ d2 b a :=
  ⟨fun | .inl h => .inr h | .inr h => .inl h, fun | .inl h => .inr h | .inr h => .inl h⟩
lemma nr_comm (a b : ℕ) : nr a b ↔ nr b a := ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
lemma nr_iff_not_d2 {a b : ℕ} : nr a b ↔ ¬ d2 a b := by unfold d2 nr; omega
lemma d2_or_nr (a b : ℕ) : d2 a b ∨ nr a b := by unfold d2 nr; omega

def iA (a b : ℕ) : ℤ := if d2 a b then 1 else 0
def iP (a b : ℕ) : ℤ := if nr a b then 1 else 0

lemma iA_one {a b : ℕ} (h : d2 a b) : iA a b = 1 := by simp only [iA]; rw [if_pos h]
lemma iA_zero {a b : ℕ} (h : ¬ d2 a b) : iA a b = 0 := by simp only [iA]; rw [if_neg h]
lemma iP_one {a b : ℕ} (h : nr a b) : iP a b = 1 := by simp only [iP]; rw [if_pos h]
lemma iP_zero {a b : ℕ} (h : ¬ nr a b) : iP a b = 0 := by simp only [iP]; rw [if_neg h]
lemma iP_zero_d2 {a b : ℕ} (h : d2 a b) : iP a b = 0 := iP_zero (fun hh => nr_iff_not_d2.mp hh h)
lemma iP_one_nd2 {a b : ℕ} (h : ¬ d2 a b) : iP a b = 1 := iP_one (nr_iff_not_d2.mpr h)
lemma iA_ip_add (a b : ℕ) : iA a b + iP a b = 1 := by
  by_cases h : d2 a b
  · rw [iA_one h, iP_zero_d2 h]; norm_num
  · rw [iA_zero h, iP_one_nd2 h]; norm_num
lemma iA_symm (a b : ℕ) : iA a b = iA b a := by
  by_cases h : d2 a b
  · rw [iA_one h, iA_one ((d2c _ _).mpr h)]
  · rw [iA_zero h, iA_zero (fun hh => h ((d2c _ _).mpr hh))]
lemma iP_symm (a b : ℕ) : iP a b = iP b a := by
  by_cases h : nr a b
  · rw [iP_one h, iP_one ((nr_comm _ _).mpr h)]
  · rw [iP_zero h, iP_zero (fun hh => h ((nr_comm _ _).mpr hh))]

/-! Reduction of `good` to three conditions -/

theorem gdp (x : Fin 5 → ℕ) : OMA.S_oeis_a221525.good x ↔
    (d2 (x 0) (x 1) ∧ (d2 (x 1) (x 2) ∨ d2 (x 2) (x 3)) ∧ d2 (x 3) (x 4)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨j, hj, hd⟩ := h 0
      have hjv : j = (1 : Fin 5) := Fin.eq_of_val_eq (by omega)
      subst hjv; exact hd
    · obtain ⟨j, hj, hd⟩ := h 2
      have : (j : ℕ) = 1 ∨ (j : ℕ) = 3 := by omega
      rcases this with hh|hh
      · have hjv : j = (1 : Fin 5) := Fin.eq_of_val_eq hh
        subst hjv; exact Or.inl ((d2c _ _).mpr hd)
      · have hjv : j = (3 : Fin 5) := Fin.eq_of_val_eq hh
        subst hjv; exact Or.inr hd
    · obtain ⟨j, hj, hd⟩ := h 4
      have hjv : j = (3 : Fin 5) := Fin.eq_of_val_eq (by omega)
      subst hjv; exact (d2c _ _).mpr hd
  · rintro ⟨h0, h2, h4⟩
    intro i
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      fin_cases i <;> simp
    rcases hc with rfl|rfl|rfl|rfl|rfl
    · exact ⟨1, by decide, h0⟩
    · exact ⟨0, by decide, (d2c _ _).mpr h0⟩
    · cases h2 with
      | inl hh => exact ⟨1, by decide, (d2c _ _).mpr hh⟩
      | inr hh => exact ⟨3, by decide, hh⟩
    · exact ⟨4, by decide, h4⟩
    · exact ⟨3, by decide, (d2c _ _).mpr h4⟩

/-! Tuples -/

abbrev T5 := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))
/-- tuple order: (x 2, x 3, x 4, x 1, x 0), i.e. (c, d, e, b, a) -/
def tup (x : Fin 5 → ℕ) : T5 := (x 2, x 3, x 4, x 1, x 0)
def untup (t : T5) : Fin 5 → ℕ :=
  fun i => match (i : ℕ) with
    | 0 => t.2.2.2.2 | 1 => t.2.2.2.1 | 2 => t.1 | 3 => t.2.1 | _ => t.2.2.1
lemma untup_0 (t : T5) : untup t 0 = t.2.2.2.2 := rfl
lemma untup_1 (t : T5) : untup t 1 = t.2.2.2.1 := rfl
lemma untup_2 (t : T5) : untup t 2 = t.1 := rfl
lemma untup_3 (t : T5) : untup t 3 = t.2.1 := rfl
lemma untup_4 (t : T5) : untup t 4 = t.2.2.1 := rfl
lemma untup_tup (x : Fin 5 → ℕ) : untup (tup x) = x := by
  funext i
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl
lemma tup_untup (t : T5) : tup (untup t) = t := by
  cases t with | mk c d => cases d with | mk e b => cases b with | mk a f => simp [tup, untup]

def rng (n : ℕ) : Finset ℕ := Finset.range (n + 1)
def boxT (n : ℕ) : Finset T5 := rng n ×ˢ (rng n ×ˢ (rng n ×ˢ (rng n ×ˢ rng n)))

abbrev cond (a b c d e : ℕ) : Prop := d2 a b ∧ (d2 b c ∨ d2 c d) ∧ d2 d e
abbrev predT (t : T5) : Prop := cond t.2.2.2.2 t.2.2.2.1 t.1 t.2.1 t.2.2.1

def A5 (n : ℕ) : Set (Fin 5 → ℕ) := {x | (∀ i, x i ≤ n) ∧ OMA.S_oeis_a221525.good x}

theorem ncard_A5 (n : ℕ) :
    Set.ncard {x : Fin 5 → ℕ | (∀ i, x i ≤ n) ∧ predT (tup x)} = ((boxT n).filter predT).card := by
  classical
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (f := fun x _ => tup x) ?_ ?_ ?_
  · intro x hx
    have hb0 := hx.1 0
    have hb1 := hx.1 1
    have hb2 := hx.1 2
    have hb3 := hx.1 3
    have hb4 := hx.1 4
    have hbx : tup x ∈ (boxT n : Finset T5) := by
      simp only [boxT, rng, tup, Finset.mem_product, Finset.mem_range]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hbx, hx.2⟩
  · intro a b ha hb hh
    have := congr_arg untup hh
    rwa [untup_tup, untup_tup] at this
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    obtain ⟨hb, hp⟩ := ht
    have hbnd : ∀ i : Fin 5, untup t i ≤ n := by
      intro i
      have hq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
        fin_cases i <;> simp
      rcases hq with rfl|rfl|rfl|rfl|rfl <;>
        simp only [untup_0, untup_1, untup_2, untup_3, untup_4, boxT, rng, Finset.mem_product,
          Finset.mem_range] at hb ⊢ <;> omega
    have hpr : predT (tup (untup t)) := by rw [tup_untup]; exact hp
    exact ⟨untup t, ⟨hbnd, hpr⟩, tup_untup t⟩

theorem a_ncard (n : ℕ) : OMA.S_oeis_a221525.a n = (A5 n).ncard := rfl

theorem card_filter_cast (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ℤ) = ∑ x ∈ s, if p x then 1 else 0 := by
  norm_cast
  exact card_filter p s

/-- the five nested sums, in the order c, d, e, b, a -/
def sum5 (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) : ℤ :=
  ∑ c ∈ rng n, ∑ d ∈ rng n, ∑ e ∈ rng n, ∑ b ∈ rng n, ∑ a ∈ rng n, F a b c d e

theorem a_sum5 (n : ℕ) : (OMA.S_oeis_a221525.a n : ℤ) =
    sum5 n (fun a b c d e => if cond a b c d e then (1 : ℤ) else 0) := by
  classical
  show (((A5 n).ncard : ℤ)) = _
  have hred : A5 n = {x : Fin 5 → ℕ | (∀ i, x i ≤ n) ∧ predT (tup x)} := by
    ext x; simp only [A5, predT, tup, gdp]
  rw [hred, ncard_A5, card_filter_cast, boxT]
  unfold sum5
  simp only [rng, sum_product, predT, cond]

lemma cond_ind (a b c d e : ℕ) :
    (if cond a b c d e then (1 : ℤ) else 0)
      = iA a b * iA d e - iA a b * iP b c * iP c d * iA d e := by
  by_cases h1 : d2 a b <;> by_cases h2 : d2 d e <;> by_cases h3 : d2 b c <;> by_cases h4 : d2 c d <;>
    simp only [cond, iA, iP, nr_iff_not_d2, h1, h2, h3, h4, if_neg, if_pos, d2_or_nr,
      reduceIte, sub_self, sub_zero, mul_zero, zero_mul, mul_one, one_mul, sub_neg_eq_add] <;>
      norm_num <;> omega

theorem a_sub (n : ℕ) : (OMA.S_oeis_a221525.a n : ℤ)
    = sum5 n (fun a b c d e => iA a b * iA d e)
      - sum5 n (fun a b c d e => iA a b * iP b c * iP c d * iA d e) := by
  classical
  rw [a_sum5]
  have h1 : (fun a b c d e => if cond a b c d e then (1 : ℤ) else 0)
      = (fun a b c d e => iA a b * iA d e - iA a b * iP b c * iP c d * iA d e) := by
    funext a b c d e; exact cond_ind a b c d e
  rw [h1]
  unfold sum5
  simp only [sum_sub_distrib]

/-! The weighted counts -/

def gg (n u : ℕ) : ℤ := ∑ w ∈ rng n, iA w u
def TT (n : ℕ) : ℤ := ∑ u ∈ rng n, gg n u
def qq (n t : ℕ) : ℤ := ∑ u ∈ rng n, iP u t * gg n u
def BB (n : ℕ) : ℤ := ∑ t ∈ rng n, qq n t * qq n t

lemma card_rng (n : ℕ) : (rng n).card = n + 1 := Finset.card_range (n + 1)

theorem full_val (n : ℕ) : sum5 n (fun a b c d e => iA a b * iA d e)
    = (n + 1 : ℤ) * TT n * TT n := by
  classical
  have sa : ∀ (b c d e : ℕ), (∑ a ∈ rng n, iA a b * iA d e) = gg n b * iA d e := by
    intro b c d e; rw [← Finset.sum_mul, gg]
  have sb : ∀ (c d e : ℕ), (∑ b ∈ rng n, gg n b * iA d e) = TT n * iA d e := by
    intro c d e; rw [← Finset.sum_mul, TT]
  have se : ∀ (c d : ℕ), (∑ e ∈ rng n, TT n * iA d e) = TT n * gg n d := by
    intro c d
    rw [← Finset.mul_sum, gg]
    refine congrArg (HMul.hMul (TT n)) (Finset.sum_congr rfl (fun e _ => iA_symm d e))
  have sd : ∀ (c : ℕ), (∑ d ∈ rng n, TT n * gg n d) = TT n * TT n := by
    intro c; rw [← Finset.mul_sum, TT]
  have sc : (∑ c ∈ rng n, TT n * TT n) = (n + 1 : ℤ) * TT n * TT n := by
    rw [sum_const, card_rng, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
  show ∑ c ∈ rng n, ∑ d ∈ rng n, ∑ e ∈ rng n, ∑ b ∈ rng n, ∑ a ∈ rng n, (iA a b * iA d e) = _
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun b _ => sa b c d e))))]
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl
    (fun e _ => sb c d e)))]
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => se c d))]
  rw [Finset.sum_congr rfl (fun c _ => sd c)]
  exact sc

theorem bad_val (n : ℕ) : sum5 n (fun a b c d e => iA a b * iP b c * iP c d * iA d e) = BB n := by
  classical
  have sa : ∀ (b c d e : ℕ),
      (∑ a ∈ rng n, iA a b * iP b c * iP c d * iA d e) = gg n b * (iP b c * iP c d * iA d e) := by
    intro b c d e
    have h0 : (∑ a ∈ rng n, iA a b * iP b c * iP c d * iA d e)
        = ∑ a ∈ rng n, iA a b * (iP b c * iP c d * iA d e) :=
      Finset.sum_congr rfl (fun a _ => by ring)
    rw [h0, ← Finset.sum_mul, gg]
  have sb : ∀ (c d e : ℕ),
      (∑ b ∈ rng n, gg n b * (iP b c * iP c d * iA d e)) = qq n c * (iP c d * iA d e) := by
    intro c d e
    have h0 : (∑ b ∈ rng n, gg n b * (iP b c * iP c d * iA d e))
        = ∑ b ∈ rng n, (gg n b * iP b c) * (iP c d * iA d e) :=
      Finset.sum_congr rfl (fun b _ => by ring)
    rw [h0, ← Finset.sum_mul]
    have h1 : (∑ b ∈ rng n, gg n b * iP b c) = qq n c := by
      rw [qq]; refine Finset.sum_congr rfl (fun b _ => by ring)
    rw [h1]
  have se : ∀ (c d : ℕ), (∑ e ∈ rng n, qq n c * (iP c d * iA d e)) = qq n c * (iP c d * gg n d) := by
    intro c d
    have h0 : (∑ e ∈ rng n, qq n c * (iP c d * iA d e))
        = ∑ e ∈ rng n, (qq n c * iP c d) * iA d e :=
      Finset.sum_congr rfl (fun e _ => by ring)
    rw [h0, ← Finset.mul_sum]
    have h1 : (∑ e ∈ rng n, iA d e) = gg n d := by
      rw [gg]; refine Finset.sum_congr rfl (fun e _ => iA_symm d e)
    rw [h1]; ring
  have sd : ∀ (c : ℕ), (∑ d ∈ rng n, qq n c * (iP c d * gg n d)) = qq n c * (qq n c) := by
    intro c
    rw [← Finset.mul_sum]
    have h1 : (∑ d ∈ rng n, iP c d * gg n d) = qq n c := by
      rw [qq]; refine Finset.sum_congr rfl (fun d _ => by rw [iP_symm])
    rw [h1]
  have scc : (∑ c ∈ rng n, qq n c * qq n c) = BB n := rfl
  show ∑ c ∈ rng n, ∑ d ∈ rng n, ∑ e ∈ rng n, ∑ b ∈ rng n, ∑ a ∈ rng n,
      (iA a b * iP b c * iP c d * iA d e) = _
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl
    (fun e _ => Finset.sum_congr rfl (fun b _ => sa b c d e))))]
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl
    (fun e _ => sb c d e)))]
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => se c d))]
  rw [Finset.sum_congr rfl (fun c _ => sd c)]
  exact scc

/-! Evaluating gg -/

lemma near_sum_eq (n u : ℕ) : gg n u = (n + 1 : ℤ) - ∑ w ∈ rng n, iP w u := by
  have hsum : (∑ w ∈ rng n, (1 : ℤ)) = (n + 1 : ℤ) := by
    rw [Finset.sum_const, card_rng, nsmul_eq_mul]
    push_cast
    ring
  have h1 : gg n u + ∑ w ∈ rng n, iP w u = (n + 1 : ℤ) := by
    rw [gg]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => iA_ip_add w u) |>.trans hsum
  omega

lemma iP_sum_card (n u : ℕ) : (∑ w ∈ rng n, iP w u) = ((rng n).filter (fun w => nr w u)).card := by
  show (∑ w ∈ rng n, (if nr w u then (1 : ℤ) else 0)) = _
  exact (card_filter_cast _ _).symm

lemma filter_nr_0 (n : ℕ) (hn : 1 ≤ n) :
    (rng n).filter (fun w => nr w 0) = {0, 1} := by
  ext w
  simp only [rng, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, nr]
  omega

lemma filter_nr_n (n : ℕ) (hn : 1 ≤ n) :
    (rng n).filter (fun w => nr w n) = {n - 1, n} := by
  ext w
  simp only [rng, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, nr]
  omega

lemma filter_nr_mid (n u : ℕ) (h1 : 1 ≤ u) (h2 : u + 1 ≤ n) :
    (rng n).filter (fun w => nr w u) = {u - 1, u, u + 1} := by
  ext w
  simp only [rng, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, nr]
  omega

lemma card_triple {α : Type*} [DecidableEq α] {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [show ({a, b, c} : Finset α) = insert a (insert b ({c} : Finset α)) from rfl]
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_insert_of_notMem (by simp [h3]),
    Finset.card_singleton]

lemma iP_sum_0 (n : ℕ) (hn : 1 ≤ n) : ∑ w ∈ rng n, iP w 0 = 2 := by
  rw [iP_sum_card, filter_nr_0 n hn, Finset.card_pair (by norm_num : (0 : ℕ) ≠ 1)]
  norm_num

lemma iP_sum_n (n : ℕ) (hn : 1 ≤ n) : ∑ w ∈ rng n, iP w n = 2 := by
  rw [iP_sum_card, filter_nr_n n hn, Finset.card_pair (by omega : (n - 1 : ℕ) ≠ n)]
  norm_num

lemma iP_sum_mid (n u : ℕ) (h1 : 1 ≤ u) (h2 : u + 1 ≤ n) : ∑ w ∈ rng n, iP w u = 3 := by
  rw [iP_sum_card, filter_nr_mid n u h1 h2]
  rw [card_triple] <;> omega

lemma gg_val (n u : ℕ) (hn : 2 ≤ n) (hu : u ≤ n) :
    gg n u = if u = 0 ∨ u = n then (n : ℤ) - 1 else (n : ℤ) - 2 := by
  rcases (show u = 0 ∨ u = n ∨ (1 ≤ u ∧ u + 1 ≤ n) from by omega) with h | h | ⟨ha, hb⟩
  · subst h
    rw [near_sum_eq, iP_sum_0 n (by omega), if_pos (Or.inl rfl)]
    push_cast
    ring
  · rw [near_sum_eq]
    rw [show u = n from h]
    rw [iP_sum_n n (by omega), if_pos (Or.inr rfl)]
    push_cast
    ring
  · rw [near_sum_eq, iP_sum_mid n u ha hb]
    rw [if_neg (fun hh => by cases hh with
      | inl hh => omega | inr hh => omega)]
    push_cast
    ring

lemma card_Ico1 (n : ℕ) : (Ico 1 n).card = n - 1 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_Ico_eq_sum_range, Finset.sum_const, Finset.card_range,
    Nat.nsmul_eq_mul, Nat.mul_one]

lemma TT_val (n : ℕ) (hn : 2 ≤ n) : TT n = (n : ℤ) * (n - 1) := by
  have hs : rng n = insert 0 (insert n (Ico 1 n)) := by
    ext u
    simp only [rng, Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]
    omega
  have h01 : (0 : ℕ) ∉ insert n (Ico 1 n) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have h02 : n ∉ Ico 1 n := by simp [Finset.mem_Ico]
  rw [TT, hs, Finset.sum_insert h01, Finset.sum_insert h02]
  rw [gg_val n 0 hn (by omega), gg_val n n hn (by omega)]
  rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
  have hm : (∑ u ∈ Ico 1 n, gg n u) = ∑ u ∈ Ico 1 n, ((n : ℤ) - 2) :=
    Finset.sum_congr rfl (fun u hu => by
      have h1 : 1 ≤ u ∧ u < n := Finset.mem_Ico.mp hu
      rw [gg_val n u hn (by omega), if_neg (by omega : ¬(u = 0 ∨ u = n))])
  rw [hm, Finset.sum_const, card_Ico1, nsmul_eq_mul]
  rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 from by omega]
  ring

/-! Evaluating qq -/

lemma qq_filter (n t : ℕ) : qq n t = ∑ u ∈ (rng n).filter (fun u => nr u t), gg n u := by
  show ∑ u ∈ rng n, (if nr u t then (1 : ℤ) else 0) * gg n u = _
  have h1 : (∑ u ∈ rng n, (if nr u t then (1 : ℤ) else 0) * gg n u)
      = ∑ u ∈ rng n, if nr u t then gg n u else 0 :=
    Finset.sum_congr rfl (fun u _ => by split <;> simp)
  rw [h1, ← Finset.sum_filter]

lemma qq_0 (n : ℕ) (hn : 1 ≤ n) : qq n 0 = gg n 0 + gg n 1 := by
  rw [qq_filter, filter_nr_0 n hn]
  rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]

lemma qq_n (n : ℕ) (hn : 1 ≤ n) : qq n n = gg n (n - 1) + gg n n := by
  rw [qq_filter, filter_nr_n n hn]
  rw [Finset.sum_pair (by omega : (n - 1 : ℕ) ≠ n)]

lemma qq_1 (n : ℕ) (hn : 2 ≤ n) : qq n 1 = gg n 0 + gg n 1 + gg n 2 := by
  rw [qq_filter, filter_nr_mid n 1 (by omega) (by omega)]
  rw [show ({0, 1, 2} : Finset ℕ) = insert 0 (insert 1 ({2} : Finset ℕ)) from rfl]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

lemma qq_nm1 (n : ℕ) (hn : 2 ≤ n) : qq n (n - 1) = gg n (n - 2) + gg n (n - 1) + gg n n := by
  have hfl : (rng n).filter (fun u => nr u (n - 1)) = ({n - 2, n - 1, n} : Finset ℕ) := by
    ext u
    simp only [rng, nr, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  rw [qq_filter, hfl]
  rw [show ({n - 2, n - 1, n} : Finset ℕ) = insert (n - 2) (insert (n - 1) ({n} : Finset ℕ)) from rfl]
  rw [Finset.sum_insert (by
    by_cases hn0 : n - 1 = n <;> by_cases hn1 : n - 2 = n <;>
      simp_all [Finset.mem_singleton] <;> omega),
    Finset.sum_insert (by
      by_cases hn0 : n - 2 = n - 1 <;> simp_all [Finset.mem_singleton] <;> omega),
    Finset.sum_singleton]
  ring

lemma qq_mid (n t : ℕ) (h1 : 1 ≤ t) (h2 : t + 1 ≤ n) :
    qq n t = gg n (t - 1) + gg n t + gg n (t + 1) := by
  rw [qq_filter, filter_nr_mid n t h1 h2]
  rw [show ({t - 1, t, t + 1} : Finset ℕ) = insert (t - 1) (insert t ({t + 1} : Finset ℕ)) from rfl]
  rw [Finset.sum_insert (by simp [Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp [Finset.mem_singleton]), Finset.sum_singleton]
  ring

lemma qq_v0 (n : ℕ) (hn : 3 ≤ n) : qq n 0 = 2 * (n : ℤ) - 3 := by
  rw [qq_0 n (by omega), gg_val n 0 (by omega) (by omega), gg_val n 1 (by omega) (by omega)]
  rw [if_pos (Or.inl rfl), if_neg (by omega : ¬((1 : ℕ) = 0 ∨ 1 = n))]
  push_cast
  ring

lemma qq_vn (n : ℕ) (hn : 3 ≤ n) : qq n n = 2 * (n : ℤ) - 3 := by
  rw [qq_n n (by omega), gg_val n (n - 1) (by omega) (by omega), gg_val n n (by omega) (by omega)]
  rw [if_neg (by omega : ¬((n - 1 : ℕ) = 0 ∨ n - 1 = n)), if_pos (Or.inr rfl)]
  push_cast
  ring

lemma qq_v1 (n : ℕ) (hn : 3 ≤ n) : qq n 1 = 3 * (n : ℤ) - 5 := by
  rw [qq_1 n (by omega), gg_val n 0 (by omega) (by omega), gg_val n 1 (by omega) (by omega),
    gg_val n 2 (by omega) (by omega)]
  rw [if_pos (Or.inl rfl), if_neg (by omega : ¬((1 : ℕ) = 0 ∨ 1 = n)),
    if_neg (by omega : ¬((2 : ℕ) = 0 ∨ 2 = n))]
  push_cast
  ring

lemma qq_vnm1 (n : ℕ) (hn : 3 ≤ n) : qq n (n - 1) = 3 * (n : ℤ) - 5 := by
  rw [qq_nm1 n (by omega), gg_val n (n - 2) (by omega) (by omega),
    gg_val n (n - 1) (by omega) (by omega), gg_val n n (by omega) (by omega)]
  rw [if_neg (by omega : ¬((n - 2 : ℕ) = 0 ∨ n - 2 = n)),
    if_neg (by omega : ¬((n - 1 : ℕ) = 0 ∨ n - 1 = n)), if_pos (Or.inr rfl)]
  push_cast
  ring

lemma qq_vmid (n t : ℕ) (hn : 3 ≤ n) (h1 : 2 ≤ t) (h2 : t + 2 ≤ n) :
    qq n t = 3 * ((n : ℤ) - 2) := by
  rw [qq_mid n t (by omega) (by omega), gg_val n (t - 1) (by omega) (by omega),
    gg_val n t (by omega) (by omega), gg_val n (t + 1) (by omega) (by omega)]
  rw [if_neg (by omega : ¬((t - 1 : ℕ) = 0 ∨ t - 1 = n)),
    if_neg (by omega : ¬(t = 0 ∨ t = n)), if_neg (by omega : ¬(t + 1 = 0 ∨ t + 1 = n))]
  ring

lemma card_Ico2 (n : ℕ) : (Ico 2 (n - 1)).card = if 3 ≤ n then n - 3 else 0 := by
  by_cases h : 3 ≤ n
  · rw [if_pos h]
    have : Ico 2 (n - 1) = image (fun j => j + 2) (range (n - 3)) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_range]
      constructor
      · intro hj
        refine ⟨j - 2, by omega, ?_⟩
        omega
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [this]
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun x => x + 2) from
      fun a b h => by simpa using h)]
    rw [Finset.card_range]
  · rw [if_neg h]
    have : Ico 2 (n - 1) = ∅ := by
      rw [Finset.Ico_eq_empty_of_le]
      omega
    rw [this, Finset.card_empty]

lemma BB_val (n : ℕ) (hn : 3 ≤ n) :
    BB n = 9 * (n : ℤ) ^ 3 - 37 * (n : ℤ) ^ 2 + 60 * (n : ℤ) - 40 := by
  have hs : rng n = insert 0 (insert 1 (insert (n - 1) (insert n (Ico 2 (n - 1))))) := by
    ext u
    simp only [rng, Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]
    omega
  have hi1 : (0 : ℕ) ∉ insert 1 (insert (n - 1) (insert n (Ico 2 (n - 1)))) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hi2 : (1 : ℕ) ∉ insert (n - 1) (insert n (Ico 2 (n - 1))) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hi3 : (n - 1 : ℕ) ∉ insert n (Ico 2 (n - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hi4 : (n : ℕ) ∉ Ico 2 (n - 1) := by simp [Finset.mem_Ico]
  rw [BB, hs, Finset.sum_insert hi1, Finset.sum_insert hi2, Finset.sum_insert hi3,
    Finset.sum_insert hi4]
  have hm : (∑ t ∈ Ico 2 (n - 1), qq n t * qq n t)
      = ∑ t ∈ Ico 2 (n - 1), ((3 : ℤ) * (n - 2)) * (3 * (n - 2)) :=
    Finset.sum_congr rfl (fun t ht => by
      have h1 : (2 : ℕ) ≤ t ∧ t < n - 1 := Finset.mem_Ico.mp ht
      rw [qq_vmid n t hn h1.1 (by omega)])
  rw [hm, Finset.sum_const, card_Ico2, if_pos hn, nsmul_eq_mul]
  rw [qq_v0 n hn, qq_v1 n hn, qq_vnm1 n hn, qq_vn n hn]
  rw [show ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 from by omega]
  push_cast
  ring

/-! The counting formula -/

theorem a_int (n : ℕ) : (OMA.S_oeis_a221525.a n : ℤ) = (n + 1 : ℤ) * TT n * TT n - BB n := by
  rw [a_sub, full_val, bad_val]

theorem TT0 : TT 0 = 0 := by decide
theorem TT1 : TT 1 = 0 := by decide
theorem TT2 : TT 2 = 2 := by decide
theorem BB0 : BB 0 = 0 := by decide
theorem BB1 : BB 1 = 0 := by decide
theorem BB2 : BB 2 = 6 := by decide

theorem a0 : (OMA.S_oeis_a221525.a 0 : ℤ) = 0 := by
  rw [a_int, TT0, BB0]; norm_num
theorem a1 : (OMA.S_oeis_a221525.a 1 : ℤ) = 0 := by
  rw [a_int, TT1, BB1]; norm_num
theorem a2 : (OMA.S_oeis_a221525.a 2 : ℤ) = 6 := by
  rw [a_int, TT2, BB2]; norm_num

def PV (x : ℤ) : ℤ := x^5 - x^4 - 10 * x^3 + 38 * x^2 - 60 * x + 40

theorem a_eq_PV (n : ℕ) (hn : 3 ≤ n) : (OMA.S_oeis_a221525.a n : ℤ) = PV n := by
  rw [a_int, TT_val n (by omega), BB_val n hn]
  unfold PV
  push_cast
  ring

theorem PV_rec (x : ℤ) :
    PV x = 6 * PV (x - 1) - 15 * PV (x - 2) + 20 * PV (x - 3) - 15 * PV (x - 4) + 6 * PV (x - 5)
      - PV (x - 6) := by
  unfold PV
  ring

theorem a3 : (OMA.S_oeis_a221525.a 3 : ℤ) = 94 := by rw [a_eq_PV 3 (by omega)]; decide
theorem a4 : (OMA.S_oeis_a221525.a 4 : ℤ) = 536 := by rw [a_eq_PV 4 (by omega)]; decide
theorem a5 : (OMA.S_oeis_a221525.a 5 : ℤ) = 1940 := by rw [a_eq_PV 5 (by omega)]; decide
theorem a6 : (OMA.S_oeis_a221525.a 6 : ℤ) = 5368 := by rw [a_eq_PV 6 (by omega)]; decide
theorem a7 : (OMA.S_oeis_a221525.a 7 : ℤ) = 12458 := by rw [a_eq_PV 7 (by omega)]; decide
theorem a8 : (OMA.S_oeis_a221525.a 8 : ℤ) = 25544 := by rw [a_eq_PV 8 (by omega)]; decide

theorem recurrence : ∀ n : ℕ, 8 < n → (OMA.S_oeis_a221525.a n : ℤ)
    = 6 * OMA.S_oeis_a221525.a (n - 1) - 15 * OMA.S_oeis_a221525.a (n - 2)
      + 20 * OMA.S_oeis_a221525.a (n - 3) - 15 * OMA.S_oeis_a221525.a (n - 4)
      + 6 * OMA.S_oeis_a221525.a (n - 5) - OMA.S_oeis_a221525.a (n - 6) := by
  intro n hn
  have h3 : 3 ≤ n := by omega
  have h : ∀ k : ℕ, k ≤ 6 → ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by
    intro k hk
    omega
  rw [a_eq_PV n h3, a_eq_PV (n - 1) (by omega), a_eq_PV (n - 2) (by omega),
    a_eq_PV (n - 3) (by omega), a_eq_PV (n - 4) (by omega), a_eq_PV (n - 5) (by omega),
    a_eq_PV (n - 6) (by omega)]
  rw [h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
    h 6 (by omega)]
  exact PV_rec (n : ℤ)

/-! The generating function -/

open PowerSeries

noncomputable def cv : ℕ → ℤ := fun j => if j = 0 then (0 : ℤ) else OMA.S_oeis_a221525.a j
noncomputable def cc : PowerSeries ℤ := mk cv

lemma cc_coeff (j : ℕ) : cc.coeff j = cv j := PowerSeries.coeff_mk j cv

abbrev bcv (k : ℕ) : ℤ :=
  if k = 0 then 1 else if k = 1 then -6 else if k = 2 then 15 else if k = 3 then -20
  else if k = 4 then 15 else if k = 5 then -6 else if k = 6 then 1 else 0

lemma bcv_zero (k : ℕ) (hk : 7 ≤ k) : bcv k = 0 := by
  simp only [bcv]
  rw [if_neg (by omega : ¬(k = 0)), if_neg (by omega : ¬(k = 1)), if_neg (by omega : ¬(k = 2)),
    if_neg (by omega : ¬(k = 3)), if_neg (by omega : ¬(k = 4)), if_neg (by omega : ¬(k = 5)),
    if_neg (by omega : ¬(k = 6))]

lemma bc_eq (k : ℕ) : ((1 - X : PowerSeries ℤ)^6).coeff k = bcv k := by
  rw [show (1 - X : PowerSeries ℤ)^6 =
      1 - 6*X + 15*X^2 - 20*X^3 + 15*X^4 - 6*X^5 + X^6 by ring]
  show ((C (1:ℤ) - C (6:ℤ) * X + C (15:ℤ) * X^2 - C (20:ℤ) * X^3 + C (15:ℤ) * X^4
    - C (6:ℤ) * X^5 + X^6 : PowerSeries ℤ)).coeff k = bcv k
  simp only [map_add, map_sub, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow, sub_zero, add_zero,
    zero_add, neg_zero, one_mul, mul_neg]
  rcases (show k ≤ 6 ∨ 7 ≤ k from by omega) with hk | hk
  · interval_cases k <;> rfl
  · rw [show bcv k = 0 from bcv_zero k hk]
    have e0 : ¬(k = 0) := by omega
    have e1 : ¬(k = 1) := by omega
    have e2 : ¬(k = 2) := by omega
    have e3 : ¬(k = 3) := by omega
    have e4 : ¬(k = 4) := by omega
    have e5 : ¬(k = 5) := by omega
    have e6 : ¬(k = 6) := by omega
    simp only [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6]
    norm_num

abbrev tcv (m : ℕ) : ℤ :=
  if m = 2 then 6 else if m = 3 then 58 else if m = 4 then 62 else if m = 5 then 14
  else if m = 6 then -22 else if m = 7 then 4 else if m = 8 then -2 else 0

lemma tcv_zero (m : ℕ) (hm : 9 ≤ m) : tcv m = 0 := by
  simp only [tcv]
  rw [if_neg (by omega : ¬(m = 2)), if_neg (by omega : ¬(m = 3)), if_neg (by omega : ¬(m = 4)),
    if_neg (by omega : ¬(m = 5)), if_neg (by omega : ¬(m = 6)), if_neg (by omega : ¬(m = 7)),
    if_neg (by omega : ¬(m = 8))]

lemma coeff_prod (m : ℕ) :
    (cc * (1 - X : PowerSeries ℤ)^6).coeff m
      = ∑ k ∈ Finset.range (Nat.min m 6 + 1), cv (m - k) * bcv k := by
  classical
  have h2 : (HasAntidiagonal.antidiagonal m).sum
      (fun p => cc.coeff p.1 * ((1 - X : PowerSeries ℤ)^6).coeff p.2)
      = (HasAntidiagonal.antidiagonal m).sum
        (fun p => if p.2 ≤ 6 then cc.coeff p.1 * ((1 - X : PowerSeries ℤ)^6).coeff p.2 else 0) := by
    refine Finset.sum_congr rfl (fun p hp => by
      by_cases h : p.2 ≤ 6
      · rw [if_pos h]
      · rw [if_neg h, bc_eq, bcv_zero] <;> omega)
  have hfil : (HasAntidiagonal.antidiagonal m).filter (fun p => p.2 ≤ 6)
      = (Finset.range (Nat.min m 6 + 1)).image (fun k => (m - k, k)) := by
    apply Finset.ext
    intro p
    constructor
    · intro h
      have hp := (Finset.mem_filter.mp h).1
      have h6 : p.2 ≤ 6 := (Finset.mem_filter.mp h).2
      have hsum : p.1 + p.2 = m := HasAntidiagonal.mem_antidiagonal.mp hp
      have h6' : p.2 ≤ 6 := h6
      refine Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩
      · rw [Finset.mem_range]
        refine Nat.lt_of_le_of_lt ?_ (Nat.lt_succ_self _)
        exact le_min (by omega : p.2 ≤ m) h6
      · have h4 : m - p.2 = p.1 := by omega
        exact (congrArg (fun x => (x, p.2)) h4).trans (Prod.eta p)
    · intro h
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
      have h1 : k = p.2 := congrArg Prod.snd he
      have h2 : m - k = p.1 := congrArg Prod.fst he
      have h3 : k < Nat.min m 6 + 1 := Finset.mem_range.mp hk
      have hle : k ≤ m := Nat.le_trans (Nat.le_of_lt_succ h3) (Nat.min_le_left m 6)
      have h6k : k ≤ 6 := Nat.le_trans (Nat.le_of_lt_succ h3) (Nat.min_le_right m 6)
      have hsub : m - k + k = m := Nat.sub_add_cancel hle
      have hsum : p.1 + p.2 = m := by omega
      refine Finset.mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr hsum, ?_⟩
      exact show p.2 ≤ 6 from by omega
  rw [coeff_mul, h2, ← Finset.sum_filter, hfil,
    Finset.sum_image (fun k _ j _ hh => congrArg Prod.snd hh)]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  show cc.coeff (m - k) * ((1 - X : PowerSeries ℤ)^6).coeff k = cv (m - k) * bcv k
  rw [cc_coeff, bc_eq]

def cvw : ℕ → ℤ := fun j =>
  if j = 0 then 0 else if j = 1 then 0 else if j = 2 then 6 else if j = 3 then 94
  else if j = 4 then 536 else if j = 5 then 1940 else if j = 6 then 5368
  else if j = 7 then 12458 else 25544

lemma cv_eq_cvw (j : ℕ) (hj : j ≤ 8) : cv j = cvw j := by
  interval_cases j
  · rfl
  · simp only [cv, reduceIte, a1]; rfl
  · simp only [cv, reduceIte, a2]; rfl
  · simp only [cv, reduceIte, a3]; rfl
  · simp only [cv, reduceIte, a4]; rfl
  · simp only [cv, reduceIte, a5]; rfl
  · simp only [cv, reduceIte, a6]; rfl
  · simp only [cv, reduceIte, a7]; rfl
  · simp only [cv, reduceIte, a8]; rfl

lemma cvw_sum (m : ℕ) (hm : m ≤ 8) :
    (∑ k ∈ Finset.range (Nat.min m 6 + 1), cv (m - k) * bcv k)
      = ∑ k ∈ Finset.range (Nat.min m 6 + 1), cvw (m - k) * bcv k := by
  classical
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [cv_eq_cvw (m - k) (by
    have h1 : k ≤ Nat.min m 6 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    omega)]

theorem gfun_coeff (m : ℕ) : (cc * (1 - X : PowerSeries ℤ)^6).coeff m = tcv m := by
  classical
  rw [coeff_prod]
  rcases (show m ≤ 8 ∨ 9 ≤ m from by omega) with hm | hm
  · interval_cases m
    all_goals
      rw [cvw_sum _ (by omega)]
      decide
  · have hmin : Nat.min m 6 = 6 := Nat.min_eq_right (by omega)
    rw [hmin, tcv_zero m hm]
    have hsum : (∑ k ∈ Finset.range 7, cv (m - k) * bcv k)
        = ∑ k ∈ Finset.range 7, PV ((m : ℤ) - k) * bcv k :=
      Finset.sum_congr rfl (fun k hk => by
        have hk6 : k ≤ 6 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have h3 : 3 ≤ m - k := by omega
        have hcv : cv (m - k) = OMA.S_oeis_a221525.a (m - k) := by
          simp only [cv]
          rw [if_neg (by omega : ¬(m - k = 0))]
        have hc : (OMA.S_oeis_a221525.a (m - k) : ℤ) = PV ((m : ℤ) - k) := by
          rw [a_eq_PV (m - k) h3]
          exact congrArg PV (by omega)
        rw [hcv, hc])
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, bcv, PV]
    norm_num
    ring

lemma coeff_rhs (m : ℕ) :
    (2 * X ^ 2 * (3 + 29 * X + 31 * X ^ 2 + 7 * X ^ 3 - 11 * X ^ 4 + 2 * X ^ 5 - X ^ 6)
      : PowerSeries ℤ).coeff m = tcv m := by
  classical
  have hR : (2 * X ^ 2 * (3 + 29 * X + 31 * X ^ 2 + 7 * X ^ 3 - 11 * X ^ 4 + 2 * X ^ 5 - X ^ 6)
      : PowerSeries ℤ)
      = C (6:ℤ) * X^2 + C (58:ℤ) * X^3 + C (62:ℤ) * X^4 + C (14:ℤ) * X^5 - C (22:ℤ) * X^6
        + C (4:ℤ) * X^7 - C (2:ℤ) * X^8 := by
    exact (by ring : (2 * X ^ 2 * (3 + 29 * X + 31 * X ^ 2 + 7 * X ^ 3 - 11 * X ^ 4
        + 2 * X ^ 5 - X ^ 6) : PowerSeries ℤ)
      = 6 * X^2 + 58 * X^3 + 62 * X^4 + 14 * X^5 - 22 * X^6 + 4 * X^7 - 2 * X^8)
  rw [hR]
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  rcases (show m ≤ 8 ∨ 9 ≤ m from by omega) with hm | hm
  · interval_cases m <;> rfl
  · have h2 : ¬(m = 2) := by omega
    have h3 : ¬(m = 3) := by omega
    have h4 : ¬(m = 4) := by omega
    have h5 : ¬(m = 5) := by omega
    have h6 : ¬(m = 6) := by omega
    have h7 : ¬(m = 7) := by omega
    have h8 : ¬(m = 8) := by omega
    simp only [h2, h3, h4, h5, h6, h7, h8, tcv, reduceIte]
    simp

theorem gfun :
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a221525.a n)) * (1 - X)^6
      = 2 * X ^ 2 * (3 + 29 * X + 31 * X ^ 2 + 7 * X ^ 3 - 11 * X ^ 4 + 2 * X ^ 5 - X ^ 6) := by
  classical
  have h1 : cc * (1 - X)^6 = PowerSeries.mk tcv := by
    apply PowerSeries.ext
    intro m
    rw [gfun_coeff, PowerSeries.coeff_mk]
  have h2 : (2 * X ^ 2 * (3 + 29 * X + 31 * X ^ 2 + 7 * X ^ 3 - 11 * X ^ 4 + 2 * X ^ 5 - X ^ 6)
      : PowerSeries ℤ) = PowerSeries.mk tcv := by
    apply PowerSeries.ext
    intro m
    rw [coeff_rhs, PowerSeries.coeff_mk]
  show cc * (1 - X)^6 = _
  rw [h1, ← h2]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a221525.main := by
  exact ⟨OMA.Aux.gfun, OMA.Aux.recurrence⟩
```
