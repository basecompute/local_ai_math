# 077 · A184679: Number of (n+1) X 3 binary arrays with every 2 X 2 subblock singular.

- **Problem id:** `oeis-a184679` · **Tier:** hard · **Source:** OEIS conjectures — https://oeis.org/A184679
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a184679 (open at launch; first solved there 2026-11-28; reference proof 229 lines)
- **Exactly what the model saw:** [`problems/hard/077-oeis-a184679/`](../../../problems/hard/077-oeis-a184679/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

Conjectures from Colin Barker, Apr 14 2018: G.f.: 4*x*(7 - 3*x - 24*x^2) / ((1 - 2*x)*(1 - 3*x - 6*x^2)). a(n) = 2^(-2-n)*(11*2^(1+2*n) - 3*(3-sqrt(33))^n*(-55+7*sqrt(33)) + 3*(3+sqrt(33))^n*(55+7*sqrt(33))) / 11.

## Lean target

`OMA.S_oeis_a184679.main` in `OMAStatements.S_oeis_a184679`:

```lean
theorem main :
    (∀ n > 3, (a n : ℤ) = 5 * a (n - 1) - 12 * a (n - 3)) ∧
    (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * ((1 - 2 * X) * (1 - 3 * X - 6 * X ^ 2)) =
      4 * (7 - 3 * X - 24 * X ^ 2)) ∧
    (∀ n ≥ 1, (a n : ℝ) = (2 : ℝ) ^ (-2 - (n : ℤ)) * (11 * 2 ^ (1 + 2 * n) -
      3 * (3 - √33) ^ n * (-55 + 7 * √33) + 3 * (3 + √33) ^ n * (55 + 7 * √33)) / 11)
```

## Outcome

**Solved** on attempt 1 of 3 (352,594 output tokens, proof).

Totals over all attempts: 1 attempt(s), 352,594 output tokens, 40,172,016 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 352,594 | 500,382 | 40,172,016 | 161 | 163 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a184679
import Mathlib

namespace OMA.Aux
open List Finset

/-! ### Rows and the compatibility relation -/

abbrev S : Type := Fin 3 → Fin 2

def R (r s : S) : Prop :=
  ∀ j : Fin 2, (r (Fin.castSucc j) : ℤ) * s j.succ - (r j.succ : ℤ) * s (Fin.castSucc j) = 0

instance : DecidableRel R :=
  fun r s => inferInstanceAs (Decidable (∀ j : Fin 2,
    (r (Fin.castSucc j) : ℤ) * s j.succ - (r j.succ : ℤ) * s (Fin.castSucc j) = 0))

theorem R_char_pair : ∀ p : S × S, R p.1 p.2 ↔
    ((p.1 0).val * (p.2 1).val = (p.1 1).val * (p.2 0).val ∧
     (p.1 1).val * (p.2 2).val = (p.1 2).val * (p.2 1).val) := by decide

theorem R_char (r s : S) : R r s ↔
    (r 0).val * (s 1).val = (r 1).val * (s 0).val ∧
    (r 1).val * (s 2).val = (r 2).val * (s 1).val :=
  R_char_pair (r, s)

/-! ### Coding the eight rows by `Fin 8` -/

def A : Fin 8 → Fin 8 → ℕ :=
  ![![1,1,1,1,1,1,1,1],
    ![1,1,0,0,1,1,0,0],
    ![1,0,1,0,0,0,0,0],
    ![1,0,0,1,0,0,0,0],
    ![1,1,0,0,1,1,0,0],
    ![1,1,0,0,1,1,0,0],
    ![1,0,0,0,0,0,1,0],
    ![1,0,0,0,0,0,0,1]]

def code (r : S) : Fin 8 :=
  ⟨(r 0).val * 4 + (r 1).val * 2 + (r 2).val, by
    have h0 : (r 0).val < 2 := (r 0).isLt
    have h1 : (r 1).val < 2 := (r 1).isLt
    have h2 : (r 2).val < 2 := (r 2).isLt
    omega⟩

def rowOf (i : Fin 8) : S :=
  fun j => ⟨(i.val >>> (2 - j.val)) % 2, Nat.mod_lt _ (by
    have h : i.val < 8 := i.isLt
    omega)⟩

theorem code_rowOf : ∀ i : Fin 8, code (rowOf i) = i := by decide
theorem rowOf_code : ∀ r : S, rowOf (code r) = r := by decide

@[simp] lemma rowOf_val_zero (i : Fin 8) : (rowOf i 0).val = (i.val >>> 2) % 2 := rfl
@[simp] lemma rowOf_val_one (i : Fin 8) : (rowOf i 1).val = (i.val >>> 1) % 2 := rfl
@[simp] lemma rowOf_val_two (i : Fin 8) : (rowOf i 2).val = i.val % 2 := rfl

theorem A_iff_R (i j : Fin 8) : A i j = 1 ↔ R (rowOf i) (rowOf j) := by
  have h : ∀ p : Fin 8 × Fin 8, A p.1 p.2 = 1 ↔
      ((p.1.val >>> 2) % 2 * ((p.2.val >>> 1) % 2) = (p.1.val >>> 1) % 2 * ((p.2.val >>> 2) % 2) ∧
       (p.1.val >>> 1) % 2 * (p.2.val % 2) = p.1.val % 2 * ((p.2.val >>> 1) % 2)) := by decide
  rw [R_char]
  simp only [rowOf_val_zero, rowOf_val_one, rowOf_val_two]
  exact h (i, j)

abbrev RA (i j : Fin 8) : Prop := A i j = 1

theorem RA_code (r s : S) : RA (code r) (code s) ↔ R r s := by
  show A (code r) (code s) = 1 ↔ R r s
  have h := A_iff_R (code r) (code s)
  rw [rowOf_code, rowOf_code] at h
  exact h

theorem chain_transportS (l : List S) : l.IsChain R ↔ (l.map code).IsChain RA := by
  rw [List.isChain_map]
  exact (List.IsChain.iff (fun i j => RA_code i j)).symm

theorem chain_transportA (l : List (Fin 8)) : l.IsChain RA ↔ (l.map rowOf).IsChain R := by
  rw [List.isChain_map]
  exact (List.IsChain.iff (fun i j => (A_iff_R i j).symm)).symm



/-! ### Counting chains -/

instance : DecidableRel RA := fun i j => instDecidableEqNat (A i j) 1

/-- `cnt n s` is the number of admissible arrays with `n + 1` rows whose first row is `s`. -/
def cnt : ℕ → Fin 8 → ℕ
  | 0, _ => 1
  | n + 1, s => ∑ t : Fin 8, A s t * cnt n t

def step (φ : Fin 8 → ℕ) (s : Fin 8) : ℕ := ∑ t : Fin 8, A s t * φ t

lemma cnt_succ (n : ℕ) (s : Fin 8) : cnt (n + 1) s = step (cnt n) s := rfl

/-- admissible arrays with `n + 1` rows -/
def VS (n : ℕ) : Type := {l : List (Fin 8) // l.length = n + 1 ∧ l.IsChain RA}

/-- admissible tails of length `n` which may be preceded by the row `s` -/
def PS (n : ℕ) (s : Fin 8) : Type := {l : List (Fin 8) // l.length = n ∧ (s :: l).IsChain RA}

def W (n : ℕ) : ℕ := ∑ s : Fin 8, cnt n s

private lemma map_rowOf_code (l : List S) : (l.map code).map rowOf = l := by
  induction l with
  | nil => rfl
  | cons a l' ih => rw [List.map_cons, List.map_cons, rowOf_code, ih]

private lemma map_code_rowOf (l : List (Fin 8)) : (l.map rowOf).map code = l := by
  induction l with
  | nil => rfl
  | cons a l' ih => rw [List.map_cons, List.map_cons, code_rowOf, ih]

private def eVSv (n : ℕ) : VS n ≃ {v : List.Vector (Fin 8) (n + 1) // v.1.IsChain RA} :=
  ⟨fun l => ⟨⟨l.1, l.2.1⟩, l.2.2⟩, fun v => ⟨v.1.1, v.1.2, v.2⟩,
    fun l => Subtype.ext rfl, fun v => Subtype.ext (Subtype.ext rfl)⟩

private def ePSv (n : ℕ) (s : Fin 8) :
    PS n s ≃ {v : List.Vector (Fin 8) n // (s :: v.1).IsChain RA} :=
  ⟨fun l => ⟨⟨l.1, l.2.1⟩, l.2.2⟩, fun v => ⟨v.1.1, v.1.2, v.2⟩,
    fun l => Subtype.ext rfl, fun v => Subtype.ext (Subtype.ext rfl)⟩

instance psFintype (n : ℕ) (s : Fin 8) : Fintype (PS n s) :=
  Fintype.ofEquiv _ (ePSv n s).symm

instance vsFintype (n : ℕ) : Fintype (VS n) :=
  Fintype.ofEquiv _ (eVSv n).symm

private lemma cons_head!_tail (l : List (Fin 8)) (h : l ≠ []) : l.head! :: l.tail = l := by
  cases l with
  | nil => exact absurd h (by simp)
  | cons a l' => rfl

private lemma ne_nil_of_len (l : List (Fin 8)) (h : l.length = n + 1) : l ≠ [] := by
  intro h2
  rw [h2, List.length_nil] at h
  exact absurd h (by omega)

lemma A_zero_one : ∀ p : Fin 8 × Fin 8, A p.1 p.2 = 0 ∨ A p.1 p.2 = 1 := by decide

lemma card_if_const (α : Type*) [Fintype α] (p : Prop) [Decidable p] :
    Fintype.card {x : α // p} = if p then Fintype.card α else 0 := by
  by_cases hp : p
  · rw [if_pos hp]
    refine Fintype.card_congr ⟨fun x => x.val, fun x => ⟨x, hp⟩, fun x => by cases x; rfl,
      fun _ => rfl⟩
  · rw [if_neg hp]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx⟩ => hp hx⟩

private lemma propsPS (s : Fin 8) (l : List (Fin 8)) (h : l.length = n + 1)
    (hl : (s :: l).IsChain RA) :
    l.tail.length = n ∧ (l.head! :: l.tail).IsChain RA ∧ RA s l.head! := by
  have e : l = l.head! :: l.tail := (cons_head!_tail l (ne_nil_of_len l h)).symm
  have h1 := (List.isChain_cons_cons (R := RA)).mp (e ▸ hl)
  refine ⟨?_, h1.2, h1.1⟩
  have h3 := @List.length_cons (Fin 8) l.head! l.tail
  rw [← e] at h3
  rw [h] at h3
  omega

private lemma propsVS (l : List (Fin 8)) (h : l.length = n + 1) (hl : l.IsChain RA) :
    l.tail.length = n ∧ (l.head! :: l.tail).IsChain RA := by
  have e : l = l.head! :: l.tail := (cons_head!_tail l (ne_nil_of_len l h)).symm
  refine ⟨?_, e ▸ hl⟩
  have h3 := @List.length_cons (Fin 8) l.head! l.tail
  rw [← e] at h3
  rw [h] at h3
  omega

private def fPS (n : ℕ) (s : Fin 8) : PS (n + 1) s → Σ t : Fin 8, {l : PS n t // RA s t} :=
  fun l =>
    have h := propsPS s l.1 l.2.1 l.2.2
    ⟨l.1.head!, ⟨⟨l.1.tail, h.1, h.2.1⟩, h.2.2⟩⟩

private lemma gPS_len (n : ℕ) (s : Fin 8) (y : Σ t : Fin 8, {l : PS n t // RA s t}) :
    (y.1 :: y.2.1.1).length = n + 1 := by
  rw [List.length_cons, y.2.1.2.1]

private def gPS (n : ℕ) (s : Fin 8) : (Σ t : Fin 8, {l : PS n t // RA s t}) → PS (n + 1) s :=
  fun y => ⟨y.1 :: y.2.1.1, gPS_len n s y,
    (List.isChain_cons_cons (R := RA)).mpr ⟨y.2.2, y.2.1.2.2⟩⟩

private lemma gPS_fPS (n : ℕ) (s : Fin 8) (x : PS (n + 1) s) : gPS n s (fPS n s x) = x :=
  Subtype.ext (cons_head!_tail x.1 (ne_nil_of_len x.1 x.2.1))

private lemma fPS_gPS (n : ℕ) (s : Fin 8) (y : Σ t : Fin 8, {l : PS n t // RA s t}) :
    fPS n s (gPS n s y) = y := by
  cases y with
  | mk t x =>
    cases x with
    | mk l hl => rfl

private lemma card_PS_succ (n : ℕ) (s : Fin 8) :
    Fintype.card (PS (n + 1) s) = ∑ t : Fin 8, Fintype.card {l : PS n t // RA s t} := by
  have e : PS (n + 1) s ≃ Σ t : Fin 8, {l : PS n t // RA s t} :=
    ⟨fPS n s, gPS n s, gPS_fPS n s, fPS_gPS n s⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]

lemma card_PS_zero (s : Fin 8) : Fintype.card (PS 0 s) = 1 := by
  have h : Fintype.card (PS 0 s) =
      Fintype.card {v : List.Vector (Fin 8) 0 // (s :: v.1).IsChain RA} :=
    Fintype.card_congr (ePSv 0 s)
  have h1 : Fintype.card {v : List.Vector (Fin 8) 0 // (s :: v.1).IsChain RA} = 1 := by
    refine Fintype.card_eq_one_iff.mpr
      ⟨(⟨⟨[], List.length_nil⟩, List.isChain_singleton s⟩ :
        {v : List.Vector (Fin 8) 0 // (s :: v.1).IsChain RA}), ?_⟩
    intro y
    refine Subtype.ext (Subtype.ext (List.eq_nil_of_length_eq_zero y.1.2))
  rw [h, h1]

lemma card_PS : ∀ n : ℕ, ∀ s : Fin 8, Fintype.card (PS n s) = cnt n s := by
  intro n
  induction n with
  | zero => intro s; rw [card_PS_zero]; rfl
  | succ n ih =>
    intro s
    rw [card_PS_succ]
    have h1 : ∀ t : Fin 8,
        Fintype.card {l : PS n t // RA s t} = if A s t = 1 then cnt n t else 0 := by
      intro t
      rw [card_if_const, ih t]
    have h2 : ∀ t : Fin 8, (if A s t = 1 then cnt n t else 0 : ℕ) = A s t * cnt n t := by
      intro t
      have hz := A_zero_one (s, t)
      cases hz with
      | inl hz =>
        have hne : ¬(A s t = 1) := fun hh => absurd (hz.symm.trans hh) (by decide)
        rw [if_neg hne, hz, zero_mul]
      | inr hz => rw [if_pos hz, hz, one_mul]
    rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_congr rfl (fun t _ => h2 t)]
    rfl

private def fVS (n : ℕ) : VS n → Σ s : Fin 8, PS n s :=
  fun l =>
    have h := propsVS l.1 l.2.1 l.2.2
    ⟨l.1.head!, ⟨l.1.tail, h.1, h.2⟩⟩

private lemma gVS_len (n : ℕ) (y : Σ s : Fin 8, PS n s) : (y.1 :: y.2.1).length = n + 1 := by
  rw [List.length_cons, y.2.2.1]

private def gVS (n : ℕ) : (Σ s : Fin 8, PS n s) → VS n :=
  fun y => ⟨y.1 :: y.2.1, gVS_len n y, y.2.2.2⟩

private lemma gVS_fVS (n : ℕ) (x : VS n) : gVS n (fVS n x) = x :=
  Subtype.ext (cons_head!_tail x.1 (ne_nil_of_len x.1 x.2.1))

private lemma fVS_gVS (n : ℕ) (y : Σ s : Fin 8, PS n s) : fVS n (gVS n y) = y := by
  cases y with
  | mk t x =>
    cases x with
    | mk l hl => rfl

lemma card_VS (n : ℕ) : Fintype.card (VS n) = W n := by
  have e : VS n ≃ Σ s : Fin 8, PS n s := ⟨fVS n, gVS n, gVS_fVS n, fVS_gVS n⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [W, card_PS]

theorem a_eq_card_VS (n : ℕ) : OMA.S_oeis_a184679.a n = Fintype.card (VS n) := by
  have key : OMA.S_oeis_a184679.a n =
      Nat.card {l : List S // l.length = n + 1 ∧ OMA.S_oeis_a184679.IsSolution l} := rfl
  have h1 : Nat.card {l : List S // l.length = n + 1 ∧ OMA.S_oeis_a184679.IsSolution l} =
      Nat.card {l : List (Fin 8) // l.length = n + 1 ∧ l.IsChain RA} := by
    refine Nat.card_congr ⟨fun l => ⟨l.1.map code, by
      rw [List.length_map, l.2.1], (chain_transportS l.1).mp l.2.2⟩,
      fun l => ⟨l.1.map rowOf, by rw [List.length_map, l.2.1], (chain_transportA l.1).mp l.2.2⟩,
      fun l => Subtype.ext (map_rowOf_code l.val),
      fun l => Subtype.ext (map_code_rowOf l.val)⟩
  have h2 : Nat.card {l : List (Fin 8) // l.length = n + 1 ∧ l.IsChain RA} =
      Fintype.card (VS n) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun l => ⟨l.1, l.2.1, l.2.2⟩, fun l => ⟨l.1, l.2.1, l.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [key, h1, h2]

theorem a_eq_W (n : ℕ) : OMA.S_oeis_a184679.a n = W n := by
  rw [a_eq_card_VS, card_VS]


/-! ### The recurrence relation -/

def fT : Fin 8 → ℕ := ![8, 4, 2, 2, 4, 4, 2, 2]
def gT : Fin 8 → ℕ := ![28, 20, 10, 10, 20, 20, 10, 10]
def kT : Fin 8 → ℕ := ![128, 88, 38, 38, 88, 88, 38, 38]

lemma fT_sum : ∑ i : Fin 8, fT i = 28 := by decide
lemma gT_sum : ∑ i : Fin 8, gT i = 128 := by decide
lemma kT_sum : ∑ i : Fin 8, kT i = 544 := by decide

lemma A_symm : ∀ p : Fin 8 × Fin 8, A p.1 p.2 = A p.2 p.1 := by decide

lemma fT_def : ∀ i : Fin 8, fT i = ∑ j : Fin 8, A i j := by decide
lemma gT_def : ∀ i : Fin 8, gT i = ∑ j : Fin 8, A i j * fT j := by decide
lemma kT_def : ∀ i : Fin 8, kT i = ∑ j : Fin 8, A i j * gT j := by decide
lemma kT_add : ∀ i : Fin 8, kT i + 12 = 5 * gT i := by decide

lemma step_adj (φ ψ : Fin 8 → ℕ) :
    ∑ s : Fin 8, step φ s * ψ s = ∑ q : Fin 8, φ q * ∑ t : Fin 8, A q t * ψ t := by
  calc ∑ s : Fin 8, step φ s * ψ s
      = ∑ s : Fin 8, ∑ t : Fin 8, A s t * φ t * ψ s :=
        Finset.sum_congr rfl (fun s _ =>
          Finset.sum_mul Finset.univ (fun t => A s t * φ t) (ψ s))
    _ = ∑ t : Fin 8, ∑ s : Fin 8, A s t * (φ t * ψ s) := by
        rw [(Finset.sum_congr rfl (fun s _ =>
              Finset.sum_congr rfl (fun t _ => mul_assoc (A s t) (φ t) (ψ s))))]
        exact Finset.sum_comm
    _ = ∑ t : Fin 8, φ t * ∑ s : Fin 8, A s t * ψ s := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [(Finset.sum_congr rfl (fun s _ =>
              (mul_left_comm (φ t) (A s t) (ψ s)).symm)),
          (Finset.mul_sum (Finset.univ : Finset (Fin 8)) (fun s => A s t * ψ s) (φ t)).symm]
    _ = ∑ q : Fin 8, φ q * ∑ t : Fin 8, A q t * ψ t :=
        Finset.sum_congr rfl (fun q _ =>
          congrArg (fun x => φ q * x)
            (Finset.sum_congr rfl (fun s _ => congrArg (· * ψ s) (A_symm (s, q)))))

theorem sum_step (φ : Fin 8 → ℕ) : ∑ s : Fin 8, step φ s = ∑ q : Fin 8, φ q * fT q := by
  have h := step_adj φ (fun _ => 1)
  have h2 : (∑ s : Fin 8, step φ s * 1) = ∑ s : Fin 8, step φ s :=
    Finset.sum_congr rfl (fun s _ => mul_one _)
  have h3 : ∀ q : Fin 8, (∑ t : Fin 8, A q t * (1 : ℕ)) = fT q := by
    intro q
    rw [fT_def]
    exact Finset.sum_congr rfl (fun t _ => mul_one (A q t))
  rw [← h2, h]
  exact Finset.sum_congr rfl (fun q _ => congrArg (fun x => φ q * x) (h3 q))

theorem sum_step2 (φ : Fin 8 → ℕ) :
    ∑ s : Fin 8, step (step φ) s = ∑ q : Fin 8, φ q * gT q := by
  rw [sum_step (step φ), step_adj φ fT]
  exact Finset.sum_congr rfl (fun q _ => congrArg (fun x => φ q * x) (gT_def q).symm)

theorem sum_step3 (φ : Fin 8 → ℕ) :
    ∑ s : Fin 8, step (step (step φ)) s = ∑ q : Fin 8, φ q * kT q := by
  rw [sum_step (step (step φ)), step_adj (step φ) fT,
    Finset.sum_congr rfl (fun q _ => congrArg (fun x => step φ q * x) (gT_def q).symm),
    step_adj φ gT]
  exact Finset.sum_congr rfl (fun q _ => congrArg (fun x => φ q * x) (kT_def q).symm)

private lemma cnt_zero : ∀ q : Fin 8, cnt 0 q = 1 := fun _ => rfl

private lemma cnt_succ_f (n : ℕ) : cnt (n + 1) = step (cnt n) := funext (cnt_succ n)

private lemma cnt3f (n : ℕ) : cnt (n + 3) = step (step (step (cnt n))) := by
  rw [show cnt (n + 3) = cnt ((n + 2) + 1) from rfl, cnt_succ_f (n + 2)]
  rw [show cnt (n + 2) = cnt ((n + 1) + 1) from rfl, cnt_succ_f (n + 1)]
  exact congrArg (fun f => step (step f)) (cnt_succ_f n)

private lemma cnt2f (n : ℕ) : cnt (n + 2) = step (step (cnt n)) := by
  rw [show cnt (n + 2) = cnt ((n + 1) + 1) from rfl, cnt_succ_f (n + 1)]
  exact congrArg step (cnt_succ_f n)

private lemma cnt1f : cnt 1 = step (cnt 0) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl]
  exact cnt_succ_f 0

private lemma cnt20f : cnt 2 = step (step (cnt 0)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, cnt_succ_f 1]
  exact congrArg step cnt1f

private lemma cnt30f : cnt 3 = step (step (step (cnt 0))) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, cnt_succ_f 2]
  exact congrArg (fun f => step (step f)) cnt1f

theorem W_rec (n : ℕ) : W (n + 3) + 12 * W n = 5 * W (n + 2) := by
  show ∑ s, cnt (n + 3) s + 12 * ∑ s, cnt n s = 5 * ∑ s, cnt (n + 2) s
  rw [cnt3f n, cnt2f n, sum_step3 (cnt n), sum_step2 (cnt n)]
  have h5 : 12 * ∑ q : Fin 8, cnt n q = ∑ q : Fin 8, cnt n q * 12 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => mul_comm 12 (cnt n q))
  rw [h5, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hq := kT_add q
  calc cnt n q * kT q + cnt n q * 12 = cnt n q * (kT q + 12) := (mul_add _ _ _).symm
    _ = cnt n q * (5 * gT q) := by rw [hq]
    _ = 5 * (cnt n q * gT q) := by ring

theorem W1 : W 1 = 28 := by
  show ∑ s, cnt 1 s = 28
  rw [cnt1f, sum_step]
  rw [Finset.sum_congr rfl (fun q _ => by rw [cnt_zero, one_mul])]
  exact fT_sum

theorem W2 : W 2 = 128 := by
  show ∑ s, cnt 2 s = 128
  rw [cnt20f, sum_step2]
  rw [Finset.sum_congr rfl (fun q _ => by rw [cnt_zero, one_mul])]
  exact gT_sum

theorem W3 : W 3 = 544 := by
  show ∑ s, cnt 3 s = 544
  rw [cnt30f, sum_step3]
  rw [Finset.sum_congr rfl (fun q _ => by rw [cnt_zero, one_mul])]
  exact kT_sum

lemma a1 : OMA.S_oeis_a184679.a 1 = 28 := by rw [a_eq_W, W1]
lemma a2 : OMA.S_oeis_a184679.a 2 = 128 := by rw [a_eq_W, W2]
lemma a3 : OMA.S_oeis_a184679.a 3 = 544 := by rw [a_eq_W, W3]

theorem part1 :
    ∀ n > 3, (OMA.S_oeis_a184679.a n : ℤ) = 5 * OMA.S_oeis_a184679.a (n - 1) -
      12 * OMA.S_oeis_a184679.a (n - 3) := by
  intro n hn
  have h := W_rec (n - 3)
  rw [show (n - 3) + 3 = n by omega, show (n - 3) + 2 = n - 1 by omega] at h
  rw [← a_eq_W, ← a_eq_W, ← a_eq_W] at h
  have h2 : (OMA.S_oeis_a184679.a n : ℤ) + 12 * (OMA.S_oeis_a184679.a (n - 3) : ℤ) =
      5 * (OMA.S_oeis_a184679.a (n - 1) : ℤ) := by exact_mod_cast h
  omega


/-! ### The closed form -/

open Real

private lemma hsq33 : √33 * √33 = (33 : ℝ) := by norm_num
private noncomputable def up : ℝ := (3 : ℝ) + (1 : ℝ) * √33
private noncomputable def un : ℝ := (3 : ℝ) + (-1 : ℝ) * √33
private noncomputable def rp : ℝ := up / 2
private noncomputable def rn : ℝ := un / 2
private noncomputable def bp : ℝ := ((3 : ℝ)/44) * ((55 : ℝ) + (7 : ℝ) * √33)
private noncomputable def bn : ℝ := ((3 : ℝ)/44) * ((55 : ℝ) + (-7 : ℝ) * √33)
private noncomputable def F (n : ℕ) : ℝ := (1/2) * (2:ℝ)^n + bp * rp^n + bn * rn^n
private lemma up_def : up = (3 : ℝ) + (1 : ℝ) * √33 := rfl
private lemma un_def : un = (3 : ℝ) + (-1 : ℝ) * √33 := rfl
private lemma mul_s (a b c d : ℝ) :
    (a + b * √33) * (c + d * √33) = (a * c + 33 * (b * d)) + (a * d + b * c) * √33 := by
  have hc : (a + b * √33) * (c + d * √33)
      = a * c + (a * d + b * c) * √33 + b * d * (√33 * √33) := by ring
  rw [hc, hsq33]
  ring
private lemma hu2 : up^2 = (42 : ℝ) + (6 : ℝ) * √33 := by
  rw [up_def, pow_two, mul_s]; ring
private lemma hn2 : un^2 = (42 : ℝ) + (-6 : ℝ) * √33 := by
  rw [un_def, pow_two, mul_s]; ring
private lemma hu3 : up^3 = (324 : ℝ) + (60 : ℝ) * √33 := by
  rw [(show up^3 = up^2 * up from by ring), hu2, up_def, mul_s]; ring
private lemma hn3 : un^3 = (324 : ℝ) + (-60 : ℝ) * √33 := by
  rw [(show un^3 = un^2 * un from by ring), hn2, un_def, mul_s]; ring
private lemma hu : up^2 = 6 * up + 24 := by rw [hu2, up_def]; ring
private lemma hn : un^2 = 6 * un + 24 := by rw [hn2, un_def]; ring
private lemma hrp2 : rp^2 = 3 * rp + 6 := by
  rw [show rp = up / 2 from rfl, div_pow, show ((2:ℝ)^2 : ℝ) = 4 by norm_num, hu]
  ring
private lemma hrn2 : rn^2 = 3 * rn + 6 := by
  rw [show rn = un / 2 from rfl, div_pow, show ((2:ℝ)^2 : ℝ) = 4 by norm_num, hn]
  ring
private lemma cube_of_sq {x : ℝ} (h : x^2 = 3*x + 6) : x^3 = 5*x^2 - 12 := by
  calc x^3 = x * x^2 := by ring
    _ = x * (3*x + 6) := by rw [h]
    _ = 3*x^2 + 6*x := by ring
    _ = 3*(3*x+6) + 6*x := by rw [h]
    _ = 15*x + 18 := by ring
    _ = 5*(3*x+6) - 12 := by ring
    _ = 5*x^2 - 12 := by rw [h]
private lemma pow_rec {x : ℝ} (h : x^3 = 5*x^2 - 12) (n : ℕ) :
    x^(n+3) = 5 * x^(n+2) - 12 * x^n := by
  have h1 : x^(n+3) = x^n * x^3 := by rw [pow_add]
  have h2 : x^(n+2) = x^n * x^2 := by rw [pow_add]
  rw [h1, h, h2]
  ring
private lemma F_rec (n : ℕ) : F (n + 3) = 5 * F (n + 2) - 12 * F n := by
  have h2 : (2:ℝ)^3 = 5*(2:ℝ)^2 - 12 := by norm_num
  show (1/2) * (2:ℝ)^(n+3) + bp * rp^(n+3) + bn * rn^(n+3) =
      5 * ((1/2) * (2:ℝ)^(n+2) + bp * rp^(n+2) + bn * rn^(n+2)) -
        12 * ((1/2) * (2:ℝ)^n + bp * rp^n + bn * rn^n)
  rw [pow_rec h2 n, pow_rec (cube_of_sq hrp2) n, pow_rec (cube_of_sq hrn2) n]
  ring
private lemma F1 : F 1 = 28 := by
  have h3 : bp * rp = (3/88 : ℝ) * ((55 + (7:ℝ)*√33) * ((3:ℝ) + (1:ℝ)*√33)) := by
    show ((3/44) * (55 + 7*√33)) * (up / 2) = (3/88) * ((55 + 7*√33) * (3 + 1*√33))
    rw [up_def]; ring
  have h4 : bn * rn = (3/88 : ℝ) * ((55 + (-7:ℝ)*√33) * ((3:ℝ) + (-1:ℝ)*√33)) := by
    show ((3/44) * (55 + (-7)*√33)) * (un / 2) = (3/88) * ((55 + (-7)*√33) * (3 + (-1)*√33))
    rw [un_def]; ring
  show (1/2)*(2:ℝ)^1 + bp*rp^1 + bn*rn^1 = 28
  simp only [pow_one]
  rw [h3, h4, mul_s, mul_s]
  ring
private lemma F2 : F 2 = 128 := by
  have h3 : bp * rp^2 = (3/176 : ℝ) * ((55 + (7:ℝ)*√33) * ((42:ℝ) + (6:ℝ)*√33)) := by
    show ((3/44) * (55 + 7*√33)) * (up/2)^2 = (3/176) * ((55 + 7*√33) * (42 + 6*√33))
    rw [(show (up/2)^2 = up^2/4 from by ring), hu2]; ring
  have h4 : bn * rn^2 = (3/176 : ℝ) * ((55 + (-7:ℝ)*√33) * ((42:ℝ) + (-6:ℝ)*√33)) := by
    show ((3/44) * (55 + (-7)*√33)) * (un/2)^2 = (3/176) * ((55 + (-7)*√33) * (42 + (-6)*√33))
    rw [(show (un/2)^2 = un^2/4 from by ring), hn2]; ring
  show (1/2)*(2:ℝ)^2 + bp*rp^2 + bn*rn^2 = 128
  rw [h3, h4, mul_s, mul_s]
  ring
private lemma F3 : F 3 = 544 := by
  have h3 : bp * rp^3 = (3/352 : ℝ) * ((55 + (7:ℝ)*√33) * ((324:ℝ) + (60:ℝ)*√33)) := by
    show ((3/44) * (55 + 7*√33)) * (up/2)^3 = (3/352) * ((55 + 7*√33) * (324 + 60*√33))
    rw [(show (up/2)^3 = up^3/8 from by ring), hu3]; ring
  have h4 : bn * rn^3 = (3/352 : ℝ) * ((55 + (-7:ℝ)*√33) * ((324:ℝ) + (-60:ℝ)*√33)) := by
    show ((3/44) * (55 + (-7)*√33)) * (un/2)^3 = (3/352) * ((55 + (-7)*√33) * (324 + (-60)*√33))
    rw [(show (un/2)^3 = un^3/8 from by ring), hn3]; ring
  show (1/2)*(2:ℝ)^3 + bp*rp^3 + bn*rn^3 = 544
  rw [h3, h4, mul_s, mul_s]
  ring

private lemma z2 (n : ℕ) : (2 : ℝ) ^ (-2 - (n : ℤ)) = 1 / (4 * (2 : ℝ) ^ n) := by
  have h0 : (2 : ℝ) ≠ 0 := by norm_num
  calc (2 : ℝ) ^ (-2 - (n : ℤ)) = (2:ℝ)^(-((2:ℤ) + (n:ℤ))) := by
        congr 1
        push_cast
        ring
    _ = ((2:ℝ)^((2:ℤ) + (n:ℤ)))⁻¹ := by rw [zpow_neg]
    _ = ((2:ℝ)^(2:ℤ) * (2:ℝ)^(n:ℤ))⁻¹ := by rw [zpow_add₀ h0]
    _ = (4 * (2:ℝ)^n)⁻¹ := by rw [show ((2:ℝ)^(2:ℤ) : ℝ) = 4 by norm_num]; rfl
    _ = 1 / (4 * (2:ℝ)^n) := by rw [inv_eq_one_div]

private lemma two_pow (n : ℕ) : (2 : ℝ) ^ (1 + 2 * n) = 2 * ((2:ℝ)^n)^2 := by
  have h1 : ((2:ℝ)^n)^2 = (2:ℝ)^(2*n) := by rw [← pow_mul]; ring
  rw [h1, pow_add]
  norm_num

private lemma E_eq_F (n : ℕ) :
    (2 : ℝ) ^ (-2 - (n : ℤ)) * (11 * 2 ^ (1 + 2 * n) -
      3 * (3 - √33) ^ n * (-55 + 7 * √33) + 3 * (3 + √33) ^ n * (55 + 7 * √33)) / 11 = F n := by
  have he1 : (3 : ℝ) - √33 = un := by rw [un_def]; ring
  have he2 : (3 : ℝ) + √33 = up := by rw [up_def]; ring
  rw [z2, he1, he2, two_pow]
  rw [(show F n = (1/2)*(2:ℝ)^n + bp*(up/2)^n + bn*(un/2)^n from rfl),
    (show bp = (3/44 : ℝ) * (55 + 7*√33) from rfl),
    (show bn = (3/44 : ℝ) * (55 + (-7:ℝ)*√33) from rfl)]
  rw [div_pow, div_pow]
  field_simp
  ring

theorem part3 :
    ∀ n ≥ 1, (OMA.S_oeis_a184679.a n : ℝ) = (2 : ℝ) ^ (-2 - (n : ℤ)) *
      (11 * 2 ^ (1 + 2 * n) - 3 * (3 - √33) ^ n * (-55 + 7 * √33) +
        3 * (3 + √33) ^ n * (55 + 7 * √33)) / 11 := by
  have key : ∀ k : ℕ, (OMA.S_oeis_a184679.a (k + 1) : ℝ) = F (k + 1) ∧
      (OMA.S_oeis_a184679.a (k + 2) : ℝ) = F (k + 2) ∧
      (OMA.S_oeis_a184679.a (k + 3) : ℝ) = F (k + 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · rw [a1, F1]; norm_num
      · rw [a2, F2]; norm_num
      · rw [a3, F3]; norm_num
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have hrec := part1 (k + 4) (by omega)
      have hf := F_rec (k + 1)
      have h1 : (OMA.S_oeis_a184679.a (k + 4) : ℝ) =
          5 * (OMA.S_oeis_a184679.a (k + 3) : ℝ) - 12 * (OMA.S_oeis_a184679.a (k + 1) : ℝ) := by
        push_cast
        exact_mod_cast hrec
      rw [h1, ih.1, ih.2.2, hf]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := by
    exact ⟨n - 1, by omega⟩
  have h := key k
  rw [E_eq_F]
  exact h.1


/-! ### The generating function -/

open PowerSeries

private noncomputable def b (n : ℕ) : ℚ := (OMA.S_oeis_a184679.a (n + 1) : ℚ)

private lemma coeff_X1 (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (f * X) = if 1 ≤ n then coeff (n - 1) f else 0 := by
  simpa using coeff_mul_X_pow' f 1 n

private lemma hP : (1 : PowerSeries ℚ) - 5 * X + 12 * X ^ 3 = C 1 - C 5 * X + C 12 * X ^ 3 := by
  have h1 : (1 : PowerSeries ℚ) = C 1 := (map_one PowerSeries.C).symm
  have h5 : (5 : PowerSeries ℚ) = C 5 := rfl
  have h12 : (12 : PowerSeries ℚ) = C 12 := rfl
  rw [h1, h5, h12]

private lemma coeff_SP (n : ℕ) :
    coeff n (PowerSeries.mk b * (1 - 5 * X + 12 * X ^ 3)) =
      b n - 5 * (if 1 ≤ n then b (n - 1) else 0) + 12 * (if 3 ≤ n then b (n - 3) else 0) := by
  rw [hP]
  have hc1 : (C 1 : PowerSeries ℚ) = 1 := map_one PowerSeries.C
  have h1 : PowerSeries.mk b * (C 1 - C 5 * X + C 12 * X ^ 3)
      = PowerSeries.mk b - C 5 * (PowerSeries.mk b * X) + C 12 * (PowerSeries.mk b * X ^ 3) := by
    rw [hc1]
    ring
  rw [h1, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_mk, coeff_X1, coeff_mul_X_pow']
  rw [coeff_mk, coeff_mk]

private lemma coeff_Q (n : ℕ) :
    coeff n (28 - 12 * X - 96 * X ^ 2 : PowerSeries ℚ) =
      if n = 0 then (28 : ℚ) else if n = 1 then -12 else if n = 2 then -96 else 0 := by
  rw [show (28 : PowerSeries ℚ) = C 28 from rfl, show (12 : PowerSeries ℚ) = C 12 from rfl,
    show (96 : PowerSeries ℚ) = C 96 from rfl]
  rw [map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]
  rcases n with (_ | _ | _ | _ | n) <;> simp <;> norm_num <;> omega

private lemma b0 : b 0 = (28 : ℚ) := by
  show (OMA.S_oeis_a184679.a 1 : ℚ) = 28
  rw [a1]; norm_cast
private lemma b1 : b 1 = (128 : ℚ) := by
  show (OMA.S_oeis_a184679.a 2 : ℚ) = 128
  rw [a2]; norm_cast
private lemma b2 : b 2 = (544 : ℚ) := by
  show (OMA.S_oeis_a184679.a 3 : ℚ) = 544
  rw [a3]; norm_cast

private lemma brec (m : ℕ) : b (m + 3) - 5 * b (m + 2) + 12 * b m = 0 := by
  have h := part1 (m + 4) (by omega)
  show (OMA.S_oeis_a184679.a (m + 4) : ℚ) - 5 * (OMA.S_oeis_a184679.a (m + 3) : ℚ) +
      12 * (OMA.S_oeis_a184679.a (m + 1) : ℚ) = 0
  have h2 : (OMA.S_oeis_a184679.a (m + 4) : ℚ) =
      5 * (OMA.S_oeis_a184679.a (m + 3) : ℚ) - 12 * (OMA.S_oeis_a184679.a (m + 1) : ℚ) := by
    push_cast
    rw [show (m + 4 : ℕ) - 1 = m + 3 by omega, show (m + 4 : ℕ) - 3 = m + 1 by omega] at h
    exact_mod_cast h
  rw [h2]
  ring

theorem part2 :
    PowerSeries.mk (fun n => (OMA.S_oeis_a184679.a (n + 1) : ℚ)) *
        ((1 - 2 * X) * (1 - 3 * X - 6 * X ^ 2)) =
      4 * (7 - 3 * X - 24 * X ^ 2) := by
  have hp : (1 - 2 * X) * (1 - 3 * X - 6 * X ^ 2) = (1 : PowerSeries ℚ) - 5 * X + 12 * X ^ 3 := by
    ring
  have hq : (4 : PowerSeries ℚ) * (7 - 3 * X - 24 * X ^ 2) = 28 - 12 * X - 96 * X ^ 2 := by ring
  rw [hp, hq]
  have hb : (fun n => (OMA.S_oeis_a184679.a (n + 1) : ℚ)) = b := rfl
  rw [hb]
  refine PowerSeries.ext (fun n => ?_)
  cases n with
  | zero =>
    rw [coeff_SP, coeff_Q, b0]
    norm_num
  | succ n =>
    cases n with
    | zero =>
      rw [coeff_SP, coeff_Q, b1, b0]
      norm_num
    | succ n =>
      cases n with
      | zero =>
        rw [coeff_SP, coeff_Q, b2, b1]
        norm_num
      | succ m =>
        rw [coeff_SP, coeff_Q]
        have h1 : (1 : ℕ) ≤ m + 3 := by omega
        have h2 : (3 : ℕ) ≤ m + 3 := by omega
        rw [if_pos h1, if_pos h2, if_neg (by omega : ¬(m + 3 = 0)),
          if_neg (by omega : ¬(m + 3 = 1)), if_neg (by omega : ¬(m + 3 = 2))]
        have h3 : m + 3 - 1 = m + 2 := by omega
        have h4 : m + 3 - 3 = m := by omega
        rw [h3, h4]
        exact brec m

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a184679.main := by
  exact ⟨OMA.Aux.part1, OMA.Aux.part2, OMA.Aux.part3⟩
```
