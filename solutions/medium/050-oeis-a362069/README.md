# 050 · A362069: Numbers k such that k + digitsum(k^2) is a square.

- **Problem id:** `oeis-a362069` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A362069
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a362069 (open at launch; first solved there 2026-11-27; reference proof 39 lines)
- **Exactly what the model saw:** [`problems/medium/050-oeis-a362069/`](../../../problems/medium/050-oeis-a362069/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjecture: there are infinitely many pairs of consecutive terms. Example: (296,297); (413,414); (863,864).

## Lean target

`OMA.S_oeis_a362069.main` in `OMAStatements.S_oeis_a362069`:

```lean
theorem main : {k : ℕ | term k ∧ term (k+1)}.Infinite
```

## Outcome

**Solved** on attempt 1 of 3 (187,873 output tokens, proof).

Totals over all attempts: 1 attempt(s), 187,873 output tokens, 7,455,395 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 187,873 | 259,010 | 7,455,395 | 64 | 65 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a362069

namespace OMA.Aux

open OMA.S_oeis_a362069

def dsum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-! ### General lemmas about digit sums -/

private lemma sum_map_nine_add (L : List ℕ) (hL : ∀ x ∈ L, x ≤ 9) :
    (L.map (fun x => 9 - x)).sum + L.sum = 9 * L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≤ 9 := hL x (List.mem_cons_self)
    have hxs : ∀ a ∈ xs, a ≤ 9 := fun a m => hL a (List.mem_cons_of_mem x m)
    have h := ih hxs
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    omega

private lemma ofDigits_replicate_nine (l : ℕ) :
    Nat.ofDigits 10 (List.replicate l 9) = 10 ^ l - 1 := by
  induction l with
  | zero => rw [List.replicate_zero, Nat.ofDigits_nil]; simp
  | succ l ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Nat.pow_succ]
    have h : 1 ≤ (10 : ℕ) ^ l := Nat.one_le_pow _ _ (by norm_num)
    omega

private lemma ofDigits_map_nine_add (L : List ℕ) (hL : ∀ x ∈ L, x ≤ 9) :
    Nat.ofDigits 10 (L.map (fun x => 9 - x)) + Nat.ofDigits 10 L = 10 ^ L.length - 1 := by
  induction L with
  | nil => simp [Nat.ofDigits_nil]
  | cons x xs ih =>
    have hx : x ≤ 9 := hL x (List.mem_cons_self)
    have hxs : ∀ a ∈ xs, a ≤ 9 := fun a m => hL a (List.mem_cons_of_mem x m)
    have h := ih hxs
    have hP : 1 ≤ (10 : ℕ) ^ xs.length := Nat.one_le_pow _ _ (by norm_num)
    rw [List.map_cons, Nat.ofDigits_cons, Nat.ofDigits_cons, List.length_cons, Nat.pow_succ]
    omega

private lemma ten_pow_pos (l : ℕ) : 1 ≤ (10 : ℕ) ^ l := Nat.one_le_pow _ _ (by norm_num)

private lemma ofDigits_map_nine_sub (L : List ℕ) (hL : ∀ x ∈ L, x ≤ 9) :
    Nat.ofDigits 10 (L.map (fun x => 9 - x)) = (10 ^ L.length - 1) - Nat.ofDigits 10 L := by
  have hb : 1 < (10 : ℕ) := by norm_num
  have h := ofDigits_map_nine_add L hL
  have h2 : Nat.ofDigits 10 L ≤ 10 ^ L.length - 1 := by
    have := Nat.ofDigits_lt_base_pow_length hb (fun x m => (hL x m).trans_lt (by norm_num))
    omega
  omega

/-- Splitting a number into digit-blocks. -/
theorem dsum_add_pow_mul {c a L : ℕ} (hc : c < 10 ^ L) (ha : 0 < a) :
    dsum (c + 10 ^ L * a) = dsum c + dsum a := by
  have hb : 1 < (10 : ℕ) := by norm_num
  have hlen : (Nat.digits 10 c).length ≤ L := (Nat.digits_length_le_iff hb c).mpr hc
  have h1 : Nat.digits 10 (c + 10 ^ ((Nat.digits 10 c).length + (L - (Nat.digits 10 c).length)) * a)
      = Nat.digits 10 c ++ List.replicate (L - (Nat.digits 10 c).length) 0 ++ Nat.digits 10 a :=
    ((Nat.digits_append_zeroes_append_digits (k := L - (Nat.digits 10 c).length) (m := a) (n := c)
      hb ha)).symm
  have h2 : (Nat.digits 10 c).length + (L - (Nat.digits 10 c).length) = L :=
    Nat.add_sub_cancel' hlen
  rw [h2] at h1
  have h3 : (List.replicate (L - (Nat.digits 10 c).length) 0).sum = 0 := by
    rw [List.sum_replicate, Nat.nsmul_eq_mul]
    simp
  show dsum (c + 10 ^ L * a) = dsum c + dsum a
  rw [dsum, h1, dsum, dsum, List.sum_append, List.sum_append, h3]
  omega

/-- Digit sum of a `9`'s complement. -/
theorem dsum_comp {X L : ℕ} (hX : 0 < X) (h : (Nat.digits 10 X).length < L) :
    dsum (10 ^ L - 1 - X) = 9 * L - dsum X := by
  have hb : 1 < (10 : ℕ) := by norm_num
  set Y := Nat.digits 10 X with hYdef
  set Z := Y.map (fun x => 9 - x) ++ List.replicate (L - Y.length) 9 with hZdef
  have hY1 : Nat.ofDigits 10 Y = X := Nat.ofDigits_digits 10 X
  have hY9b : ∀ x ∈ Nat.digits 10 X, x < 10 := fun x m => Nat.digits_lt_base hb m
  have hY9 : ∀ x ∈ Y, x ≤ 9 := fun x m => by
    have := hY9b x (by rw [hYdef] at m; exact m)
    omega
  have hY9' : ∀ x ∈ Y, x < 10 := fun x m => hY9b x (by rw [hYdef] at m; exact m)
  have hsumZ : Z.sum = 9 * L - Y.sum := by
    have ha := sum_map_nine_add Y hY9
    have h1 : (List.replicate (L - Y.length) 9).sum = 9 * (L - Y.length) := by
      rw [List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_comm]
    rw [hZdef, List.sum_append, h1]
    omega
  have hXle : X ≤ 10 ^ Y.length - 1 := by
    have := Nat.ofDigits_lt_base_pow_length hb hY9'
    rw [hY1] at this
    omega
  have hLl : Y.length ≤ L := Nat.le_of_lt h
  have hpow : 10 ^ Y.length * 10 ^ (L - Y.length) = 10 ^ L := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hLl]
  have hmul : 10 ^ Y.length * (10 ^ (L - Y.length) - 1) = 10 ^ L - 10 ^ Y.length := by
    have h1 : 1 ≤ 10 ^ (L - Y.length) := ten_pow_pos _
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  have hofZ : Nat.ofDigits 10 Z = 10 ^ L - 1 - X := by
    have h9 : Nat.ofDigits 10 (Y.map (fun x => 9 - x)) = (10 ^ Y.length - 1) - Nat.ofDigits 10 Y :=
      ofDigits_map_nine_sub Y hY9
    have hrep : Nat.ofDigits 10 (List.replicate (L - Y.length) 9) = 10 ^ (L - Y.length) - 1 :=
      ofDigits_replicate_nine (L - Y.length)
    have hl1 : 1 ≤ 10 ^ Y.length := ten_pow_pos _
    rw [hZdef, Nat.ofDigits_append, List.length_map, h9, hrep, hY1]
    have h2 : (10 ^ Y.length - 1) - X + 10 ^ Y.length * (10 ^ (L - Y.length) - 1) =
        10 ^ L - 1 - X := by
      have h3 : 10 ^ Y.length ≤ 10 ^ L := by
        rw [← hpow]
        nlinarith [ten_pow_pos (L - Y.length)]
      rw [hmul]
      omega
    rw [h2]
  have hall : ∀ x ∈ Z, x < 10 := by
    rw [hZdef]
    intro x m
    simp only [List.mem_append, List.mem_map] at m
    rcases m with (⟨y, hy, rfl⟩ | m)
    · have : y ≤ 9 := hY9 y hy
      omega
    · rcases (List.mem_replicate).mp m with ⟨_, rfl⟩
      norm_num
  have hsum := Nat.sum_digits_ofDigits_eq_sum hb (L := Z) ⟨rfl, hall⟩
  show (Nat.digits 10 (10 ^ L - 1 - X)).sum = 9 * L - (Nat.digits 10 X).sum
  rw [← hofZ, hsum, ← hYdef]
  exact hsumZ

/-! ### Digit sums of the concrete blocks used below -/

private lemma dsum_361 : dsum 361 = 10 := by decide
private lemma dsum_3420 : dsum 3420 = 9 := by decide
private lemma dsum_8100 : dsum 8100 = 9 := by decide
private lemma dsum_341 : dsum 341 = 8 := by decide
private lemma dsum_1620 : dsum 1620 = 9 := by decide
private lemma dsum_324 : dsum 324 = 9 := by decide
private lemma dsum_3240 : dsum 3240 = 9 := by decide
private lemma dsum_323 : dsum 323 = 8 := by decide
private lemma dsum_80 : dsum 80 = 8 := by decide

/-! ### The parametric family -/

def MM (p : ℕ) : ℕ := 10 ^ (10 * 10 ^ p)
def dd (p : ℕ) : ℕ := 90 * 10 ^ p + 19
def ee (p : ℕ) : ℕ := 90 * 10 ^ p + 18
def XX (p : ℕ) : ℕ := 1620 * 10 ^ p + 341
def XXo (p : ℕ) : ℕ := 1620 * 10 ^ p + 323
def WW (p : ℕ) : ℕ := MM p - 1 - XX p
def WWo (p : ℕ) : ℕ := MM p - 1 - XXo p
def AA (p : ℕ) : ℕ := WW p + MM p * 80
def AAo (p : ℕ) : ℕ := WWo p + MM p * 80
def KK (p : ℕ) : ℕ := 9 * MM p - dd p
def RR (p : ℕ) : ℕ := 3 * 10 ^ (5 * 10 ^ p)

private lemma hP4 (p : ℕ) (hp : 4 ≤ p) : (10000 : ℕ) ≤ 10 ^ p := by
  calc (10000 : ℕ) = 10 ^ 4 := by norm_num
    _ ≤ 10 ^ p := Nat.pow_le_pow_right (by norm_num) hp

private lemma hpp (p : ℕ) : p < 10 ^ p := Nat.lt_pow_self (by norm_num : 1 < (10 : ℕ))

private lemma dd_le_pow2 (p : ℕ) (hp : 4 ≤ p) : dd p ≤ 10 ^ (p + p) := by
  have h1 : (10000 : ℕ) ≤ 10 ^ p := hP4 p hp
  have h2 : dd p ≤ 10 ^ p * 10 ^ p := by
    show 90 * 10 ^ p + 19 ≤ 10 ^ p * 10 ^ p
    nlinarith
  have h3 : (10 : ℕ) ^ p * 10 ^ p = 10 ^ (p + p) := by rw [Nat.pow_add]
  rw [h3] at h2
  exact h2

private lemma ee_le_pow2 (p : ℕ) (hp : 4 ≤ p) : ee p ≤ 10 ^ (p + p) := by
  have h1 : (10000 : ℕ) ≤ 10 ^ p := hP4 p hp
  have h2 : ee p ≤ 10 ^ p * 10 ^ p := by
    show 90 * 10 ^ p + 18 ≤ 10 ^ p * 10 ^ p
    nlinarith
  have h3 : (10 : ℕ) ^ p * 10 ^ p = 10 ^ (p + p) := by rw [Nat.pow_add]
  rw [h3] at h2
  exact h2

private lemma XX_le_pow2 (p : ℕ) (hp : 4 ≤ p) : XX p ≤ 10 ^ (p + p) := by
  have h1 : (10000 : ℕ) ≤ 10 ^ p := hP4 p hp
  have h2 : XX p ≤ 10 ^ p * 10 ^ p := by
    show 1620 * 10 ^ p + 341 ≤ 10 ^ p * 10 ^ p
    nlinarith
  have h3 : (10 : ℕ) ^ p * 10 ^ p = 10 ^ (p + p) := by rw [Nat.pow_add]
  rw [h3] at h2
  exact h2

private lemma XXo_le_pow2 (p : ℕ) (hp : 4 ≤ p) : XXo p ≤ 10 ^ (p + p) := by
  have h1 : (10000 : ℕ) ≤ 10 ^ p := hP4 p hp
  have h2 : XXo p ≤ 10 ^ p * 10 ^ p := by
    show 1620 * 10 ^ p + 323 ≤ 10 ^ p * 10 ^ p
    nlinarith
  have h3 : (10 : ℕ) ^ p * 10 ^ p = 10 ^ (p + p) := by rw [Nat.pow_add]
  rw [h3] at h2
  exact h2

private lemma pow2p_lt_MM (p : ℕ) (hp : 4 ≤ p) : (10 : ℕ) ^ (p + p) < 10 ^ (10 * 10 ^ p) :=
  Nat.pow_lt_pow_right (by norm_num) (by
    have := hpp p
    have h1 : 1 ≤ 10 ^ p := ten_pow_pos p
    omega)

private lemma pow4p_lt_MM (p : ℕ) (hp : 4 ≤ p) : (10 : ℕ) ^ (p + p + p + p) < 10 ^ (10 * 10 ^ p) :=
  Nat.pow_lt_pow_right (by norm_num) (by
    have := hpp p
    have h1 : 1 ≤ 10 ^ p := ten_pow_pos p
    omega)

private lemma dd2_lt_MM (p : ℕ) (hp : 4 ≤ p) : dd p * dd p < MM p := by
  have h1 : dd p ≤ 10 ^ (p + p) := dd_le_pow2 p hp
  have h3 : (10 : ℕ) ^ (p + p) * 10 ^ (p + p) = 10 ^ (p + p + p + p) := by
    rw [← Nat.pow_add]
    ring_nf
  have h4 : (10 : ℕ) ^ (p + p + p + p) < 10 ^ (10 * 10 ^ p) := pow4p_lt_MM p hp
  show dd p * dd p < MM p
  show dd p * dd p < 10 ^ (10 * 10 ^ p)
  calc dd p * dd p ≤ 10 ^ (p + p) * 10 ^ (p + p) := Nat.mul_le_mul h1 h1
    _ = 10 ^ (p + p + p + p) := h3
    _ < 10 ^ (10 * 10 ^ p) := h4

private lemma ee2_lt_MM (p : ℕ) (hp : 4 ≤ p) : ee p * ee p < MM p := by
  have h1 : ee p ≤ 10 ^ (p + p) := ee_le_pow2 p hp
  have h3 : (10 : ℕ) ^ (p + p) * 10 ^ (p + p) = 10 ^ (p + p + p + p) := by
    rw [← Nat.pow_add]
    ring_nf
  have h4 : (10 : ℕ) ^ (p + p + p + p) < 10 ^ (10 * 10 ^ p) := pow4p_lt_MM p hp
  show ee p * ee p < MM p
  show ee p * ee p < 10 ^ (10 * 10 ^ p)
  calc ee p * ee p ≤ 10 ^ (p + p) * 10 ^ (p + p) := Nat.mul_le_mul h1 h1
    _ = 10 ^ (p + p + p + p) := h3
    _ < 10 ^ (10 * 10 ^ p) := h4

private lemma XX_lt_MM (p : ℕ) (hp : 4 ≤ p) : XX p < MM p := by
  have h1 : XX p ≤ 10 ^ (p + p) := XX_le_pow2 p hp
  have h2 : (10 : ℕ) ^ (p + p) < 10 ^ (10 * 10 ^ p) := pow2p_lt_MM p hp
  show XX p < MM p
  show XX p < 10 ^ (10 * 10 ^ p)
  calc XX p ≤ 10 ^ (p + p) := h1
    _ < 10 ^ (10 * 10 ^ p) := h2

private lemma XXo_lt_MM (p : ℕ) (hp : 4 ≤ p) : XXo p < MM p := by
  have h1 : XXo p ≤ 10 ^ (p + p) := XXo_le_pow2 p hp
  have h2 : (10 : ℕ) ^ (p + p) < 10 ^ (10 * 10 ^ p) := pow2p_lt_MM p hp
  show XXo p < MM p
  show XXo p < 10 ^ (10 * 10 ^ p)
  calc XXo p ≤ 10 ^ (p + p) := h1
    _ < 10 ^ (10 * 10 ^ p) := h2

private lemma dd_le_MM (p : ℕ) (hp : 4 ≤ p) : dd p ≤ MM p := by
  have h1 : dd p ≤ 10 ^ (p + p) := dd_le_pow2 p hp
  have h2 : (10 : ℕ) ^ (p + p) < 10 ^ (10 * 10 ^ p) := pow2p_lt_MM p hp
  show dd p ≤ 10 ^ (10 * 10 ^ p)
  calc dd p ≤ 10 ^ (p + p) := h1
    _ ≤ 10 ^ (10 * 10 ^ p) := Nat.le_of_lt h2

private lemma ee_le_MM (p : ℕ) (hp : 4 ≤ p) : ee p ≤ MM p := by
  have h1 : ee p ≤ 10 ^ (p + p) := ee_le_pow2 p hp
  have h2 : (10 : ℕ) ^ (p + p) < 10 ^ (10 * 10 ^ p) := pow2p_lt_MM p hp
  show ee p ≤ 10 ^ (10 * 10 ^ p)
  calc ee p ≤ 10 ^ (p + p) := h1
    _ ≤ 10 ^ (10 * 10 ^ p) := Nat.le_of_lt h2

private lemma dd_le9MM (p : ℕ) (hp : 4 ≤ p) : dd p ≤ 9 * MM p := by
  have h1 : dd p ≤ MM p := dd_le_MM p hp
  have h2 : 1 ≤ MM p := ten_pow_pos _
  show dd p ≤ 9 * MM p
  omega

private lemma ee_le9MM (p : ℕ) (hp : 4 ≤ p) : ee p ≤ 9 * MM p := by
  have h1 : ee p ≤ MM p := ee_le_MM p hp
  have h2 : 1 ≤ MM p := ten_pow_pos _
  show ee p ≤ 9 * MM p
  omega

private lemma XX_pos (p : ℕ) : 0 < XX p := by
  show 0 < 1620 * 10 ^ p + 341
  omega

private lemma XXo_pos (p : ℕ) : 0 < XXo p := by
  show 0 < 1620 * 10 ^ p + 323
  omega

private lemma XXdig (p : ℕ) (hp : 4 ≤ p) : (Nat.digits 10 (XX p)).length < 10 * 10 ^ p := by
  have h1 : (10000 : ℕ) ≤ 10 ^ p := hP4 p hp
  have h2 : p < 10 ^ p := hpp p
  have h3 : XX p ≤ 10 ^ (p + p) := XX_le_pow2 p hp
  have h4 : (10 : ℕ) ^ (p + p) < 10 ^ (10 * 10 ^ p - 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by
      have h5 : 1 ≤ 10 ^ p := ten_pow_pos p
      omega)
  have hlen : (Nat.digits 10 (XX p)).length ≤ 10 * 10 ^ p - 1 :=
    ((Nat.digits_length_le_iff (b := 10) (k := 10 * 10 ^ p - 1) (by norm_num : 1 < (10 : ℕ))
      (XX p)).mpr (by omega))
  omega

private lemma XXodig (p : ℕ) (hp : 4 ≤ p) : (Nat.digits 10 (XXo p)).length < 10 * 10 ^ p := by
  have h1 : (10000 : ℕ) ≤ 10 ^ p := hP4 p hp
  have h2 : p < 10 ^ p := hpp p
  have h3 : XXo p ≤ 10 ^ (p + p) := XXo_le_pow2 p hp
  have h4 : (10 : ℕ) ^ (p + p) < 10 ^ (10 * 10 ^ p - 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by
      have h5 : 1 ≤ 10 ^ p := ten_pow_pos p
      omega)
  have hlen : (Nat.digits 10 (XXo p)).length ≤ 10 * 10 ^ p - 1 :=
    ((Nat.digits_length_le_iff (b := 10) (k := 10 * 10 ^ p - 1) (by norm_num : 1 < (10 : ℕ))
      (XXo p)).mpr (by omega))
  omega

private lemma dsum_dd2 (p : ℕ) (hp : 4 ≤ p) : dsum (dd p * dd p) = 28 := by
  have hP : (10000 : ℕ) ≤ 10 ^ p := hP4 p hp
  have h1 : dd p * dd p = 361 + 10 ^ p * (3420 + 10 ^ p * 8100) := by
    show (90 * 10 ^ p + 19) * (90 * 10 ^ p + 19) = 361 + 10 ^ p * (3420 + 10 ^ p * 8100)
    ring
  rw [h1, dsum_add_pow_mul (by omega : 361 < 10 ^ p) (by nlinarith : 0 < 3420 + 10 ^ p * 8100)]
  rw [dsum_add_pow_mul (by omega : 3420 < 10 ^ p) (by norm_num : 0 < (8100 : ℕ))]
  rw [dsum_361, dsum_3420, dsum_8100]

private lemma dsum_ee2 (p : ℕ) (hp : 4 ≤ p) : dsum (ee p * ee p) = 27 := by
  have hP : (10000 : ℕ) ≤ 10 ^ p := hP4 p hp
  have h1 : ee p * ee p = 324 + 10 ^ p * (3240 + 10 ^ p * 8100) := by
    show (90 * 10 ^ p + 18) * (90 * 10 ^ p + 18) = 324 + 10 ^ p * (3240 + 10 ^ p * 8100)
    ring
  rw [h1, dsum_add_pow_mul (by omega : 324 < 10 ^ p) (by nlinarith : 0 < 3240 + 10 ^ p * 8100)]
  rw [dsum_add_pow_mul (by omega : 3240 < 10 ^ p) (by norm_num : 0 < (8100 : ℕ))]
  rw [dsum_324, dsum_3240, dsum_8100]

private lemma dsum_XX (p : ℕ) (hp : 4 ≤ p) : dsum (XX p) = 17 := by
  have hP : (10000 : ℕ) ≤ 10 ^ p := hP4 p hp
  have h1 : XX p = 341 + 10 ^ p * 1620 := by
    show 1620 * 10 ^ p + 341 = 341 + 10 ^ p * 1620
    ring
  rw [h1, dsum_add_pow_mul (by omega : 341 < 10 ^ p) (by norm_num : 0 < (1620 : ℕ))]
  rw [dsum_341, dsum_1620]

private lemma dsum_XXo (p : ℕ) (hp : 4 ≤ p) : dsum (XXo p) = 17 := by
  have hP : (10000 : ℕ) ≤ 10 ^ p := hP4 p hp
  have h1 : XXo p = 323 + 10 ^ p * 1620 := by
    show 1620 * 10 ^ p + 323 = 323 + 10 ^ p * 1620
    ring
  rw [h1, dsum_add_pow_mul (by omega : 323 < 10 ^ p) (by norm_num : 0 < (1620 : ℕ))]
  rw [dsum_323, dsum_1620]

private lemma dsum_WW (p : ℕ) (hp : 4 ≤ p) : dsum (WW p) = 9 * (10 * 10 ^ p) - 17 := by
  have hc := dsum_comp (X := XX p) (L := 10 * 10 ^ p) (XX_pos p) (XXdig p hp)
  show dsum (10 ^ (10 * 10 ^ p) - 1 - XX p) = 9 * (10 * 10 ^ p) - 17
  rw [hc, dsum_XX p hp]

private lemma dsum_WWo (p : ℕ) (hp : 4 ≤ p) : dsum (WWo p) = 9 * (10 * 10 ^ p) - 17 := by
  have hc := dsum_comp (X := XXo p) (L := 10 * 10 ^ p) (XXo_pos p) (XXodig p hp)
  show dsum (10 ^ (10 * 10 ^ p) - 1 - XXo p) = 9 * (10 * 10 ^ p) - 17
  rw [hc, dsum_XXo p hp]

private lemma dsum_AA (p : ℕ) (hp : 4 ≤ p) : dsum (AA p) = 9 * (10 * 10 ^ p) - 9 := by
  have hz : 1 ≤ (10 : ℕ) ^ p := ten_pow_pos p
  show dsum (WW p + MM p * 80) = 9 * (10 * 10 ^ p) - 9
  show dsum (WW p + 10 ^ (10 * 10 ^ p) * 80) = 9 * (10 * 10 ^ p) - 9
  have hWlt : WW p < 10 ^ (10 * 10 ^ p) := by
    show MM p - 1 - XX p < MM p
    have h1 : 1 ≤ MM p := ten_pow_pos _
    have h2 : XX p < MM p := XX_lt_MM p hp
    omega
  rw [dsum_add_pow_mul hWlt (by norm_num : 0 < (80 : ℕ)), dsum_WW p hp, dsum_80]
  omega

private lemma dsum_AAo (p : ℕ) (hp : 4 ≤ p) : dsum (AAo p) = 9 * (10 * 10 ^ p) - 9 := by
  have hz : 1 ≤ (10 : ℕ) ^ p := ten_pow_pos p
  show dsum (WWo p + MM p * 80) = 9 * (10 * 10 ^ p) - 9
  show dsum (WWo p + 10 ^ (10 * 10 ^ p) * 80) = 9 * (10 * 10 ^ p) - 9
  have hWlt : WWo p < 10 ^ (10 * 10 ^ p) := by
    show MM p - 1 - XXo p < MM p
    have h1 : 1 ≤ MM p := ten_pow_pos _
    have h2 : XXo p < MM p := XXo_lt_MM p hp
    omega
  rw [dsum_add_pow_mul hWlt (by norm_num : 0 < (80 : ℕ)), dsum_WWo p hp, dsum_80]
  omega

private lemma XX_plus_one (p : ℕ) : XX p + 1 = 18 * dd p := by
  show 1620 * 10 ^ p + 341 + 1 = 18 * (90 * 10 ^ p + 19)
  ring

private lemma XXo_plus_one (p : ℕ) : XXo p + 1 = 18 * ee p := by
  show 1620 * 10 ^ p + 323 + 1 = 18 * (90 * 10 ^ p + 18)
  ring

private lemma aa_rel (p : ℕ) (hp : 4 ≤ p) : AA p + 18 * dd p = 81 * MM p := by
  have h1 : XX p + 1 = 18 * dd p := XX_plus_one p
  have h2 : XX p ≤ MM p - 1 := by
    have h : XX p < MM p := XX_lt_MM p hp
    have h' : 1 ≤ MM p := ten_pow_pos _
    omega
  have h3 : WW p + XX p = MM p - 1 := Nat.sub_add_cancel h2
  have h4 : WW p + XX p + 1 = MM p := by
    have h : 1 ≤ MM p := ten_pow_pos _
    rw [h3]
    exact Nat.sub_add_cancel h
  show WW p + MM p * 80 + 18 * dd p = 81 * MM p
  omega

private lemma aao_rel (p : ℕ) (hp : 4 ≤ p) : AAo p + 18 * ee p = 81 * MM p := by
  have h1 : XXo p + 1 = 18 * ee p := XXo_plus_one p
  have h2 : XXo p ≤ MM p - 1 := by
    have h : XXo p < MM p := XXo_lt_MM p hp
    have h' : 1 ≤ MM p := ten_pow_pos _
    omega
  have h3 : WWo p + XXo p = MM p - 1 := Nat.sub_add_cancel h2
  have h4 : WWo p + XXo p + 1 = MM p := by
    have h : 1 ≤ MM p := ten_pow_pos _
    rw [h3]
    exact Nat.sub_add_cancel h
  show WWo p + MM p * 80 + 18 * ee p = 81 * MM p
  omega

private lemma sq_KK (p : ℕ) (hp : 4 ≤ p) : KK p * KK p = dd p * dd p + MM p * AA p := by
  have h2 : KK p + dd p = 9 * MM p := Nat.sub_add_cancel (dd_le9MM p hp)
  have h1 : AA p + 18 * dd p = 81 * MM p := aa_rel p hp
  have hB : KK p * KK p + 2 * KK p * dd p + dd p * dd p = 81 * MM p * MM p := by
    calc KK p * KK p + 2 * KK p * dd p + dd p * dd p = (KK p + dd p) * (KK p + dd p) := by ring
      _ = (9 * MM p) * (9 * MM p) := congrArg (fun t => t * t) h2
      _ = 81 * MM p * MM p := by ring
  have hC : 18 * dd p * MM p = 2 * dd p * KK p + 2 * dd p * dd p := by
    calc 18 * dd p * MM p = 2 * dd p * (9 * MM p) := by ring
      _ = 2 * dd p * (KK p + dd p) := by rw [h2]
      _ = 2 * dd p * KK p + 2 * dd p * dd p := by ring
  have hD : MM p * AA p + 18 * dd p * MM p = 81 * MM p * MM p := by
    have hD0 := congrArg (fun t => MM p * t) h1
    rw [show MM p * (AA p + 18 * dd p) = MM p * AA p + MM p * (18 * dd p) from Nat.mul_add _ _ _,
      show MM p * (81 * MM p) = 81 * MM p * MM p from (by ring : MM p * (81 * MM p) = 81 * MM p * MM p)] at hD0
    rw [show MM p * (18 * dd p) = 18 * dd p * MM p from (by ring : MM p * (18 * dd p) = 18 * dd p * MM p)] at hD0
    exact hD0
  ring_nf at hB hC hD ⊢
  omega

private lemma sq_KK1 (p : ℕ) (hp : 4 ≤ p) :
    (KK p + 1) * (KK p + 1) = ee p * ee p + MM p * AAo p := by
  have hde : dd p = ee p + 1 := by
    show 90 * 10 ^ p + 19 = 90 * 10 ^ p + 18 + 1
    omega
  have h2 : KK p + 1 + ee p = 9 * MM p := by
    have h : KK p + dd p = 9 * MM p := Nat.sub_add_cancel (dd_le9MM p hp)
    omega
  have h1 : AAo p + 18 * ee p = 81 * MM p := aao_rel p hp
  have hB : (KK p + 1) * (KK p + 1) + 2 * (KK p + 1) * ee p + ee p * ee p = 81 * MM p * MM p := by
    calc (KK p + 1) * (KK p + 1) + 2 * (KK p + 1) * ee p + ee p * ee p
        = ((KK p + 1) + ee p) * ((KK p + 1) + ee p) := by ring
      _ = (9 * MM p) * (9 * MM p) := by rw [h2]
      _ = 81 * MM p * MM p := by ring
  have hC : 18 * ee p * MM p = 2 * ee p * (KK p + 1) + 2 * ee p * ee p := by
    calc 18 * ee p * MM p = 2 * ee p * (9 * MM p) := by ring
      _ = 2 * ee p * (KK p + 1 + ee p) := by rw [h2]
      _ = 2 * ee p * (KK p + 1) + 2 * ee p * ee p := by ring
  have hD : MM p * AAo p + 18 * ee p * MM p = 81 * MM p * MM p := by
    have hD0 := congrArg (fun t => MM p * t) h1
    rw [show MM p * (AAo p + 18 * ee p) = MM p * AAo p + MM p * (18 * ee p) from Nat.mul_add _ _ _,
      show MM p * (81 * MM p) = 81 * MM p * MM p from (by ring : MM p * (81 * MM p) = 81 * MM p * MM p)] at hD0
    rw [show MM p * (18 * ee p) = 18 * ee p * MM p from (by ring : MM p * (18 * ee p) = 18 * ee p * MM p)] at hD0
    exact hD0
  ring_nf at hB hC hD ⊢
  omega

private lemma sq_RR (p : ℕ) : RR p * RR p = 9 * MM p := by
  have h : (10 : ℕ) ^ (5 * 10 ^ p) * 10 ^ (5 * 10 ^ p) = 10 ^ (10 * 10 ^ p) := by
    rw [← Nat.pow_add]
    congr 1
    ring
  calc RR p * RR p = (3 * 10 ^ (5 * 10 ^ p)) * (3 * 10 ^ (5 * 10 ^ p)) := rfl
    _ = 9 * (10 ^ (5 * 10 ^ p) * 10 ^ (5 * 10 ^ p)) := by ring
    _ = 9 * 10 ^ (10 * 10 ^ p) := by rw [h]
    _ = 9 * MM p := rfl

/-! ### Consecutive pairs -/

theorem family (p : ℕ) (hp : 4 ≤ p) : term (KK p) ∧ term (KK p + 1) := by
  have hs1 : dd p ≤ 9 * MM p := dd_le9MM p hp
  have hz : 1 ≤ (10 : ℕ) ^ p := ten_pow_pos p
  have hde : dd p = ee p + 1 := by
    show 90 * 10 ^ p + 19 = 90 * 10 ^ p + 18 + 1
    omega
  have hkd : KK p + dd p = 9 * MM p := by
    show 9 * MM p - dd p + dd p = 9 * MM p
    exact Nat.sub_add_cancel hs1
  have h1 : KK p + 1 + ee p = 9 * MM p := by omega
  have hAA : 0 < AA p := by
    show WW p + MM p * 80 > 0
    nlinarith [ten_pow_pos (10 * 10 ^ p)]
  have hAAo : 0 < AAo p := by
    show WWo p + MM p * 80 > 0
    nlinarith [ten_pow_pos (10 * 10 ^ p)]
  have hK2 : dsum (KK p * KK p) = dd p := by
    rw [sq_KK p hp]
    show dsum (dd p * dd p + 10 ^ (10 * 10 ^ p) * AA p) = dd p
    rw [dsum_add_pow_mul (dd2_lt_MM p hp) hAA, dsum_dd2 p hp, dsum_AA p hp]
    show 28 + (9 * (10 * 10 ^ p) - 9) = 90 * 10 ^ p + 19
    ring_nf
    omega
  have hK2b : dsum ((KK p + 1) * (KK p + 1)) = ee p := by
    rw [sq_KK1 p hp]
    show dsum (ee p * ee p + 10 ^ (10 * 10 ^ p) * AAo p) = ee p
    rw [dsum_add_pow_mul (ee2_lt_MM p hp) hAAo, dsum_ee2 p hp, dsum_AAo p hp]
    show 27 + (9 * (10 * 10 ^ p) - 9) = 90 * 10 ^ p + 18
    ring_nf
    omega
  refine ⟨⟨RR p, ?_⟩, ⟨RR p, ?_⟩⟩
  · simp only [Nat.pow_two]
    show KK p + dsum (KK p * KK p) = RR p * RR p
    rw [hK2, hkd, sq_RR]
  · simp only [Nat.pow_two]
    show KK p + 1 + dsum ((KK p + 1) * (KK p + 1)) = RR p * RR p
    rw [hK2b, h1, sq_RR]

/-! ### Infinitely many of them -/

private lemma KK_lt (q : ℕ) : KK (q + 4) < KK (q + 5) := by
  have h1 : dd (q + 4) ≤ MM (q + 4) := dd_le_MM (q + 4) (by omega)
  have h2 : dd (q + 5) ≤ MM (q + 5) := dd_le_MM (q + 5) (by omega)
  have hM1 : 1 ≤ MM (q + 4) := ten_pow_pos _
  have hM2 : 1 ≤ MM (q + 5) := ten_pow_pos _
  have h3 : 9 * MM (q + 4) ≤ MM (q + 5) := by
    show 9 * 10 ^ (10 * 10 ^ (q + 4)) ≤ 10 ^ (10 * 10 ^ (q + 5))
    have he : q + 5 = (q + 4) + 1 := by omega
    have hpow : (10 : ℕ) ^ (q + 5) = 10 * 10 ^ (q + 4) := by
      rw [he, Nat.pow_succ]
      ring
    have hq : 1 ≤ (10 : ℕ) ^ (q + 4) := ten_pow_pos _
    have hexp : 10 * 10 ^ (q + 4) + 1 ≤ 10 * 10 ^ (q + 5) := by omega
    have hb : 1 ≤ (10 : ℕ) ^ (10 * 10 ^ (q + 4)) := ten_pow_pos _
    calc 9 * 10 ^ (10 * 10 ^ (q + 4)) ≤ 10 * 10 ^ (10 * 10 ^ (q + 4)) := by omega
      _ = 10 ^ (10 * 10 ^ (q + 4) + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      _ ≤ 10 ^ (10 * 10 ^ (q + 5)) := Nat.pow_le_pow_right (by norm_num) hexp
  have h4 : KK (q + 4) < 9 * MM (q + 4) := by
    show 9 * MM (q + 4) - dd (q + 4) < 9 * MM (q + 4)
    have hd : 0 < dd (q + 4) := by
      show 0 < 90 * 10 ^ (q + 4) + 19
      omega
    refine Nat.sub_lt (by nlinarith [hM1] : 0 < 9 * MM (q + 4)) hd
  have h5 : MM (q + 5) ≤ KK (q + 5) := by
    show MM (q + 5) ≤ 9 * MM (q + 5) - dd (q + 5)
    have h6 : MM (q + 5) + dd (q + 5) ≤ MM (q + 5) + MM (q + 5) := Nat.add_le_add_left h2 _
    omega
  omega

private lemma KK_step {p : ℕ} (hp : 4 ≤ p) : KK p < KK (p + 1) := by
  have hex : ∃ q, p = q + 4 := ⟨p - 4, by omega⟩
  rcases hex with ⟨q, rfl⟩
  exact KK_lt q

private lemma KK_le' : ∀ b : ℕ, ∀ a : ℕ, 4 ≤ a → a ≤ b → KK a ≤ KK b := by
  intro b
  induction b with
  | zero =>
      intro a ha hb
      omega
  | succ b ih =>
      intro a ha hb
      rcases Nat.lt_or_ge a (b + 1) with h1 | h1
      · have h2 := ih a ha (by omega)
        have h3 : KK b < KK (b + 1) := KK_step (by omega)
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt h2 h3)
      · have : a = b + 1 := by omega
        subst this
        exact Nat.le_refl _

private lemma KK4_inj : Function.Injective (fun q : ℕ => KK (q + 4)) := by
  intro a b hab
  have hab' : KK (a + 4) = KK (b + 4) := hab
  rcases Nat.lt_trichotomy a b with h | h | h
  · have h1 : KK (a + 4) ≤ KK (b + 3) := KK_le' (b + 3) (a + 4) (by omega) (by omega)
    have h2 : KK (b + 3) < KK (b + 4) := KK_step (by omega)
    omega
  · exact h
  · have h1 : KK (b + 4) ≤ KK (a + 3) := KK_le' (a + 3) (b + 4) (by omega) (by omega)
    have h2 : KK (a + 3) < KK (a + 4) := KK_step (by omega)
    omega

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a362069.main := by
  have hinf : (Set.range (fun q : ℕ => OMA.Aux.KK (q + 4))).Infinite :=
    Set.infinite_range_of_injective OMA.Aux.KK4_inj
  refine Set.Infinite.mono ?_ hinf
  intro y hy
  rcases hy with ⟨q, rfl⟩
  exact OMA.Aux.family (q + 4) (by omega)
```
