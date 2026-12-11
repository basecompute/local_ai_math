# 075 · V Tree -- Continued Fraction Expansion, Stern-Brocot Tree, Minkowski's $?(x)$ Function In Binary: Exponentially Faster

- **Problem id:** `arxiv-2008.08020` · **Tier:** hard · **Source:** arXiv abstracts — https://arxiv.org/abs/2008.08020
- **lefttosolve.com:** https://lefttosolve.com/p/arxiv-2008.08020 (open at launch; first solved there 2026-11-27; reference proof 191 lines)
- **Exactly what the model saw:** [`problems/hard/075-arxiv-2008.08020/`](../../../problems/hard/075-arxiv-2008.08020/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

We also define the binary version of Minkowski's question mark function, $?_V$, and conjecture that it has no derivative at rational points (for the original, $?'(x)=0, x\in Q$).

The Stern-Brocot tree and Minkowki's question mark function $?(x)$ (or Conway's box function) are related to the continued fraction expansion of numbers from Q with unary encoding of the partial denominators. We first define binary encodings $C_I, C_{II}$ of the natural numbers, adapted to the Gauß-Kuz'min measure for the distribution of partial denominators. We then define the V$_1$ tree as analogue to the Stern-Brocot tree, using the binary encondings $C_I, C_{II}$. We shall see that all numbers with denominator $q$ are present in the first $3.44\log_2(q)$ levels, instead of $1/q$ appearing in level $q$ in the Stern-Brocot tree. The extension of the V$_1$ tree, the V tree, covers all numbers from Q exactly once. We also define the binary version of Minkowski's question mark function, $?_V$, and conjecture that it has no derivative at rational points (for the original, $?'(x)=0, x\in Q$).

## Lean target

`OMA.S_arxiv_2008_08020.main` in `OMAStatements.S_arxiv_2008_08020`:

```lean
theorem main : ∀ F : ℝ → ℝ, Encodes F → ∀ p q : ℕ, 0 < p → p < q →
    ¬ DifferentiableAt ℝ F ((p:ℝ)/q)
```

## Outcome

**Solved** on attempt 1 of 3 (215,087 output tokens, proof).

Totals over all attempts: 1 attempt(s), 215,087 output tokens, 14,535,061 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 215,087 | 302,694 | 14,535,061 | 97 | 102 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_arxiv_2008_08020
import Mathlib

namespace OMA.Aux

open OMA.S_arxiv_2008_08020 Filter
open scoped Topology

section Basic

lemma cf_nil (x : ℝ) : cf [] x = x := rfl
lemma cf_cons (a b : ℕ) (l : List (ℕ × ℕ)) (x : ℝ) :
    cf ((a, b) :: l) x = 1 / ((a : ℝ) + 1 + 1 / ((b : ℝ) + 1 + cf l x)) := rfl
lemma code_nil (y : ℝ) : code [] y = y := rfl
lemma code_cons (a b : ℕ) (l : List (ℕ × ℕ)) (y : ℝ) :
    code ((a, b) :: l) y =
      ((bitsI (a + 1) : ℝ) + ((bitsII (b + 1) : ℝ) + code l y) / (denom (b + 1) : ℝ)) /
        (denom (a + 1) : ℝ) := rfl

lemma denom_pos (d : ℕ) : 0 < (denom d : ℝ) := by
  unfold denom
  positivity

lemma cf_append (l1 l2 : List (ℕ × ℕ)) (x : ℝ) : cf (l1 ++ l2) x = cf l1 (cf l2 x) := by
  induction l1 with
  | nil => rw [List.nil_append, cf_nil]
  | cons ah al ih =>
    cases ah with
    | mk a b => simp only [List.cons_append, cf_cons, ih]

lemma code_append (l1 l2 : List (ℕ × ℕ)) (y : ℝ) : code (l1 ++ l2) y = code l1 (code l2 y) := by
  induction l1 with
  | nil => rw [List.nil_append, code_nil]
  | cons ah al ih =>
    cases ah with
    | mk a b => simp only [List.cons_append, code_cons, ih]

end Basic

section Mobius

private lemma cf_step_eq (a b c d A B C D u v x : ℝ)
    (hA : A = a + (v + 1) * c) (hB : B = b + (v + 1) * d)
    (hC : C = c + (u + 1) * A) (hD : D = d + (u + 1) * B)
    (hx : 0 ≤ x) (hd : 0 < d) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    1 / (u + 1 + 1 / (v + 1 + (a * x + b) / (c * x + d))) = (A * x + B) / (C * x + D) := by
  have hc1 : c * x + d ≠ 0 := by nlinarith
  have hA0 : 0 ≤ A := by nlinarith
  have hB0 : 0 < B := by nlinarith
  have hA1 : A * x + B ≠ 0 := by nlinarith
  have hC0 : 0 ≤ C := by nlinarith
  have hD0 : 0 < D := by nlinarith
  have h3 : v + 1 + (a * x + b) / (c * x + d) = (A * x + B) / (c * x + d) := by
    field_simp
    rw [hA, hB]
    ring
  have h4 : 1 / (v + 1 + (a * x + b) / (c * x + d)) = (c * x + d) / (A * x + B) := by
    rw [h3]
    field_simp
  have h6 : u + 1 + (c * x + d) / (A * x + B) = (C * x + D) / (A * x + B) := by
    field_simp
    rw [hC, hD, hA, hB]
    ring
  rw [h4, h6]
  field_simp

private lemma code_step_eq (I J Dv Du B D y : ℝ) (hD : D ≠ 0) (hDv : Dv ≠ 0) (hDu : Du ≠ 0) :
    (I + (J + (y + B) / D) / Dv) / Du = (y + (B + D * (J + I * Dv))) / (Du * Dv * D) := by
  field_simp
  ring

lemma cf_mobius (l : List (ℕ × ℕ)) :
    ∃ a b c d : ℝ, (∀ x, 0 ≤ x → cf l x = (a * x + b) / (c * x + d)) ∧
      a * d - b * c = 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < d := by
  induction l with
  | nil =>
    refine ⟨1, 0, 0, 1, fun x _ => by simp [cf_nil], by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  | cons ah al ih =>
    cases ah with
    | mk u v =>
      obtain ⟨a, b, c, d, h, hdet, ha, hb, hc, hd⟩ := ih
      set A := a + ((v : ℝ) + 1) * c with hA
      set B := b + ((v : ℝ) + 1) * d with hB
      set C := c + ((u : ℝ) + 1) * A with hC
      set D := d + ((u : ℝ) + 1) * B with hD
      have hA0 : 0 ≤ A := by nlinarith
      have hB0 : 0 < B := by nlinarith
      have hC0 : 0 ≤ C := by nlinarith
      have hD0 : 0 < D := by nlinarith
      refine ⟨A, B, C, D, ?_, ?_, hA0, le_of_lt hB0, hC0, hD0⟩
      · intro x hx
        rw [cf_cons, h x hx]
        exact cf_step_eq a b c d A B C D (u : ℝ) (v : ℝ) x hA hB hC hD hx hd hc ha hb
          (Nat.cast_nonneg u) (Nat.cast_nonneg v)
      · rw [hC, hD, hA, hB]
        nlinarith

lemma code_affine (l : List (ℕ × ℕ)) :
    ∃ B D : ℝ, (∀ y, 0 ≤ y → code l y = (y + B) / D) ∧ 0 ≤ B ∧ 0 < D := by
  induction l with
  | nil => exact ⟨0, 1, fun y _ => by rw [code_nil]; simp, le_refl 0, one_pos⟩
  | cons ah al ih =>
    cases ah with
    | mk u v =>
      obtain ⟨B, D, h, hB, hD⟩ := ih
      set I := (bitsI (u + 1) : ℝ)
      set J := (bitsII (v + 1) : ℝ)
      set Dv := (denom (v + 1) : ℝ)
      set Du := (denom (u + 1) : ℝ)
      have hDv0 : 0 < Dv := denom_pos (v + 1)
      have hDu0 : 0 < Du := denom_pos (u + 1)
      refine ⟨B + D * (J + I * Dv), Du * Dv * D, ?_, ?_, ?_⟩
      · intro y hy
        rw [code_cons, h y hy]
        exact code_step_eq I J Dv Du B D y (ne_of_gt hD) (ne_of_gt hDv0) (ne_of_gt hDu0)
      · positivity
      · positivity

private lemma sub_div_eq (a b c d x : ℝ) (h1 : c * x + d ≠ 0) (h2 : d ≠ 0)
    (h3 : a * d - b * c = 1) :
    (a * x + b) / (c * x + d) - b / d = x / (d * (c * x + d)) := by
  have h4 : (a * x + b) / (c * x + d) - b / d =
      ((a * x + b) * d - b * (c * x + d)) / ((c * x + d) * d) := by
    rw [div_sub_div (a * x + b) b h1 h2, mul_comm b (c * x + d)]
  have h5 : (a * x + b) * d - b * (c * x + d) = x * (a * d - b * c) := by ring
  rw [h4, h5, h3, mul_one, mul_comm]

end Mobius

section Addr

private lemma frac_eq (p q d r d2 s w : ℝ) (hp : 0 < p) (hr : 0 < r) (hd : 0 ≤ d)
    (h1 : q = d * p + r) (h2 : p = d2 * r + s) (h3 : r * w = s) :
    1 / (d + 1 / (d2 + w)) = p / q := by
  have h4 : p = r * (d2 + w) := by
    rw [h2, ← h3]
    ring
  have hr' : r ≠ 0 := ne_of_gt hr
  have hp' : p ≠ 0 := ne_of_gt hp
  have hw : d2 + w ≠ 0 := by
    intro h
    rw [h, mul_zero] at h4
    exact hp' h4
  have hq : q ≠ 0 := by nlinarith
  have h5 : 1 / (d2 + w) = r / p := by
    rw [h4]
    field_simp
  calc 1 / (d + 1 / (d2 + w)) = 1 / (d + r / p) := by rw [h5]
    _ = 1 / ((d * p + r) / p) := by rw [show d + r / p = (d * p + r) / p from by field_simp]
    _ = 1 / (q / p) := by rw [h1]
    _ = p / q := by field_simp

private lemma frac_eq0 (p q d : ℝ) (hp : 0 < p) (hd : 0 < d) (h1 : q = d * p) : 1 / d = p / q := by
  rw [h1]
  field_simp

private theorem exists_addr_aux :
    ∀ q : ℕ, ∀ p : ℕ, 0 < p → p < q → ∃ l : List (ℕ × ℕ), cf l 0 = (p : ℝ) / q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro p hp hpq
    set d := q / p with hd
    set r := q % p with hr
    have hdp : 1 ≤ d := Nat.div_pos (by omega : p ≤ q) (by omega : 0 < p)
    have hdr : r < p := Nat.mod_lt q (by omega : 0 < p)
    have hqd : q = d * p + r := by
      rw [hd, hr]
      have h1 : q % p + p * (q / p) = q := Nat.mod_add_div q p
      have h2 : p * (q / p) = q / p * p := Nat.mul_comm p (q / p)
      omega
    have hdq : (q : ℝ) = (d : ℝ) * (p : ℝ) + (r : ℝ) := by exact_mod_cast hqd
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    by_cases hz : r = 0
    · have hqp : q = d * p := by
        rw [hz] at hqd
        omega
      have hd2 : 2 ≤ d := by
        rcases Nat.eq_or_lt_of_le hdp with h | h
        · rw [← h, Nat.one_mul] at hqp
          omega
        · omega
      use [(d - 2, 0)]
      rw [cf_cons, cf_nil]
      have h1 : ((d - 2 : ℕ) : ℝ) + 1 + 1 / (((0 : ℕ) : ℝ) + 1 + (0 : ℝ)) = (d : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ d)]
        norm_num
        linarith
      rw [h1]
      exact frac_eq0 (p := (p : ℝ)) (q := (q : ℝ)) (d := (d : ℝ)) hp0
        (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hqp)
    · set d2 := p / r with hd2
      set s := p % r with hs
      have hd2p : 1 ≤ d2 := Nat.div_pos (by omega : r ≤ p) (by omega : 0 < r)
      have hsr : s < r := Nat.mod_lt p (by omega : 0 < r)
      have hdp2 : (p : ℝ) = (d2 : ℝ) * (r : ℝ) + (s : ℝ) := by
        have : (p : ℕ) = d2 * r + s := by
          rw [hd2, hs]
          have h1 : p % r + r * (p / r) = p := Nat.mod_add_div p r
          have h2 : r * (p / r) = p / r * r := Nat.mul_comm r (p / r)
          omega
        exact_mod_cast this
      have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
      by_cases hs0 : s = 0
      · use [(d - 1, d2 - 1)]
        rw [cf_cons, cf_nil]
        have h1 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ d)]
          ring
        have h2 : ((d2 - 1 : ℕ) : ℝ) + 1 + (0 : ℝ) = (d2 : ℝ) + (0 : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ d2)]
          ring
        rw [h1, h2]
        have h3 : (r : ℝ) * (0 : ℝ) = (s : ℝ) := by
          rw [hs0]
          ring
        exact frac_eq (p := (p : ℝ)) (q := (q : ℝ)) (d := (d : ℝ)) (r := (r : ℝ))
          (d2 := (d2 : ℝ)) (s := (s : ℝ)) (w := (0 : ℝ)) hp0 hr0 hd0 hdq hdp2 h3
      · obtain ⟨l, hl⟩ := ih r (by omega) s (by omega) (by omega)
        use ((d - 1, d2 - 1) :: l)
        rw [cf_cons]
        have h1 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ d)]
          ring
        have h2 : ((d2 - 1 : ℕ) : ℝ) + 1 = (d2 : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ d2)]
          ring
        rw [h1, h2]
        have h3 : (r : ℝ) * (cf l 0) = (s : ℝ) := by
          rw [hl]
          field_simp
        exact frac_eq (p := (p : ℝ)) (q := (q : ℝ)) (d := (d : ℝ)) (r := (r : ℝ))
          (d2 := (d2 : ℝ)) (s := (s : ℝ)) (w := cf l 0) hp0 hr0 hd0 hdq hdp2 h3

theorem exists_addr (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    ∃ l : List (ℕ × ℕ), cf l 0 = (p : ℝ) / q := exists_addr_aux q p hp hpq

end Addr

section Numeric

private noncomputable def Tfun (m : ℕ) : ℝ := (1 : ℝ) / ((m : ℝ) + 2)
private noncomputable def Cfun (m : ℕ) : ℝ := (bitsI (m + 1) : ℝ) / (denom (m + 1) : ℝ)
private noncomputable def Rfun (m : ℕ) : ℝ := Cfun m / Tfun m

lemma bits_two : bitsII 1 = 0 := by decide

lemma hcm (m : ℕ) : code [(m, 0)] (0 : ℝ) = Cfun m := by
  rw [code_cons, code_nil, Cfun]
  have h1 : (bitsII (0 + 1) : ℝ) = 0 := by rw [bits_two]; norm_num
  have h2 : (denom (0 + 1) : ℝ) = 2 := by norm_cast
  rw [h1, h2]
  norm_num

lemma htm (m : ℕ) : cf [(m, 0)] (0 : ℝ) = Tfun m := by
  rw [cf_cons, cf_nil, Tfun]
  norm_num
  ring

lemma Tfun_pos (m : ℕ) : 0 < Tfun m := by
  rw [Tfun]
  positivity

lemma Tfun_nonneg (m : ℕ) : 0 ≤ Tfun m := (Tfun_pos m).le

lemma Cfun_nonneg (m : ℕ) : 0 ≤ Cfun m := by
  rw [Cfun]
  positivity

lemma tendsto_half : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma tendsto_quarter : Tendsto (fun n : ℕ => ((1 : ℝ) / 4) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma half_pow (n : ℕ) : ((1 : ℝ) / 2) ^ n = 1 / (2 : ℝ) ^ n := by
  rw [div_pow]
  norm_num

lemma tendsto_tA : Tendsto (fun k : ℕ => Tfun (2 ^ k - 1)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + (2 : ℝ) ^ k) atTop atTop :=
    tendsto_const_nhds.add_atTop h0
  have h2 : (fun k : ℕ => Tfun (2 ^ k - 1)) = (fun k : ℕ => ((1 : ℝ) + (2 : ℝ) ^ k)⁻¹) := by
    funext k
    show (1 : ℝ) / (((2 ^ k - 1 : ℕ) : ℝ) + 2) = ((1 + (2 : ℝ) ^ k))⁻¹
    have h : (((2 ^ k - 1 : ℕ) : ℝ) + 2) = (1 : ℝ) + (2 : ℝ) ^ k := by
      have h' : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
        norm_cast
      rw [h']
      ring
    rw [h, one_div]
  rw [h2]
  exact tendsto_inv_atTop_zero.comp h1

lemma tendsto_tB : Tendsto (fun j : ℕ => Tfun (3 * 2 ^ j - 1)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h1 : Tendsto (fun j : ℕ => (3 : ℝ) * (2 : ℝ) ^ j) atTop atTop :=
    h0.const_mul_atTop (by norm_num)
  have h2 : Tendsto (fun j : ℕ => (1 : ℝ) + (3 : ℝ) * (2 : ℝ) ^ j) atTop atTop :=
    tendsto_const_nhds.add_atTop h1
  have h3 : (fun j : ℕ => Tfun (3 * 2 ^ j - 1)) =
      (fun j : ℕ => ((1 : ℝ) + (3 : ℝ) * (2 : ℝ) ^ j)⁻¹) := by
    funext j
    show (1 : ℝ) / (((3 * 2 ^ j - 1 : ℕ) : ℝ) + 2) = ((1 + (3 : ℝ) * (2 : ℝ) ^ j))⁻¹
    have h : (((3 * 2 ^ j - 1 : ℕ) : ℝ) + 2) = (1 : ℝ) + (3 : ℝ) * (2 : ℝ) ^ j := by
      have h' : ((3 * 2 ^ j - 1 : ℕ) : ℝ) = (3 : ℝ) * (2 : ℝ) ^ j - 1 := by
        rw [Nat.cast_sub (show (1 : ℕ) ≤ 3 * 2 ^ j by
          calc (1 : ℕ) ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
            _ ≤ 3 * 2 ^ j := Nat.le_mul_of_pos_left _ (by norm_num : (0 : ℕ) < 3))]
        push_cast
        ring
      rw [h']
      ring
    rw [h, one_div]
  rw [h3]
  exact tendsto_inv_atTop_zero.comp h2

lemma powA1 (k : ℕ) : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
  rw [pow_succ]
  ring

lemma powA2 (k : ℕ) : (2 : ℝ) ^ (2 * k + 1) = 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
  have e : 2 * k + 1 = k + k + 1 := by omega
  rw [e, pow_add, pow_add, pow_one]
  ring

lemma bitsI_two_pow (k : ℕ) : bitsI (2 ^ k) = 2 ^ (k + 1) - 1 := by
  unfold bitsI
  rw [Nat.log_pow (by norm_num : 1 < 2) k]
  have h : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 3 * 2 ^ k - 1 - 2 ^ k = 2 * 2 ^ k - 1 := by omega
  have h3 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

lemma denom_two_pow (k : ℕ) : denom (2 ^ k) = 2 ^ (2 * k + 1) := by
  unfold denom
  rw [Nat.log_pow (by norm_num : 1 < 2) k]

lemma RA (k : ℕ) : Rfun (2 ^ k - 1) = 1 + ((1 : ℝ) / 2) ^ (k + 1) - ((1 : ℝ) / 2) ^ (2 * k + 1) := by
  have hP : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h1 : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel hP
  have h2 : (((2 ^ k - 1 : ℕ) : ℝ) + 2) = (2 : ℝ) ^ k + 1 := by
    have : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
      rw [Nat.cast_sub hP]
      norm_cast
    rw [this]
    ring
  have h3 : (bitsI (2 ^ k) : ℝ) = (2 : ℝ) ^ (k + 1) - 1 := by
    rw [bitsI_two_pow, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
    norm_cast
  have h4 : (denom (2 ^ k) : ℝ) = (2 : ℝ) ^ (2 * k + 1) := by
    rw [denom_two_pow]
    norm_cast
  have p3 : ((1 : ℝ) / 2) ^ (k + 1) = 1 / (2 * (2 : ℝ) ^ k) := by
    rw [half_pow, powA1]
  have p4 : ((1 : ℝ) / 2) ^ (2 * k + 1) = 1 / (2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
    rw [half_pow, powA2]
  have hx : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  have hx1 : ((2 : ℝ) ^ k) + 1 ≠ 0 := by nlinarith
  unfold Rfun Cfun Tfun
  rw [h1, h2, h3, h4, powA1, powA2, p3, p4]
  field_simp
  ring

lemma log_three (j : ℕ) : Nat.log 2 (3 * 2 ^ j) = j + 1 := by
  refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
  · rw [Nat.mul_comm]
    have : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
    rw [this]
    exact Nat.mul_le_mul_left (2 ^ j) (by norm_num : 2 ≤ 3)
  · rw [Nat.mul_comm]
    have hp : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
    have : (2 : ℕ) ^ (j + 2) = 2 ^ j * 4 := by
      rw [show j + 2 = (j + 1) + 1 by omega, Nat.pow_succ, hp]
      ring
    rw [this]
    exact Nat.mul_lt_mul_of_pos_left (by norm_num : 3 < 4)
      (Nat.pow_pos (by norm_num : (0 : ℕ) < 2))

lemma bitsI_three (j : ℕ) : bitsI (3 * 2 ^ j) = 3 * 2 ^ j - 1 := by
  unfold bitsI
  rw [log_three]
  have h : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_pow _ _ (by norm_num)
  omega

lemma denom_three (j : ℕ) : denom (3 * 2 ^ j) = 2 ^ (2 * j + 3) := by
  unfold denom
  rw [log_three]
  congr 1

lemma powB1 (j : ℕ) : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
  rw [pow_succ]
  ring

lemma powB2 (j : ℕ) : (2 : ℝ) ^ (2 * j + 3) = 8 * ((2 : ℝ) ^ j * (2 : ℝ) ^ j) := by
  have e : 2 * j + 3 = j + j + 3 := by omega
  rw [e, pow_add, pow_add]
  have h3 : (2 : ℝ) ^ 3 = 8 := by norm_num
  rw [h3]
  ring

lemma RB (j : ℕ) : Rfun (3 * 2 ^ j - 1) = (9 : ℝ) / 8 - ((1 : ℝ) / 2) ^ (2 * j + 3) := by
  have hP : 1 ≤ (3 : ℕ) * 2 ^ j := by
    calc (1 : ℕ) ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
      _ ≤ 3 * 2 ^ j := Nat.le_mul_of_pos_left _ (by norm_num : (0 : ℕ) < 3)
  have h1 : (3 * 2 ^ j - 1) + 1 = 3 * 2 ^ j := Nat.sub_add_cancel hP
  have h2 : (((3 * 2 ^ j - 1 : ℕ) : ℝ) + 2) = (3 : ℝ) * (2 : ℝ) ^ j + 1 := by
    have : ((3 * 2 ^ j - 1 : ℕ) : ℝ) = (3 : ℝ) * (2 : ℝ) ^ j - 1 := by
      rw [Nat.cast_sub hP]
      push_cast
      ring
    rw [this]
    ring
  have h3 : (bitsI (3 * 2 ^ j) : ℝ) = (3 : ℝ) * (2 : ℝ) ^ j - 1 := by
    rw [bitsI_three, Nat.cast_sub hP]
    norm_cast
  have h4 : (denom (3 * 2 ^ j) : ℝ) = (2 : ℝ) ^ (2 * j + 3) := by
    rw [denom_three]
    norm_cast
  have p3 : ((1 : ℝ) / 2) ^ (2 * j + 3) = 1 / (8 * ((2 : ℝ) ^ j * (2 : ℝ) ^ j)) := by
    rw [half_pow, powB2]
  have hx : ((2 : ℝ) ^ j) ≠ 0 := by positivity
  have hx1 : (3 : ℝ) * (2 : ℝ) ^ j + 1 ≠ 0 := by nlinarith
  have hx2 : (8 : ℝ) * ((2 : ℝ) ^ j * (2 : ℝ) ^ j) ≠ 0 := by positivity
  unfold Rfun Cfun Tfun
  rw [h1, h2, h3, h4, p3]
  rw [show (2 : ℝ) ^ (2 * j + 3) = 8 * ((2 : ℝ) ^ j * (2 : ℝ) ^ j) from powB2 j]
  field_simp
  ring

private lemma qpow (k : ℕ) : ((1 : ℝ) / 4) ^ k = ((1 : ℝ) / 2) ^ (2 * k) := by
  rw [show ((1 : ℝ) / 4) = ((1 : ℝ) / 2) ^ 2 by norm_num, ← pow_mul]

lemma tendsto_RA : Tendsto (fun k : ℕ => Rfun (2 ^ k - 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1)) atTop (𝓝 0) := by
    have e : (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1)) =
        (fun k : ℕ => ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ k) := by
      funext k
      rw [pow_succ]
      ring
    rw [e]
    have hh := Tendsto.const_mul ((1 : ℝ) / 2) tendsto_half
    rw [mul_zero] at hh
    exact hh
  have h2 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ (2 * k + 1)) atTop (𝓝 0) := by
    have e : (fun k : ℕ => ((1 : ℝ) / 2) ^ (2 * k + 1)) =
        (fun k : ℕ => ((1 : ℝ) / 2) * ((1 : ℝ) / 4) ^ k) := by
      funext k
      rw [show (2 * k + 1 : ℕ) = 2 * k + 1 from rfl, pow_add, ← qpow, pow_one]
      ring
    rw [e]
    have hh := Tendsto.const_mul ((1 : ℝ) / 2) tendsto_quarter
    rw [mul_zero] at hh
    exact hh
  have h3 : Tendsto (fun k : ℕ => (1 : ℝ) + ((1 : ℝ) / 2) ^ (k + 1) - ((1 : ℝ) / 2) ^ (2 * k + 1))
      atTop (𝓝 (1 + 0 - 0)) := (tendsto_const_nhds.add h1).sub h2
  rw [add_zero, sub_zero] at h3
  convert h3 using 1
  funext k
  exact RA k

lemma tendsto_RB : Tendsto (fun j : ℕ => Rfun (3 * 2 ^ j - 1)) atTop (𝓝 (9 / 8)) := by
  have h2 : Tendsto (fun j : ℕ => ((1 : ℝ) / 2) ^ (2 * j + 3)) atTop (𝓝 0) := by
    have e : (fun j : ℕ => ((1 : ℝ) / 2) ^ (2 * j + 3)) =
        (fun j : ℕ => ((1 : ℝ) / 8) * ((1 : ℝ) / 4) ^ j) := by
      funext j
      rw [show (2 * j + 3 : ℕ) = 3 + 2 * j by omega, pow_add, qpow]
      norm_num
    rw [e]
    have hh := Tendsto.const_mul ((1 : ℝ) / 8) tendsto_quarter
    rw [mul_zero] at hh
    exact hh
  have h3 : Tendsto (fun j : ℕ => (9 : ℝ) / 8 - ((1 : ℝ) / 2) ^ (2 * j + 3)) atTop (𝓝 (9 / 8 - 0)) :=
    tendsto_const_nhds.sub h2
  rw [sub_zero] at h3
  convert h3 using 1
  funext j
  exact RB j

end Numeric

theorem nondiff (F : ℝ → ℝ) (hF : Encodes F) (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (hdiff : DifferentiableAt ℝ F ((p : ℝ) / q)) : False := by
  obtain ⟨ds, hds⟩ := exists_addr p q hp hpq
  obtain ⟨a, b, c, d, hcf, hdet, ha, hb, hc, hd⟩ := cf_mobius ds
  obtain ⟨B, D, hcode, hB, hD⟩ := code_affine ds
  have hd0 : (0 : ℝ) < d := hd
  have hD0 : (0 : ℝ) < D := hD
  have hdn : d ≠ 0 := ne_of_gt hd0
  have hDn : D ≠ 0 := ne_of_gt hD0
  have hFseq : ∀ m : ℕ, F (cf ds (Tfun m)) = (Cfun m + B) / D := by
    intro m
    have h1 : cf ds (Tfun m) = cf (ds ++ [(m, 0)]) 0 := by
      rw [cf_append, htm]
    have h2 : code (ds ++ [(m, 0)]) 0 = code ds (Cfun m) := by
      rw [code_append, hcm]
    have h3 : F (cf (ds ++ [(m, 0)]) 0) = code (ds ++ [(m, 0)]) 0 := hF _
    rw [h1, h3, h2, hcode _ (Cfun_nonneg m)]
  have hF0 : F ((p : ℝ) / q) = B / D := by
    have h1 : F (cf ds 0) = code ds 0 := hF ds
    rw [hds] at h1
    rw [h1, hcode 0 (by norm_num)]
    ring
  have hFcf0 : F (cf ds 0) = B / D := by
    rw [hF ds, hcode 0 (by norm_num)]
    ring
  have hcfdiff : ∀ m : ℕ, cf ds (Tfun m) - cf ds 0 = Tfun m / (d * (c * Tfun m + d)) := by
    intro m
    have h1 : cf ds (Tfun m) = (a * Tfun m + b) / (c * Tfun m + d) := hcf _ (Tfun_nonneg m)
    have h2 : cf ds 0 = b / d := by
      have := hcf 0 (by norm_num)
      simpa using this
    rw [h1, h2, sub_div_eq a b c d (Tfun m)
      (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hc (Tfun_nonneg m)) hd0)) hdn hdet]
  have hdiffpos : ∀ m : ℕ, 0 < cf ds (Tfun m) - cf ds 0 := by
    intro m
    rw [hcfdiff m]
    exact div_pos (Tfun_pos m)
      (mul_pos hd0 (add_pos_of_nonneg_of_pos (mul_nonneg hc (Tfun_nonneg m)) hd0))
  have hne : ∀ m : ℕ, cf ds (Tfun m) ≠ cf ds 0 := by
    intro m h
    exact (hdiffpos m).ne' (sub_eq_zero.mpr h)
  have hquot : ∀ m : ℕ, (F (cf ds (Tfun m)) - F ((p : ℝ) / q)) /
      (cf ds (Tfun m) - (p : ℝ) / q) = Rfun m * (d * (c * Tfun m + d) / D) := by
    intro m
    have h1 : cf ds (Tfun m) - (p : ℝ) / q = cf ds (Tfun m) - cf ds 0 := by rw [hds]
    have h2 : F (cf ds (Tfun m)) - F ((p : ℝ) / q) = F (cf ds (Tfun m)) - F (cf ds 0) := by rw [hds]
    rw [h1, h2, hFseq, hFcf0, hcfdiff m]
    have h3 : (Cfun m + B) / D - B / D = Cfun m / D := by ring
    rw [h3, Rfun]
    have h4 : c * Tfun m + d ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hc (Tfun_nonneg m)) hd0)
    have h5 : d * (c * Tfun m + d) ≠ 0 := mul_ne_zero hdn h4
    have h6 : Tfun m ≠ 0 := ne_of_gt (Tfun_pos m)
    field_simp [hDn, h6, h5]
  let X : ℕ → ℝ := fun k => cf ds (Tfun (2 ^ k - 1))
  let Y : ℕ → ℝ := fun j => cf ds (Tfun (3 * 2 ^ j - 1))
  have hXlim : Tendsto X atTop (𝓝 ((p : ℝ) / q)) := by
    have ht : Tendsto (fun k : ℕ => Tfun (2 ^ k - 1)) atTop (𝓝 0) := tendsto_tA
    have hn : Tendsto (fun k : ℕ => a * Tfun (2 ^ k - 1) + b) atTop (𝓝 (a * 0 + b)) :=
      (ht.const_mul a).add tendsto_const_nhds
    have hden : Tendsto (fun k : ℕ => c * Tfun (2 ^ k - 1) + d) atTop (𝓝 (c * 0 + d)) :=
      (ht.const_mul c).add tendsto_const_nhds
    have h5 : Tendsto (fun k : ℕ => (a * Tfun (2 ^ k - 1) + b) / (c * Tfun (2 ^ k - 1) + d))
        atTop (𝓝 ((a * 0 + b) / (c * 0 + d))) :=
      hn.div hden (by rw [mul_zero, zero_add]; exact hdn)
    have h7 : (b : ℝ) / d = cf ds 0 := by
      have := hcf 0 (by norm_num)
      simpa using this.symm
    rw [mul_zero, zero_add, mul_zero, zero_add] at h5
    rw [h7] at h5
    rw [← hds]
    convert h5 using 1
    funext k
    show X k = (a * Tfun (2 ^ k - 1) + b) / (c * Tfun (2 ^ k - 1) + d)
    exact hcf _ (Tfun_nonneg (2 ^ k - 1))
  have hYlim : Tendsto Y atTop (𝓝 ((p : ℝ) / q)) := by
    have ht : Tendsto (fun j : ℕ => Tfun (3 * 2 ^ j - 1)) atTop (𝓝 0) := tendsto_tB
    have hn : Tendsto (fun j : ℕ => a * Tfun (3 * 2 ^ j - 1) + b) atTop (𝓝 (a * 0 + b)) :=
      (ht.const_mul a).add tendsto_const_nhds
    have hden : Tendsto (fun j : ℕ => c * Tfun (3 * 2 ^ j - 1) + d) atTop (𝓝 (c * 0 + d)) :=
      (ht.const_mul c).add tendsto_const_nhds
    have h5 : Tendsto (fun j : ℕ => (a * Tfun (3 * 2 ^ j - 1) + b) / (c * Tfun (3 * 2 ^ j - 1) + d))
        atTop (𝓝 ((a * 0 + b) / (c * 0 + d))) :=
      hn.div hden (by rw [mul_zero, zero_add]; exact hdn)
    have h7 : (b : ℝ) / d = cf ds 0 := by
      have := hcf 0 (by norm_num)
      simpa using this.symm
    rw [mul_zero, zero_add, mul_zero, zero_add] at h5
    rw [h7] at h5
    rw [← hds]
    convert h5 using 1
    funext j
    show Y j = (a * Tfun (3 * 2 ^ j - 1) + b) / (c * Tfun (3 * 2 ^ j - 1) + d)
    exact hcf _ (Tfun_nonneg (3 * 2 ^ j - 1))
  have hXne : ∀ k : ℕ, X k ≠ (p : ℝ) / q := by
    intro k
    show cf ds (Tfun (2 ^ k - 1)) ≠ (p : ℝ) / q
    rw [← hds]
    exact hne (2 ^ k - 1)
  have hYne : ∀ j : ℕ, Y j ≠ (p : ℝ) / q := by
    intro j
    show cf ds (Tfun (3 * 2 ^ j - 1)) ≠ (p : ℝ) / q
    rw [← hds]
    exact hne (3 * 2 ^ j - 1)
  have hf' : HasDerivAt F (deriv F ((p : ℝ) / q)) ((p : ℝ) / q) := hdiff.hasDerivAt
  have hsl : Tendsto (fun y : ℝ => (F y - F ((p : ℝ) / q)) / (y - (p : ℝ) / q))
      (𝓝[≠] ((p : ℝ) / q)) (𝓝 (deriv F ((p : ℝ) / q))) := by
    convert hf'.tendsto_slope using 1
    exact (slope_fun_def_field F ((p : ℝ) / q)).symm
  have hXe : ∀ᶠ k in atTop, X k ∈ ({(p : ℝ) / q} : Set ℝ)ᶜ :=
    Filter.eventually_atTop.mpr ⟨0, fun k _ => by simpa using hXne k⟩
  have hYe : ∀ᶠ j in atTop, Y j ∈ ({(p : ℝ) / q} : Set ℝ)ᶜ :=
    Filter.eventually_atTop.mpr ⟨0, fun j _ => by simpa using hYne j⟩
  have hXW : Tendsto X atTop (𝓝[≠] ((p : ℝ) / q)) :=
    tendsto_inf.2 ⟨hXlim, tendsto_principal.2 hXe⟩
  have hYW : Tendsto Y atTop (𝓝[≠] ((p : ℝ) / q)) :=
    tendsto_inf.2 ⟨hYlim, tendsto_principal.2 hYe⟩
  have hXslope : Tendsto (fun k : ℕ => (F (X k) - F ((p : ℝ) / q)) / (X k - (p : ℝ) / q))
      atTop (𝓝 (deriv F ((p : ℝ) / q))) := hsl.comp hXW
  have hYslope : Tendsto (fun j : ℕ => (F (Y j) - F ((p : ℝ) / q)) / (Y j - (p : ℝ) / q))
      atTop (𝓝 (deriv F ((p : ℝ) / q))) := hsl.comp hYW
  set g : ℝ → ℝ := fun t => d * (c * t + d) / D with hg
  have hgcont : Continuous g := by
    rw [hg]
    continuity
  have hg0 : g 0 = d * d / D := by
    rw [hg]
    norm_num
  have hgt : Tendsto (fun k : ℕ => g (Tfun (2 ^ k - 1))) atTop (𝓝 (d * d / D)) := by
    have h1 : Tendsto (fun k : ℕ => g (Tfun (2 ^ k - 1))) atTop (𝓝 (g 0)) :=
      (hgcont.tendsto 0).comp tendsto_tA
    rwa [hg0] at h1
  have hgA : Tendsto (fun k : ℕ => d * (c * Tfun (2 ^ k - 1) + d) / D) atTop (𝓝 (d * d / D)) := by
    have h3 : (fun k : ℕ => d * (c * Tfun (2 ^ k - 1) + d) / D) =
        (fun k : ℕ => g (Tfun (2 ^ k - 1))) := by
      funext k
      rfl
    rw [← h3]
    exact hgt
  have hgtB : Tendsto (fun j : ℕ => g (Tfun (3 * 2 ^ j - 1))) atTop (𝓝 (d * d / D)) := by
    have h1 : Tendsto (fun j : ℕ => g (Tfun (3 * 2 ^ j - 1))) atTop (𝓝 (g 0)) :=
      (hgcont.tendsto 0).comp tendsto_tB
    rw [hg0] at h1
    exact h1
  have hgB : Tendsto (fun j : ℕ => d * (c * Tfun (3 * 2 ^ j - 1) + d) / D) atTop (𝓝 (d * d / D)) := by
    have h3 : (fun j : ℕ => d * (c * Tfun (3 * 2 ^ j - 1) + d) / D) =
        (fun j : ℕ => g (Tfun (3 * 2 ^ j - 1))) := by
      funext j
      rfl
    rw [← h3]
    exact hgtB
  have hLA : Tendsto (fun k : ℕ => (F (X k) - F ((p : ℝ) / q)) / (X k - (p : ℝ) / q))
      atTop (𝓝 (1 * (d * d / D))) := by
    have h5 : Tendsto (fun k : ℕ => Rfun (2 ^ k - 1) * (d * (c * Tfun (2 ^ k - 1) + d) / D))
        atTop (𝓝 (1 * (d * d / D))) := tendsto_RA.mul hgA
    exact h5.congr (fun k => (hquot (2 ^ k - 1)).symm)
  have hLB : Tendsto (fun j : ℕ => (F (Y j) - F ((p : ℝ) / q)) / (Y j - (p : ℝ) / q))
      atTop (𝓝 ((9 / 8) * (d * d / D))) := by
    have h5 : Tendsto (fun j : ℕ => Rfun (3 * 2 ^ j - 1) * (d * (c * Tfun (3 * 2 ^ j - 1) + d) / D))
        atTop (𝓝 ((9 / 8) * (d * d / D))) := tendsto_RB.mul hgB
    exact h5.congr (fun j => (hquot (3 * 2 ^ j - 1)).symm)
  have hL : (d * d / D : ℝ) ≠ 0 := by positivity
  have h1 : deriv F ((p : ℝ) / q) = 1 * (d * d / D) := tendsto_nhds_unique hXslope hLA
  have h2 : deriv F ((p : ℝ) / q) = (9 / 8) * (d * d / D) := tendsto_nhds_unique hYslope hLB
  have h3 : (1 : ℝ) * (d * d / D) = (9 / 8) * (d * d / D) := h1.symm.trans h2
  have h4 : (8 : ℝ) = 9 := by
    have h5 := congrArg (fun t : ℝ => t / (d * d / D)) h3
    field_simp at h5
    exact h5
  exact absurd h4 (by norm_num)

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08020.main := by
  intro F hF p q hp hpq
  exact fun hdiff => OMA.Aux.nondiff F hF p q hp hpq hdiff
```
