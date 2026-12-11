# 076 · A099237: a(n) = Sum_{k=0..n} binomial(n*(n-k), k).

- **Problem id:** `oeis-a099237` · **Tier:** hard · **Source:** OEIS conjectures — https://oeis.org/A099237
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a099237 (open at launch; first solved there 2026-11-28; reference proof 211 lines)
- **Exactly what the model saw:** [`problems/hard/076-oeis-a099237/`](../../../problems/hard/076-oeis-a099237/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

From Peter Bala, Jan 19 2023: Conjectures: a(2^k) == 1 (mod 2^k) and a(3^k) == 1 (mod 3^(k+1)); a(p^k) == 1 (mod p^(k+1)) for all primes p >= 5. Let m be a positive integer. Similar recurrences may hold for the sequence whose n-th term is given by Sum_{k = 0..n} binomial(m*n*k, n-k). Cf. A359842.

## Lean target

`OMA.S_oeis_a099237.main` in `OMAStatements.S_oeis_a099237`:

```lean
theorem main :
    (∀ k : ℕ, 1 ≤ k → a (2 ^ k) ≡ 1 [MOD 2 ^ k]) ∧
    (∀ k : ℕ, 1 ≤ k → a (3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)]) ∧
    (∀ p k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k → a (p ^ k) ≡ 1 [MOD p ^ (k + 1)])
```

## Outcome

**Solved** on attempt 1 of 3 (120,260 output tokens, proof).

Totals over all attempts: 1 attempt(s), 120,260 output tokens, 5,327,507 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 120,260 | 176,442 | 5,327,507 | 63 | 62 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a099237
import Mathlib

/-!
Congruences for `a(n) = Σ_{k=0}^n binomial(n*(n-k), k)` (OEIS A099237).

Writing `a(p^k) - 1 = Σ_{j=1}^{p^k-1} C(p^k (p^k - j), j)` and decomposing `j = p^i * u`
(`p ∤ u`), the identity `j * C(N,j) = N * C(N-1,j-1)` with `N = p^{k+i} * A` shows each term is
divisible by `p^k`; this already gives `a(2^k) ≡ 1 (mod 2^k)`. For odd `p` the quotient
`c = C(N,j)/p^k` satisfies `u * c = A * C(N-1,j-1)`, and since `A ≡ -u (mod p)` while
`C(N-1,j-1) ≡ (-1)^{j-1} (mod p)` (Pascal + `p ∣ C(N,m)` for `1 ≤ m < p^k`), one gets
`c ≡ (-1)^j (mod p)`; summing over `1 ≤ j ≤ p^k - 1` the signs cancel pairwise, giving the extra
factor `p`.
-/

namespace OMA.Aux
open Finset Nat

/-- `j * C(N, j) = N * C(N-1, j-1)` for `1 ≤ j`, `1 ≤ N`. -/
lemma mul_choose_eq_mul (N j : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) :
    j * N.choose j = N * (N - 1).choose (j - 1) := by
  rcases Nat.lt_or_ge j (N + 1) with h | h
  · have := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
    rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hj] at this
    exact (Nat.mul_comm j _).trans this.symm
  · have h1 : N.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (N - 1).choose (j - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2, Nat.mul_zero, Nat.mul_zero]

/-- `p`-adic decomposition of `j` and `p^k - j`. -/
lemma decomp (p k j : ℕ) (hp : p.Prime) (_hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j < p ^ k) :
    ∃ i u A, j = p ^ i * u ∧ ¬ p ∣ u ∧ i < k ∧ 1 ≤ u ∧ p ^ k - j = p ^ i * A ∧
      A + u = p ^ (k - i) := by
  classical
  have hp1 : 1 < p := hp.one_lt
  set i := padicValNat p j with hi
  set u := divMaxPow j p with hu
  have hj : j = p ^ i * u := (Nat.pow_padicValNat_mul_divMaxPow p j).symm
  have hj0 : j ≠ 0 := by omega
  have hpu : ¬ p ∣ u := Nat.not_dvd_divMaxPow hp1 hj0
  have hit : i < k := by
    refine Nat.lt_of_not_le fun h => ?_
    have h2 : p ^ k ∣ j := dvd_trans (pow_dvd_pow p h) pow_padicValNat_dvd
    have := Nat.le_of_dvd (by omega : 0 < j) h2
    omega
  have hki : i ≤ k := Nat.le_of_lt hit
  have hiu : u < p ^ (k - i) := by
    have h1 : p ^ i * u < p ^ k := by rwa [← hj]
    have h2 : p ^ i * u < p ^ i * p ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hki]; exact h1
    exact Nat.lt_of_mul_lt_mul_left h2
  set A := p ^ (k - i) - u with hAdef
  have hA : p ^ k - j = p ^ i * A := by
    have h1 : p ^ i * A = p ^ i * p ^ (k - i) - p ^ i * u := Nat.mul_sub_left_distrib _ _ _
    rw [h1, ← pow_add, Nat.add_sub_cancel' hki, ← hj]
  have hu1 : 1 ≤ u := by
    have : u ≠ 0 := by intro h; rw [h, mul_zero] at hj; omega
    exact Nat.pos_iff_ne_zero.mpr this
  exact ⟨i, u, A, hj, hpu, hit, hu1, hA, Nat.sub_add_cancel (Nat.le_of_lt hiu)⟩

/-- If `p^k ∣ N`, `1 ≤ m < p^k`, then `p ∣ C(N, m)`. -/
lemma dvd_choose_aux (p k N m : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hN : p ^ k ∣ N)
    (hm1 : 1 ≤ m) (hmN : m < p ^ k) : p ∣ N.choose m := by
  classical
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0
    rw [Nat.choose_eq_zero_of_lt (by omega : (0 : ℕ) < m)]
    exact dvd_zero _
  · obtain ⟨i, u, A, hm, hpu, hit, hu1, hA, hAu⟩ := decomp p k m hp hk hm1 hmN
    obtain ⟨w, hw⟩ := hN
    have hN1 : 1 ≤ N := hN0
    have key := mul_choose_eq_mul N m hN1 hm1
    have hle : i ≤ k := Nat.le_of_lt hit
    have h2 : u * N.choose m = p ^ (k - i) * (w * (N - 1).choose (m - 1)) := by
      refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) ?_
      calc p ^ i * (u * N.choose m) = (p ^ i * u) * N.choose m := (mul_assoc _ _ _).symm
        _ = m * N.choose m := by rw [hm]
        _ = N * (N - 1).choose (m - 1) := key
        _ = (p ^ k * w) * (N - 1).choose (m - 1) := by rw [hw]
        _ = (p ^ i * p ^ (k - i) * w) * (N - 1).choose (m - 1) := by
          rw [show p ^ i * p ^ (k - i) = p ^ (i + (k - i)) from (pow_add p i (k - i)).symm,
            Nat.add_sub_cancel' hle]
        _ = p ^ i * (p ^ (k - i) * (w * (N - 1).choose (m - 1))) := by ring
    have h3 : p ^ (k - i) ∣ u * N.choose m := by rw [h2]; exact dvd_mul_right _ _
    have hc : Coprime (p ^ (k - i)) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left (k - i)
    have hpow : p ∣ p ^ (k - i) := by
      have : 1 ≤ k - i := by omega
      simpa using pow_dvd_pow p this
    exact dvd_trans hpow (hc.dvd_of_dvd_mul_left h3)

/-- `p^k ∣ N`, `m = p^i * u` with `p ∤ u`, `i ≤ k`, `1 ≤ m`, `1 ≤ N`. -/
lemma div_quot (p k i N m u A : ℕ) (hp : p.Prime) (hki : i ≤ k) (hm : m = p ^ i * u)
    (hu : ¬ p ∣ u) (hu1 : 1 ≤ u) (hN : N = p ^ k * A) (hN1 : 1 ≤ N) (hm1 : 1 ≤ m) :
    ∃ c, N.choose m = p ^ (k - i) * c ∧ u * c = A * (N - 1).choose (m - 1) := by
  have key := mul_choose_eq_mul N m hN1 hm1
  have h2 : u * N.choose m = p ^ (k - i) * (A * (N - 1).choose (m - 1)) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) ?_
    calc p ^ i * (u * N.choose m) = (p ^ i * u) * N.choose m := (mul_assoc _ _ _).symm
      _ = m * N.choose m := by rw [hm]
      _ = N * (N - 1).choose (m - 1) := key
      _ = (p ^ k * A) * (N - 1).choose (m - 1) := by rw [hN]
      _ = (p ^ i * p ^ (k - i) * A) * (N - 1).choose (m - 1) := by
        rw [show p ^ i * p ^ (k - i) = p ^ (i + (k - i)) from (pow_add p i (k - i)).symm,
          Nat.add_sub_cancel' hki]
      _ = p ^ i * (p ^ (k - i) * (A * (N - 1).choose (m - 1))) := by ring
  have hD : p ^ (k - i) ∣ u * N.choose m := by rw [h2]; exact dvd_mul_right _ _
  have hc : Coprime (p ^ (k - i)) u := (hp.coprime_iff_not_dvd.mpr hu).pow_left (k - i)
  obtain ⟨c, hc⟩ := hc.dvd_of_dvd_mul_left hD
  refine ⟨c, hc, ?_⟩
  refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (k - i)) ?_
  have h5 : p ^ (k - i) * (u * c) = u * N.choose m := by
    rw [← mul_assoc, mul_comm (p ^ (k - i)) u, mul_assoc, hc]
  rw [h5, h2]

/-- `C(M, m) ≡ (-1)^m (mod p)` when `p^k ∣ M+1`, `m < p^k`. -/
lemma choose_pred_neg_one (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    ∀ m : ℕ, ∀ M : ℕ, p ^ k ∣ M + 1 → m < p ^ k →
      ((M.choose m : ZMod p) = (-1 : ZMod p) ^ m) := by
  classical
  intro m
  induction m with
  | zero => intro M _ _; simp
  | succ m ih =>
    intro M hM hmn
    have h1 : p ∣ (M + 1).choose (m + 1) :=
      dvd_choose_aux p k (M + 1) (m + 1) hp hk hM (by omega) hmn
    have h2 : ((M + 1).choose (m + 1) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact h1
    have h3 := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_succ' M m)
    simp only [Nat.cast_add] at h3
    rw [h2] at h3
    have h4 : (M.choose (m + 1) : ZMod p) = -(M.choose m : ZMod p) :=
      (neg_eq_iff_add_eq_zero.mpr h3.symm).symm
    have h5 : (-1 : ZMod p) ^ (m + 1) = -(-1 : ZMod p) ^ m := by
      rw [pow_add, pow_one, mul_neg, mul_one]
    rw [h4, ih M hM (by omega)]
    exact h5.symm

/-- `p ^ k ∣ C(p^k * (p^k - j), j)` for `1 ≤ j < p^k`. -/
lemma pow_dvd_term (p k j : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j < p ^ k) :
    p ^ k ∣ (p ^ k * (p ^ k - j)).choose j := by
  obtain ⟨i, u, A, hj, hpu, hit, hu1, hA, hAu⟩ := decomp p k j hp hk hj1 hjk
  have hN : p ^ k * (p ^ k - j) = p ^ (k + i) * A := by
    rw [hA, ← mul_assoc, ← pow_add]
  have hN1 : 1 ≤ p ^ k * (p ^ k - j) := by
    have hpk : 1 ≤ p ^ k := pow_pos hp.pos k
    have : 1 ≤ p ^ k - j := by omega
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨c, hc, hcu⟩ :=
    div_quot p (k + i) i (p ^ k * (p ^ k - j)) j u A hp (Nat.le_add_left i k) hj hpu hu1 hN hN1 hj1
  rw [Nat.add_sub_cancel] at hc
  exact ⟨c, hc⟩

/-- `C(p^k * (p^k - j), j)`. -/
def cc (p k j : ℕ) : ℕ := (p ^ k * (p ^ k - j)).choose j

/-- `C(p^k * (p^k - j), j) / p^k`. -/
def qq (p k j : ℕ) : ℕ := cc p k j / p ^ k

lemma cc_eq_mul_qq (p k j : ℕ) (h : p ^ k ∣ cc p k j) : cc p k j = p ^ k * qq p k j :=
  (Nat.mul_div_cancel' h).symm

/-- For odd `p`, the quotient `qq p k j ≡ (-1)^j (mod p)`. -/
lemma quot_neg_one (p k j : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k) (hj1 : 1 ≤ j)
    (hjk : j < p ^ k) : ((qq p k j : ℕ) : ZMod p) = (-1 : ZMod p) ^ j := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  unfold qq cc
  obtain ⟨m, rfl⟩ : ∃ mm, j = mm + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
  obtain ⟨i, u, A, hj, hpu, hit, hu1, hA, hAu⟩ := decomp p k (m + 1) hp hk (by omega) (by omega)
  have hN : p ^ k * (p ^ k - (m + 1)) = p ^ (k + i) * A := by
    rw [hA, ← mul_assoc, ← pow_add]
  have hN1 : 1 ≤ p ^ k * (p ^ k - (m + 1)) := by
    have hpk : 1 ≤ p ^ k := pow_pos hp.pos k
    have : 1 ≤ p ^ k - (m + 1) := by omega
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨c, hc, hcu⟩ :=
    div_quot p (k + i) i (p ^ k * (p ^ k - (m + 1))) (m + 1) u A hp (Nat.le_add_left i k)
      hj hpu hu1 hN hN1 (by omega)
  rw [Nat.add_sub_cancel] at hc
  have hm1 : m + 1 - 1 = m := by omega
  rw [hm1] at hcu
  have hk0 : 0 < p ^ k := pow_pos hp.pos k
  have hcg : (p ^ k * (p ^ k - (m + 1))).choose (m + 1) / p ^ k = c :=
    Nat.div_eq_of_eq_mul_left hk0 (hc.trans (mul_comm _ _))
  rw [hcg]
  have huz : (u : ZMod p) ≠ 0 := by
    intro h; rw [ZMod.natCast_eq_zero_iff] at h; exact hpu h
  have hC : ((p ^ k * (p ^ k - (m + 1)) - 1).choose m : ZMod p) = (-1 : ZMod p) ^ m :=
    choose_pred_neg_one p k hp hk m (p ^ k * (p ^ k - (m + 1)) - 1)
      (by
        use p ^ k - (m + 1)
        rw [Nat.sub_add_cancel (by have := pow_pos hp.pos k; omega)])
      (by omega)
  have hAu' : (A : ZMod p) = -(u : ZMod p) := by
    have h1 := congrArg (fun x : ℕ => (x : ZMod p)) hAu
    simp only [Nat.cast_add] at h1
    have h2 : ((p ^ (k - i) : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self p (by omega)
    rw [h2, add_eq_zero_iff_eq_neg] at h1
    exact h1
  have h3 := congrArg (fun x : ℕ => (x : ZMod p)) hcu
  simp only [Nat.cast_mul] at h3
  rw [hC, hAu'] at h3
  -- h3 : (u : ZMod p) * (c : ZMod p) = -(u : ZMod p) * (-1)^m
  have h5 : (-1 : ZMod p) ^ (m + 1) = -(-1 : ZMod p) ^ m := by
    rw [pow_add, pow_one, mul_neg, mul_one]
  have h4 : (-(u : ZMod p)) * (-1 : ZMod p) ^ m = (u : ZMod p) * (-1 : ZMod p) ^ (m + 1) := by
    rw [h5]
    ring
  rw [h4] at h3
  exact mul_left_cancel₀ huz h3

/-- alternating sum of `(-1)^j` over `Ico 1 n`, `n` odd. -/
lemma sum_neg_one_odd (t : ℕ) {R : Type _} [Ring R] :
    ∑ j ∈ Finset.Ico 1 (2 * t + 1), (-1 : R) ^ j = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : (2 * (t + 1) + 1 : ℕ) = 2 * t + 3 := by ring
    rw [h1]
    have h2 : Finset.Ico 1 (2 * t + 3) = Finset.Ico 1 (2 * t + 1) ∪ {(2 * t + 1), (2 * t + 2)} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro h <;> by_cases hx : x ≤ 2 * t <;> simp_all <;> omega
    rw [h2, Finset.sum_union]
    · rw [Finset.sum_pair (show (2 * t + 1 : ℕ) ≠ 2 * t + 2 by omega)]
      have h3 : ((-1 : R) ^ (2 * t + 2) : R) = 1 := by
        have : (2 * t + 2 : ℕ) = 2 * (t + 1) := by ring
        rw [this, pow_mul, neg_one_pow_two, one_pow]
      have h4 : ((-1 : R) ^ (2 * t + 1) : R) = -1 := by
        rw [pow_add, pow_mul, neg_one_pow_two, one_pow, one_mul, pow_one]
      rw [h3, h4, ih]
      simp
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega

/-- `p ∣ ∑ j in Ico 1 (p^k), qq p k j` for odd prime `p`. -/
lemma dvd_sum_quot (p k : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k) :
    p ∣ ∑ j ∈ Finset.Ico 1 (p ^ k), qq p k j := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hop : Odd (p ^ k) := by
    cases hp.eq_two_or_odd with
    | inl h => exfalso; exact hodd h
    | inr h => exact Odd.pow (n := k) (Nat.odd_iff.mpr h)
  obtain ⟨t, ht⟩ := hop
  have hs : ∑ j ∈ Finset.Ico 1 (p ^ k), ((qq p k j : ℕ) : ZMod p)
      = ∑ j ∈ Finset.Ico 1 (p ^ k), (-1 : ZMod p) ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : 1 ≤ j := by simp only [Finset.mem_Ico] at hj; omega
    have h2 : j < p ^ k := by simp only [Finset.mem_Ico] at hj; omega
    exact quot_neg_one p k j hp hodd hk h1 h2
  rw [hs, ht]
  exact sum_neg_one_odd t

/-- `a n = 1 + ∑ j in Ico 1 n, C(n*(n-j), j)`. -/
lemma a_decomp (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a099237.a n = 1 + ∑ j ∈ Finset.Ico 1 n, (n * (n - j)).choose j := by
  classical
  have h1 : ∑ k ∈ Finset.range (n + 1), (n * (n - k)).choose k =
      (∑ k ∈ Finset.range n, (n * (n - k)).choose k) + (n * (n - n)).choose n :=
    Finset.sum_range_succ _ n
  have h2 : (n * (n - n)).choose n = 0 := by
    rw [Nat.sub_self, Nat.mul_zero]
    exact Nat.choose_eq_zero_of_lt (by omega)
  have h3 : Finset.range n = insert (0 : ℕ) (Finset.Ico 1 n) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    constructor <;> intro h <;> by_cases hx : x = 0 <;> simp_all <;> omega
  unfold OMA.S_oeis_a099237.a
  rw [h1, h2, add_zero, h3, Finset.sum_insert (by simp [Finset.mem_Ico])]
  simp [Nat.choose_zero_right]

/-- First conjecture: `a (2^k) ≡ 1 [MOD 2^k]`. -/
theorem two_case (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_oeis_a099237.a (2 ^ k) ≡ 1 [MOD 2 ^ k] := by
  have hn : 1 ≤ (2 : ℕ) ^ k := pow_pos (by norm_num : (0 : ℕ) < 2) k
  have h2 : Nat.Prime 2 := by decide
  rw [a_decomp (2 ^ k) hn]
  have hd : (2 : ℕ) ^ k ∣ ∑ j ∈ Finset.Ico 1 (2 ^ k), cc 2 k j :=
    Finset.dvd_sum fun j hj =>
      pow_dvd_term 2 k j h2 hk (by simp only [Finset.mem_Ico, cc] at hj; omega)
        (by simp only [Finset.mem_Ico, cc] at hj; omega)
  simpa [cc] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left 1

/-- Second and third conjectures: for odd prime `p`, `a (p^k) ≡ 1 [MOD p^(k+1)]`. -/
theorem odd_case (p k : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hk : 1 ≤ k) :
    OMA.S_oeis_a099237.a (p ^ k) ≡ 1 [MOD p ^ (k + 1)] := by
  have hn : 1 ≤ p ^ k := pow_pos hp.pos k
  rw [a_decomp (p ^ k) hn]
  obtain ⟨t, ht⟩ := dvd_sum_quot p k hp hodd hk
  have hsum : ∑ j ∈ Finset.Ico 1 (p ^ k), cc p k j
      = p ^ k * ∑ j ∈ Finset.Ico 1 (p ^ k), qq p k j := by
    calc ∑ j ∈ Finset.Ico 1 (p ^ k), cc p k j
        = ∑ j ∈ Finset.Ico 1 (p ^ k), p ^ k * qq p k j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have h1 : 1 ≤ j := by simp only [Finset.mem_Ico] at hj; omega
          have h2 : j < p ^ k := by simp only [Finset.mem_Ico] at hj; omega
          exact cc_eq_mul_qq p k j (pow_dvd_term p k j hp hk h1 h2)
      _ = p ^ k * ∑ j ∈ Finset.Ico 1 (p ^ k), qq p k j := (Finset.mul_sum _ _ _).symm
  have hd : p ^ (k + 1) ∣ ∑ j ∈ Finset.Ico 1 (p ^ k), cc p k j := by
    rw [hsum, ht]
    use t
    rw [← mul_assoc, ← pow_succ]
  exact (Nat.modEq_zero_iff_dvd.mpr hd).add_left 1



end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a099237.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun k hk => OMA.Aux.two_case k hk
  · exact fun k hk => OMA.Aux.odd_case 3 k (by decide : Nat.Prime 3) (by decide : (3 : ℕ) ≠ 2) hk
  · exact fun p k hp h5 hk => OMA.Aux.odd_case p k hp (by omega : p ≠ 2) hk
```
