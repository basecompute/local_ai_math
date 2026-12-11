# 078 · An arithmetic inequality

- **Problem id:** `mo-430643` · **Tier:** hard · **Source:** MathOverflow — https://mathoverflow.net/questions/430643
- **lefttosolve.com:** https://lefttosolve.com/p/mo-430643 (open at launch; first solved there 2026-11-28; reference proof 256 lines)
- **Exactly what the model saw:** [`problems/hard/078-mo-430643/`](../../../problems/hard/078-mo-430643/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

Let $r=p_1^{a_1}\cdot p_2^{a_2}\cdots p_\ell^{a_\ell}$ be a positive integer, where $p_1,\ldots,p_\ell$ are distinct primes and $a_1,\ldots,a_\ell$ are at least $2$. I have a huge computational evidence that
$$\prod_{i=1}^\ell p_i^{\frac{a_i^2}{4}}\le r^{\frac{\log_2 r}{4}+1-\ell},$$
except when $r\in \{36,72,900\}$. However, I have no clue in how to prove that. Morally, in my opinion, it does make sense. When $\ell=1$, the worse case is when $p_1=2$ and in that case one has equality here. However, as $\ell$ increases, $r^{\log_2r/4}$ is a large upper estimate of the left and side and hence it is conceivable that one can shave off a $r^{1-\ell}$.

Indeed, if $a_1$ is the largest of the $a_i$s, then
$$\prod_{i=1}^\ell p_i^{\frac{a_i^2}{4}}\le \left(\prod_{\ell=1}^\ell p_i^{a_i}\right)^{\frac{a_1}{4}}=r^{\frac{a_1}{4}}\le r^{\frac{\log_2r}{4}},$$
regardless of the assumption $a_i\ge 2$. Therefore, the real question is whether one can shave off $r^{1-\ell}$ when $a_1,\ldots,a_\ell\ge 2$.

## Lean target

`OMA.S_mo_430643.main` in `OMAStatements.S_mo_430643`:

```lean
theorem main : ∀ (s : Finset ℕ) (a : ℕ → ℕ) (r : ℕ),
    (∀ p ∈ s, Nat.Prime p) →
    (∀ p ∈ s, 2 ≤ a p) →
    r = (∏ p ∈ s, p ^ a p) →
    r ∉ ({36, 72, 900} : Finset ℕ) →
    (∏ p ∈ s, (p : ℝ) ^ ((a p : ℝ) ^ 2 / 4)) ≤
      (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 1 - (s.card : ℝ))
```

## Outcome

**Solved** on attempt 2 of 3 (377,113 output tokens, proof).

Totals over all attempts: 2 attempt(s), 799,781 output tokens, 112,979,631 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | timeout | 422,668 | 989,963 | 47,948,055 | 192 | 192 | 0 |
| 2 | solved | 377,113 | 566,143 | 65,031,576 | 261 | 261 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_430643
import Mathlib
open scoped BigOperators
open BigOperators Finset Real

namespace OMA.Aux

theorem hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

theorem logb_self2 : Real.logb 2 2 = 1 := by
  rw [Real.logb, div_self (ne_of_gt hlog2)]

/-- `Real.logb 2 x = Real.log x / Real.log 2`, used to move between the two. -/
theorem logb_eq (x : ℝ) : Real.logb 2 x = Real.log x / Real.log 2 := rfl

theorem log_x (x : ℝ) (hx : 0 < x) :
    Real.log x = Real.logb 2 x * Real.log 2 := by
  rw [Real.logb, div_mul_cancel₀ (Real.log x) (ne_of_gt hlog2)]

/-- `logb` converts products into sums. -/
theorem logb_prime_ge_one {p : ℕ} (hp : Nat.Prime p) :
    (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
  have h : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (p : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast Nat.Prime.two_le hp)
  rw [logb_self2] at h
  exact h

theorem logb_3 : (19 : ℝ) / 12 ≤ Real.logb 2 3 := by
  have h2 : Real.log ((2 : ℝ) ^ 19) = (19 : ℝ) * Real.log 2 := Real.log_pow 2 19
  have h3 : Real.log ((3 : ℝ) ^ 12) = (12 : ℝ) * Real.log 3 := Real.log_pow 3 12
  have hle : (2 : ℝ) ^ 19 ≤ (3 : ℝ) ^ 12 := by norm_num
  have h1 : (19 : ℝ) * Real.log 2 ≤ (12 : ℝ) * Real.log 3 := by
    calc (19 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 19) := h2.symm
      _ ≤ Real.log ((3 : ℝ) ^ 12) := Real.log_le_log (by positivity) hle
      _ = (12 : ℝ) * Real.log 3 := h3
  have key : (19 : ℝ) ≤ 12 * (Real.log 3 / Real.log 2) := by
    have h := h1
    field_simp at h ⊢
    nlinarith
  rw [Real.logb]
  linarith

theorem logb_5 : (231 : ℝ) / 100 ≤ Real.logb 2 5 := by
  have h2 : Real.log ((2 : ℝ) ^ 231) = (231 : ℝ) * Real.log 2 := Real.log_pow 2 231
  have h5 : Real.log ((5 : ℝ) ^ 100) = (100 : ℝ) * Real.log 5 := Real.log_pow 5 100
  have hle : (2 : ℝ) ^ 231 ≤ (5 : ℝ) ^ 100 := by norm_num
  have h1 : (231 : ℝ) * Real.log 2 ≤ (100 : ℝ) * Real.log 5 := by
    calc (231 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 231) := h2.symm
      _ ≤ Real.log ((5 : ℝ) ^ 100) := Real.log_le_log (by positivity) hle
      _ = (100 : ℝ) * Real.log 5 := h5
  have key : (231 : ℝ) ≤ 100 * (Real.log 5 / Real.log 2) := by
    have h := h1
    field_simp at h ⊢
    nlinarith
  rw [Real.logb]
  linarith

theorem logb_prod (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ s, (0 : ℝ) < f p) :
    Real.logb 2 (∏ p ∈ s, f p) = ∑ p ∈ s, Real.logb 2 (f p) := by
  classical
  rw [Real.logb, Real.log_prod (fun p hp => ne_of_gt (hf p hp)), Finset.sum_div]
  exact Finset.sum_congr rfl fun p hp => (div_eq_mul_inv _ _).symm

/-- The key identity: `log₂ r = ∑ p ∈ s, a p · log₂ p`. -/
theorem logb_r (s : Finset ℕ) (a : ℕ → ℕ) (r : ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (hr : r = ∏ p ∈ s, p ^ a p) :
    Real.logb 2 (r : ℝ) = ∑ p ∈ s, (a p : ℝ) * Real.logb 2 (p : ℝ) := by
  classical
  have h0 : ∀ p ∈ s, (0 : ℝ) < (p : ℝ) := by
    intro p hp'
    exact_mod_cast Nat.Prime.pos (hp p hp')
  have h1 : (r : ℝ) = ∏ p ∈ s, ((p : ℝ) ^ (a p)) := by
    rw [hr, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ => Nat.cast_pow p (a p)
  have h2 : ∀ p ∈ s, ((p : ℝ) ^ (a p) : ℝ) = (p : ℝ) ^ (a p : ℝ) := by
    intro p hp'
    exact (Real.rpow_natCast (p : ℝ) (a p)).symm
  have hpos : ∀ p ∈ s, (0 : ℝ) < (p : ℝ) ^ (a p : ℝ) := by
    intro p hp'
    exact Real.rpow_pos_of_pos (h0 p hp') _
  rw [h1, Finset.prod_congr rfl (fun p hp' => h2 p hp')]
  rw [logb_prod s (fun p => (p : ℝ) ^ (a p : ℝ)) (fun p hp' => Real.rpow_pos_of_pos (h0 p hp') _)]
  refine Finset.sum_congr rfl fun p hp' => ?_
  show Real.log ((p : ℝ) ^ (a p : ℝ)) / Real.log 2 = (a p : ℝ) * (Real.log (p : ℝ) / Real.log 2)
  rw [Real.log_rpow (h0 p hp')]
  ring

/-- The left hand side, on the log scale. -/
theorem log_LHS (s : Finset ℕ) (a : ℕ → ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    Real.log (∏ p ∈ s, (p : ℝ) ^ ((a p : ℝ) ^ 2 / 4))
      = Real.log 2 / 4 * ∑ p ∈ s, (a p : ℝ) ^ 2 * Real.logb 2 (p : ℝ) := by
  classical
  have h0 : ∀ p ∈ s, (0 : ℝ) < (p : ℝ) := by
    intro p hp'
    exact_mod_cast Nat.Prime.pos (hp p hp')
  have key : Real.log (∏ p ∈ s, (p : ℝ) ^ ((a p : ℝ) ^ 2 / 4))
      = ∑ p ∈ s, ((a p : ℝ) ^ 2 / 4) * Real.log (p : ℝ) := by
    rw [Real.log_prod (fun p hp' => (Real.rpow_pos_of_pos (h0 p hp') _).ne')]
    exact Finset.sum_congr rfl fun p hp' => Real.log_rpow (h0 p hp') _
  rw [key]
  have h3 : (Real.log 2 / 4) * ∑ p ∈ s, (a p : ℝ) ^ 2 * Real.logb 2 (p : ℝ)
      = ∑ p ∈ s, ((a p : ℝ) ^ 2 / 4) * Real.log (p : ℝ) := by
    refine Eq.trans (Finset.mul_sum _ _ _) (Finset.sum_congr rfl fun p hp' => ?_)
    show (Real.log 2 / 4) * ((a p : ℝ) ^ 2 * Real.logb 2 (p : ℝ))
        = ((a p : ℝ) ^ 2 / 4) * Real.log (p : ℝ)
    unfold Real.logb
    field_simp [ne_of_gt hlog2]
  rw [h3]

/-- The right hand side, on the log scale. -/
theorem log_RHS (s : Finset ℕ) (a : ℕ → ℕ) (r : ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (hr : r = ∏ p ∈ s, p ^ a p) :
    Real.log ((r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 1 - (s.card : ℝ)))
      = Real.log 2 / 4 * ((∑ p ∈ s, (a p : ℝ) * Real.logb 2 (p : ℝ)) ^ 2
          - 4 * ((s.card : ℝ) - 1) * ∑ p ∈ s, (a p : ℝ) * Real.logb 2 (p : ℝ)) := by
  classical
  have h1 : (0 : ℝ) < (r : ℝ) := by
    rw [hr]
    norm_cast
    refine Finset.prod_pos fun p hp' => pow_pos ?_ _
    exact Nat.Prime.pos (hp p hp')
  rw [Real.log_rpow h1, log_x (r : ℝ) h1, logb_r s a r hp hr]
  ring


theorem core_ineq {ι : Type _} [DecidableEq ι] (s : Finset ι) (x a : ι → ℝ)
    (hY : 2 * (s.card : ℝ) - 1 ≤ ∑ i ∈ s, x i)
    (hx : ∀ i ∈ s, 1 ≤ x i)
    (ha : ∀ i ∈ s, (2 : ℝ) ≤ a i) :
    ∑ i ∈ s, (a i) ^ 2 * x i + 4 * ((s.card : ℝ) - 1) * ∑ i ∈ s, a i * x i ≤
      (∑ i ∈ s, a i * x i) ^ 2 := by
  set X := ∑ i ∈ s, a i * x i with hXd
  set Y := ∑ i ∈ s, x i with hYd
  have hX0 : 0 ≤ X :=
    Finset.sum_nonneg fun i hi => mul_nonneg (by linarith [ha i hi]) (by linarith [hx i hi])
  have hY1 : 2 * ((s.card : ℝ) - 1) ≤ Y - 1 := by rw [hYd]; linarith
  have h3 : ∀ i ∈ s, ∑ j ∈ s.erase i, (2 : ℝ) * x j = 2 * (Y - x i) := by
    intro i hi
    rw [← Finset.mul_sum]
    congr
    have := Finset.sum_erase_add s x hi
    rw [← hYd] at this
    linarith
  have key : X ^ 2 = ∑ i ∈ s, (a i * x i) ^ 2 +
      ∑ i ∈ s, (a i * x i) * ∑ j ∈ s.erase i, a j * x j := by
    have h1 : X * X = ∑ i ∈ s, ∑ j ∈ s, (a i * x i) * (a j * x j) := by
      rw [hXd, Finset.sum_mul_sum]
    rw [pow_two, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hu : ({i} : Finset ι) ∪ s.erase i = s := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj, hi, Finset.mem_erase]
    have hd : Disjoint ({i} : Finset ι) (s.erase i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_singleton] at hj1
      subst hj1
      exact (Finset.mem_erase.mp hj2).1 rfl
    calc ∑ j ∈ s, (a i * x i) * (a j * x j)
        = ∑ j ∈ ({i} : Finset ι) ∪ s.erase i, (a i * x i) * (a j * x j) := by rw [hu]
      _ = ∑ j ∈ ({i} : Finset ι), (a i * x i) * (a j * x j) +
          ∑ j ∈ s.erase i, (a i * x i) * (a j * x j) := Finset.sum_union hd
      _ = (a i * x i) * (a i * x i) + ∑ j ∈ s.erase i, (a i * x i) * (a j * x j) := by
          rw [Finset.sum_singleton]
      _ = (a i * x i) ^ 2 + (a i * x i) * ∑ j ∈ s.erase i, a j * x j := by
          rw [show (a i * x i) * (a i * x i) = (a i * x i) ^ 2 by ring]
          congr
          rw [Finset.mul_sum]
  have hinner : ∑ i ∈ s, (a i * x i) * ∑ j ∈ s.erase i, a j * x j ≥
      ∑ i ∈ s, (a i * x i) * (2 * (Y - x i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hb : 0 ≤ a i * x i := mul_nonneg (by linarith [ha i hi]) (by linarith [hx i hi])
    have h2 : ∑ j ∈ s.erase i, a j * x j ≥ ∑ j ∈ s.erase i, (2 : ℝ) * x j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm := (Finset.mem_erase.mp hj).2
      nlinarith [ha j hjm, hx j hjm]
    rw [h3 i hi] at h2
    exact mul_le_mul_of_nonneg_left h2 hb
  have hsq : ∑ i ∈ s, (a i * x i) ^ 2 ≥
      ∑ i ∈ s, (a i) ^ 2 * x i + ∑ i ∈ s, 2 * (a i * x i) * (x i - 1) := by
    have heq : (∑ i ∈ s, (a i) ^ 2 * x i) + ∑ i ∈ s, 2 * (a i * x i) * (x i - 1)
        = ∑ i ∈ s, ((a i) ^ 2 * x i + 2 * (a i * x i) * (x i - 1)) :=
      (Finset.sum_add_distrib).symm
    rw [heq]
    refine Finset.sum_le_sum fun i hi => ?_
    have hxi := hx i hi
    have hai := ha i hi
    nlinarith [sq_nonneg (a i - 2), mul_nonneg (sub_nonneg.mpr hxi) (sub_nonneg.mpr hai)]
  have hsum : (∑ i ∈ s, 2 * (a i * x i) * (x i - 1)) + (∑ i ∈ s, (a i * x i) * (2 * (Y - x i)))
      = 2 * (Y - 1) * X := by
    rw [← Finset.sum_add_distrib]
    have h2 : ∑ i ∈ s, (2 * (a i * x i) * (x i - 1) + (a i * x i) * (2 * (Y - x i)))
        = ∑ i ∈ s, 2 * (Y - 1) * (a i * x i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h2, (Finset.mul_sum _ _ _).symm, hXd]
  have hfin : X ^ 2 ≥ ∑ i ∈ s, (a i) ^ 2 * x i + 2 * (Y - 1) * X := by
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hY1) hX0]


/-- `4 * 4^k ≤ 3 * 5^k` for `k ≥ 2`. -/
theorem arith5 : ∀ k : ℕ, 2 ≤ k → (4 : ℕ) * 4 ^ k ≤ 3 * 5 ^ k := by
  intro k hk
  induction' hk with k hk ih
  · norm_num
  · rw [show 4 * 4 ^ k.succ = 16 * 4 ^ k by
        rw [Nat.pow_succ]; ring,
      show 3 * 5 ^ k.succ = 15 * 5 ^ k by
        rw [Nat.pow_succ]; ring]
    have p4 : 0 < (4 : ℕ) ^ k := pow_pos (by norm_num : (0 : ℕ) < 4) k
    nlinarith

/-- A prime different from 2 and 3 is at least 5. -/
theorem prime_ge_five {p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  by_contra hc
  have hp4 : p ≤ 4 := by omega
  have hge : 2 ≤ p := Nat.Prime.two_le hp
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact h2 rfl
  · exact h3 rfl
  · have h4 : ¬ Nat.Prime 4 := by decide
    exact h4 hp

theorem pow45 (n : ℕ) : (4 : ℕ) ^ n ≤ 5 ^ n := Nat.pow_le_pow_left (by norm_num) n

theorem pow24 (n : ℕ) : (2 : ℕ) ^ (2 * n) = 4 ^ n := by
  rw [Nat.pow_mul, Nat.pow_two]

/-- The product of the elements of a set of primes is at least `2^(2*card-1)`,
unless the set is `{2,3}` or `{2,3,5}`. -/
theorem prod_ge (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    ((2 : ℕ) ^ (2 * s.card - 1) ≤ ∏ p ∈ s, p) ∨ s = {2, 3} ∨ s = {2, 3, 5} := by
  classical
  by_cases h2 : (2 : ℕ) ∈ s
  · by_cases h3 : (3 : ℕ) ∈ s
    · -- both 2 and 3 lie in s
      set t := (s.erase 2).erase 3 with ht
      have h32 : (3 : ℕ) ≠ 2 := by norm_num
      have h3e : (3 : ℕ) ∈ s.erase 2 := Finset.mem_erase.mpr ⟨h32, h3⟩
      have heq : s = insert 2 (insert 3 t) := by
        rw [← Finset.insert_erase h2, (Finset.insert_erase h3e).symm]
      have h2t : (2 : ℕ) ∉ t := by
        intro h
        exact (Finset.mem_erase.mp ((Finset.mem_erase.mp h).2)).1 rfl
      have h3t : (3 : ℕ) ∉ t := by
        intro h
        exact (Finset.mem_erase.mp h).1 rfl
      have h2i : (2 : ℕ) ∉ insert (3 : ℕ) t := by
        intro h
        exact (Finset.mem_insert.mp h).elim (fun e => absurd e (by norm_num : (2 : ℕ) ≠ 3)) h2t
      have htp : ∀ p ∈ t, Nat.Prime p ∧ 5 ≤ p := by
        intro p hp'
        have hpe : p ∈ s.erase 2 := (Finset.mem_erase.mp hp').2
        have hps : p ∈ s := (Finset.mem_erase.mp hpe).2
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpe).1
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp').1
        exact ⟨hp p hps, prime_ge_five (hp p hps) hp2 hp3⟩
      have ht5 : ∀ p ∈ t, 5 ≤ p := fun p hp' => (htp p hp').2
      have hcard : s.card = t.card + 2 := by
        rw [heq, Finset.card_insert_of_notMem h2i, Finset.card_insert_of_notMem h3t]
      have hprod : ∏ p ∈ s, p = 6 * ∏ p ∈ t, p := by
        rw [heq, Finset.prod_insert h2i, Finset.prod_insert h3t]
        ring
      by_cases hk : 2 ≤ t.card
      · left
        have hp5 : (5 : ℕ) ^ t.card ≤ ∏ p ∈ t, p := by
          calc (5 : ℕ) ^ t.card = ∏ p ∈ t, (5 : ℕ) := (Finset.prod_const 5).symm
            _ ≤ ∏ p ∈ t, p := Finset.prod_le_prod (fun _ _ => by norm_num) ht5
        have hpow : (2 : ℕ) ^ (2 * s.card - 1) = 8 * 4 ^ t.card := by
          rw [hcard]
          have h : 2 * (t.card + 2) - 1 = 2 * t.card + 3 := by omega
          rw [h, show (2 : ℕ) ^ (2 * t.card + 3) = 8 * 4 ^ t.card from by
            rw [Nat.pow_add, pow24]; ring]
        rw [hpow, hprod]
        have hpos : 0 < (4 : ℕ) ^ t.card := pow_pos (by norm_num : (0 : ℕ) < 4) _
        have har := arith5 t.card hk
        nlinarith
      · have ht' : t.card ≤ 1 := by omega
        rcases (Nat.eq_zero_or_pos t.card) with hz | hz
        · right; left
          have hte : t = ∅ := Finset.card_eq_zero.mp hz
          rw [heq, hte]
          ext x
          simp
        · rcases Finset.card_eq_one.mp (by omega : t.card = 1) with ⟨q, hqe⟩
          have hq5 : 5 ≤ q := ht5 q (hqe ▸ Finset.mem_singleton_self q)
          by_cases hq : q = 5
          · right; right
            rw [heq, hqe]
            ext x
            simp [hq]
          · left
            have hqp : Nat.Prime q := (htp q (hqe ▸ Finset.mem_singleton_self q)).1
            have hq7 : 7 ≤ q := by
              by_contra hc
              have hq6 : q ≤ 6 := by omega
              have : q = 5 ∨ q = 6 := by omega
              rcases this with h | h
              · exact hq h
              · subst h
                have h6 : ¬ Nat.Prime 6 := by decide
                exact h6 hqp
            have hprod' : ∏ p ∈ s, p = 6 * q := by
              rw [hprod, hqe]
              simp
            have hcard' : s.card = 3 := by
              rw [hcard, hqe]
              norm_num
            rw [hprod', hcard']
            norm_num
            <;> nlinarith
    · -- 2 ∈ s, 3 ∉ s
      left
      set t := s.erase 2 with ht
      have heq : s = insert 2 t := (Finset.insert_erase h2).symm
      have h2t : (2 : ℕ) ∉ t := by
        intro h
        exact (Finset.mem_erase.mp h).1 rfl
      have ht5 : ∀ p ∈ t, 5 ≤ p := by
        intro p hp'
        have hps : p ∈ s := (Finset.mem_erase.mp hp').2
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp').1
        exact prime_ge_five (hp p hps) hp2 (fun hh => h3 (hh ▸ hps))
      have hprod : ∏ p ∈ s, p = 2 * ∏ p ∈ t, p := by
        rw [heq, Finset.prod_insert h2t]
      have hcard : s.card = t.card + 1 := by
        rw [heq, Finset.card_insert_of_notMem h2t]
      have hp5 : (5 : ℕ) ^ t.card ≤ ∏ p ∈ t, p := by
        calc (5 : ℕ) ^ t.card = ∏ p ∈ t, (5 : ℕ) := (Finset.prod_const 5).symm
          _ ≤ ∏ p ∈ t, p := Finset.prod_le_prod (fun _ _ => by norm_num) ht5
      have hpow : (2 : ℕ) ^ (2 * s.card - 1) = 2 * 4 ^ t.card := by
        rw [hcard]
        have h : 2 * (t.card + 1) - 1 = 2 * t.card + 1 := by omega
        rw [h, show (2 : ℕ) ^ (2 * t.card + 1) = 2 * 4 ^ t.card from by
          rw [Nat.pow_add, pow24]
          ring]
      rw [hpow, hprod]
      have h45 := pow45 t.card
      have hpos : 0 < (4 : ℕ) ^ t.card := pow_pos (by norm_num : (0 : ℕ) < 4) _
      nlinarith
  · by_cases h3 : (3 : ℕ) ∈ s
    · -- 3 ∈ s, 2 ∉ s
      left
      set t := s.erase 3 with ht
      have heq : s = insert 3 t := (Finset.insert_erase h3).symm
      have h3t : (3 : ℕ) ∉ t := by
        intro h
        exact (Finset.mem_erase.mp h).1 rfl
      have ht5 : ∀ p ∈ t, 5 ≤ p := by
        intro p hp'
        have hps : p ∈ s := (Finset.mem_erase.mp hp').2
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp').1
        exact prime_ge_five (hp p hps) (fun hh => h2 (hh ▸ hps)) hp3
      have hprod : ∏ p ∈ s, p = 3 * ∏ p ∈ t, p := by
        rw [heq, Finset.prod_insert h3t]
      have hcard : s.card = t.card + 1 := by
        rw [heq, Finset.card_insert_of_notMem h3t]
      have hp5 : (5 : ℕ) ^ t.card ≤ ∏ p ∈ t, p := by
        calc (5 : ℕ) ^ t.card = ∏ p ∈ t, (5 : ℕ) := (Finset.prod_const 5).symm
          _ ≤ ∏ p ∈ t, p := Finset.prod_le_prod (fun _ _ => by norm_num) ht5
      have hpow : (2 : ℕ) ^ (2 * s.card - 1) = 2 * 4 ^ t.card := by
        rw [hcard]
        have h : 2 * (t.card + 1) - 1 = 2 * t.card + 1 := by omega
        rw [h, show (2 : ℕ) ^ (2 * t.card + 1) = 2 * 4 ^ t.card from by
          rw [Nat.pow_add, pow24]
          ring]
      rw [hpow, hprod]
      have h45 := pow45 t.card
      have hpos : 0 < (4 : ℕ) ^ t.card := pow_pos (by norm_num : (0 : ℕ) < 4) _
      nlinarith
    · -- 2 ∉ s, 3 ∉ s: every prime of s is at least 5
      left
      have ht5 : ∀ p ∈ s, 5 ≤ p := by
        intro p hp'
        refine prime_ge_five (hp p hp') ?_ ?_
        · intro hh
          subst hh
          exact h2 hp'
        · intro hh
          subst hh
          exact h3 hp'
      have hp5 : (5 : ℕ) ^ s.card ≤ ∏ p ∈ s, p := by
        calc (5 : ℕ) ^ s.card = ∏ p ∈ s, (5 : ℕ) := (Finset.prod_const 5).symm
          _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun _ _ => by norm_num) ht5
      have h23p : (2 : ℕ) ^ (2 * s.card - 1) ≤ 4 ^ s.card := by
        have h1 : 2 * s.card - 1 ≤ 2 * s.card := Nat.sub_le _ _
        calc (2 : ℕ) ^ (2 * s.card - 1) ≤ 2 ^ (2 * s.card) :=
            Nat.pow_le_pow_right (by norm_num : (2 : ℕ) > 0) h1
          _ = 4 ^ s.card := pow24 s.card
      have h45 := pow45 s.card
      nlinarith


theorem case_two {A B : ℝ} (t : ℝ) (hA : (2 : ℝ) ≤ A) (hB : (2 : ℝ) ≤ B)
    (ht : (19 : ℝ) / 12 ≤ t) (h : (3 : ℝ) ≤ B ∨ (4 : ℝ) ≤ A) :
    A ^ 2 + B ^ 2 * t + 4 * (A + B * t) ≤ (A + B * t) ^ 2 := by
  have h2 : (0 : ℝ) ≤ t * (t - 1) := by nlinarith
  have h3 : (0 : ℝ) ≤ B * t - 2 := by nlinarith
  rcases h with h | h
  · -- B ≥ 3
    have h4 : (9 : ℝ) * (t * (t - 1)) ≤ B ^ 2 * (t * (t - 1)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h2
    have h5 : (4 : ℝ) * (B * t - 2) ≤ 2 * A * (B * t - 2) :=
      mul_le_mul_of_nonneg_right (by linarith) h3
    nlinarith
  · -- A ≥ 4
    have h4 : (4 : ℝ) * (t * (t - 1)) ≤ B ^ 2 * (t * (t - 1)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h2
    have h5 : (8 : ℝ) * (B * t - 2) ≤ 2 * A * (B * t - 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h3
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hB)]

def EXYZ (t u x y z : ℝ) : ℝ :=
  (x + y * t + z * u) ^ 2 - x ^ 2 - y ^ 2 * t - z ^ 2 * u - 8 * (x + y * t + z * u)

theorem dA (t u : ℝ) (x₁ x₂ y z : ℝ) :
    EXYZ t u x₂ y z - EXYZ t u x₁ y z = (x₂ - x₁) * (2 * (y * t + z * u - 4)) := by
  unfold EXYZ; ring

theorem dB (t u : ℝ) (x y₁ y₂ z : ℝ) :
    EXYZ t u x y₂ z - EXYZ t u x y₁ z
      = (y₂ - y₁) * (t * (t - 1) * (y₁ + y₂) + 2 * t * (x + z * u - 4)) := by
  unfold EXYZ; ring

theorem dC (t u : ℝ) (x y z₁ z₂ : ℝ) :
    EXYZ t u x y z₂ - EXYZ t u x y z₁
      = (z₂ - z₁) * (u * (u - 1) * (z₁ + z₂) + 2 * u * (x + y * t - 4)) := by
  unfold EXYZ; ring

/-- The `s = {2,3,5}` case. -/
theorem case_three {A B C : ℝ} (t u : ℝ) (hA : (2 : ℝ) ≤ A) (hB : (2 : ℝ) ≤ B) (hC : (2 : ℝ) ≤ C)
    (ht : (19 : ℝ) / 12 ≤ t) (hu : (231 : ℝ) / 100 ≤ u)
    (h : (3 : ℝ) ≤ A ∨ (3 : ℝ) ≤ B ∨ (3 : ℝ) ≤ C) :
    A ^ 2 + B ^ 2 * t + C ^ 2 * u + 8 * (A + B * t + C * u) ≤ (A + B * t + C * u) ^ 2 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hu0 : (0 : ℝ) < u := by linarith
  have h1 : (0 : ℝ) ≤ t * (t - 1) := by nlinarith
  have h2 : (0 : ℝ) ≤ u * (u - 1) := by nlinarith
  -- monotone in each variable
  have hmA : ∀ (y z : ℝ), (2 : ℝ) ≤ y → (2 : ℝ) ≤ z → ∀ x₁ x₂,
      (2 : ℝ) ≤ x₁ → x₁ ≤ x₂ → EXYZ t u x₁ y z ≤ EXYZ t u x₂ y z := by
    intro y z hy hz x₁ x₂ hx₁ h₁₂
    have hZ : (4 : ℝ) ≤ y * t + z * u := by
      nlinarith [mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ y),
        mul_le_mul_of_nonneg_right hu (by linarith : (0 : ℝ) ≤ z)]
    have := dA t u x₁ x₂ y z
    nlinarith
  have hmB : ∀ (x z : ℝ), (2 : ℝ) ≤ x → (2 : ℝ) ≤ z → ∀ y₁ y₂,
      (2 : ℝ) ≤ y₁ → y₁ ≤ y₂ → EXYZ t u x y₁ z ≤ EXYZ t u x y₂ z := by
    intro x z hx hz y₁ y₂ hy₁ h₁₂
    have hW : (4 : ℝ) ≤ x + z * u := by
      nlinarith [mul_le_mul_of_nonneg_right hu (by linarith : (0 : ℝ) ≤ z)]
    have := dB t u x y₁ y₂ z
    have h6 : (0 : ℝ) ≤ t * (t - 1) * (y₁ + y₂) + 2 * t * (x + z * u - 4) := by
      refine add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * t)
        (by linarith))
    nlinarith
  have hmC : ∀ (x y : ℝ), (2 : ℝ) ≤ x → (2 : ℝ) ≤ y → ∀ z₁ z₂,
      (2 : ℝ) ≤ z₁ → z₁ ≤ z₂ → EXYZ t u x y z₁ ≤ EXYZ t u x y z₂ := by
    intro x y hx hy z₁ z₂ hz₁ h₁₂
    have hV : (4 : ℝ) ≤ x + y * t := by
      nlinarith [mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ y)]
    have := dC t u x y z₁ z₂
    have h6 : (0 : ℝ) ≤ u * (u - 1) * (z₁ + z₂) + 2 * u * (x + y * t - 4) := by
      refine add_nonneg (mul_nonneg h2 (by linarith)) (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * u)
        (by linarith))
    nlinarith
  -- corner values
  have hc1 : (0 : ℝ) ≤ EXYZ t u 3 2 2 := by
    unfold EXYZ
    have h1' : t * t ≥ (19 / 12 : ℝ) * t := by
      nlinarith [mul_le_mul_of_nonneg_right ht (le_of_lt ht0)]
    have h2' : u * u ≥ (231 / 100 : ℝ) * u := by
      nlinarith [mul_le_mul_of_nonneg_right hu (le_of_lt hu0)]
    have h3 : 0 ≤ (t - 19 / 12) * (u - 231 / 100) :=
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)
    nlinarith
  have hc2 : (0 : ℝ) ≤ EXYZ t u 2 3 2 := by
    unfold EXYZ
    have h1' : t * t ≥ (19 / 12 : ℝ) * t := by
      nlinarith [mul_le_mul_of_nonneg_right ht (le_of_lt ht0)]
    have h2' : u * u ≥ (231 / 100 : ℝ) * u := by
      nlinarith [mul_le_mul_of_nonneg_right hu (le_of_lt hu0)]
    have h3 : 0 ≤ (t - 19 / 12) * (u - 231 / 100) :=
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)
    nlinarith
  have hc3 : (0 : ℝ) ≤ EXYZ t u 2 2 3 := by
    unfold EXYZ
    have h1' : t * t ≥ (19 / 12 : ℝ) * t := by
      nlinarith [mul_le_mul_of_nonneg_right ht (le_of_lt ht0)]
    have h2' : u * u ≥ (231 / 100 : ℝ) * u := by
      nlinarith [mul_le_mul_of_nonneg_right hu (le_of_lt hu0)]
    have h3 : 0 ≤ (t - 19 / 12) * (u - 231 / 100) :=
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)
    nlinarith
  -- assemble
  have hE : EXYZ t u A B C = (A + B * t + C * u) ^ 2 - A ^ 2 - B ^ 2 * t - C ^ 2 * u
      - 8 * (A + B * t + C * u) := rfl
  rcases h with h | h | h
  · have h₄ : EXYZ t u 3 2 2 ≤ EXYZ t u A B C :=
      le_trans (hmC 3 2 (by norm_num) (by norm_num) 2 C (by norm_num) hC)
        (le_trans (hmB 3 (C : ℝ) (by norm_num) hC 2 B (by norm_num) hB)
          (hmA (B : ℝ) (C : ℝ) hB hC 3 A (by norm_num) h))
    linarith [hc1, h₄]
  · have h₄ : EXYZ t u 2 3 2 ≤ EXYZ t u A B C :=
      le_trans (hmC 2 3 (by norm_num) (by norm_num) 2 C (by norm_num) hC)
        (le_trans (hmB (2 : ℝ) (C : ℝ) (by norm_num) hC 3 B (by norm_num) h)
          (hmA (B : ℝ) (C : ℝ) hB hC 2 A (by norm_num) hA))
    linarith [hc2, h₄]
  · have h₄ : EXYZ t u 2 2 3 ≤ EXYZ t u A B C :=
      le_trans (hmB 2 3 (by norm_num) (by norm_num) 2 B (by norm_num) hB)
        (le_trans (hmC 2 (B : ℝ) (by norm_num) hB 3 C (by norm_num) h)
          (hmA (B : ℝ) (C : ℝ) hB hC 2 A (by norm_num) hA))
    linarith [hc3, h₄]


/-- The Y-bound: converting the prime product bound into a logarithm sum bound. -/
theorem hY_bound (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (hprod : (2 : ℕ) ^ (2 * s.card - 1) ≤ ∏ p ∈ s, p) :
    2 * (s.card : ℝ) - 1 ≤ ∑ p ∈ s, Real.logb 2 (p : ℝ) := by
  classical
  have hp0 : ∀ p ∈ s, (0 : ℝ) < (p : ℝ) := by
    intro p hp'
    exact_mod_cast Nat.Prime.pos (hp p hp')
  have h1 : ∑ p ∈ s, Real.logb 2 (p : ℝ) = Real.logb 2 (∏ p ∈ s, (p : ℝ)) :=
    (logb_prod s (fun p => (p : ℝ)) hp0).symm
  have hle : ((2 : ℝ) ^ (2 * s.card - 1)) ≤ ∏ p ∈ s, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hprod
  have h3 : Real.logb 2 ((2 : ℝ) ^ (2 * s.card - 1)) ≤ Real.logb 2 (∏ p ∈ s, (p : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  have h4 : Real.logb 2 ((2 : ℝ) ^ (2 * s.card - 1)) = ((2 * s.card - 1 : ℕ) : ℝ) := by
    rw [Real.logb, Real.log_pow]
    field_simp [ne_of_gt hlog2]
  rw [h4] at h3
  have h5 : (2 : ℝ) * (s.card : ℝ) - 1 ≤ ((2 * s.card - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos s.card with hz | hz
    · rw [hz]
      norm_num
    · have hc : (1 : ℕ) ≤ 2 * s.card := by omega
      have h1 : ((2 * s.card - 1 : ℕ) : ℝ) = (2 * s.card : ℕ) - (1 : ℕ) := by
        rw [Nat.cast_sub hc]
      have h2 : ((2 * s.card : ℕ) : ℝ) = 2 * (s.card : ℝ) := by norm_cast
      rw [h1, h2]
      norm_num
  rw [h1]
  linarith

/-- The main analytic inequality: `∑ (a p)² log₂ p + 4(ℓ-1) X ≤ X²`. -/
theorem hmain (s : Finset ℕ) (a : ℕ → ℕ) (r : ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (ha : ∀ p ∈ s, 2 ≤ a p) (hr : r = ∏ p ∈ s, p ^ a p)
    (hx : r ∉ ({36, 72, 900} : Finset ℕ)) :
    ∑ p ∈ s, (a p : ℝ) ^ 2 * Real.logb 2 (p : ℝ)
        + 4 * ((s.card : ℝ) - 1) * ∑ p ∈ s, (a p : ℝ) * Real.logb 2 (p : ℝ)
      ≤ (∑ p ∈ s, (a p : ℝ) * Real.logb 2 (p : ℝ)) ^ 2 := by
  classical
  have ha' : ∀ p ∈ s, (2 : ℝ) ≤ (a p : ℝ) := fun p hp' => by
    exact_mod_cast ha p hp'
  have hx1 : r ≠ 36 := fun h => hx (by simp [h])
  have hx2 : r ≠ 72 := fun h => hx (by simp [h])
  have hx3 : r ≠ 900 := fun h => hx (by simp [h])
  obtain hprod | hse | hse := prod_ge s hp
  · -- generic case
    refine core_ineq s (fun p => Real.logb 2 (p : ℝ)) (fun p => (a p : ℝ))
      (hY_bound s hp hprod)
      (fun p hp' => logb_prime_ge_one (hp p hp')) (fun p hp' => ha' p hp')
  · -- s = {2, 3}
    have hc : s.card = 2 := by
      rw [hse]
      norm_num
    have h23 : (2 : ℕ) ≠ 3 := by norm_num
    have hsum : ∑ p ∈ s, (a p : ℝ) * Real.logb 2 (p : ℝ)
        = (a 2 : ℝ) + (a 3 : ℝ) * Real.logb 2 3 := by
      rw [hse, Finset.sum_pair h23]
      rw [show Real.logb 2 ((2 : ℕ) : ℝ) = (1 : ℝ) from logb_self2, show Real.logb 2 ((3 : ℕ) : ℝ)
        = Real.logb 2 3 from rfl]
      ring
    have hsum2 : ∑ p ∈ s, (a p : ℝ) ^ 2 * Real.logb 2 (p : ℝ)
        = (a 2 : ℝ) ^ 2 + (a 3 : ℝ) ^ 2 * Real.logb 2 3 := by
      rw [hse, Finset.sum_pair h23]
      rw [show Real.logb 2 ((2 : ℕ) : ℝ) = (1 : ℝ) from logb_self2,
        show Real.logb 2 ((3 : ℕ) : ℝ) = Real.logb 2 3 from rfl]
      ring
    have hhr : r = 2 ^ a 2 * 3 ^ a 3 := by
      rw [hr, hse, Finset.prod_pair h23]
    have hAB : (2 : ℝ) ≤ (a 2 : ℝ) ∧ (2 : ℝ) ≤ (a 3 : ℝ) := ⟨ha' 2 (by simp [hse]), ha' 3 (by simp [hse])⟩
    have hex : (3 : ℝ) ≤ (a 3 : ℝ) ∨ (4 : ℝ) ≤ (a 2 : ℝ) := by
      by_cases h : (3 : ℕ) ≤ a 3
      · exact Or.inl (by exact_mod_cast h)
      · right
        have hb : (2 : ℕ) ≤ a 3 := ha 3 (by simp [hse])
        have hB2 : a 3 = 2 := by omega
        have hn2 : a 2 ≠ 2 := by
          intro hh
          apply hx1
          rw [hhr, hh, hB2]
          norm_num
        have hn3 : a 2 ≠ 3 := by
          intro hh
          apply hx2
          rw [hhr, hh, hB2]
          norm_num
        have hA2 : (2 : ℕ) ≤ a 2 := ha 2 (by simp [hse])
        have hn2 : a 2 ≠ 2 := by
          intro hh
          apply hx1
          rw [hhr, hh, hB2]
          norm_num
        have hn3 : a 2 ≠ 3 := by
          intro hh
          apply hx2
          rw [hhr, hh, hB2]
          norm_num
        have h4 : (4 : ℕ) ≤ a 2 := by omega
        exact_mod_cast h4
    have hcard : (4 : ℝ) * ((s.card : ℝ) - 1) = 4 := by
      rw [hc]; norm_num
    rw [hsum, hsum2, hcard]
    exact case_two _ hAB.1 hAB.2 logb_3 hex
  · -- s = {2, 3, 5}
    have hc : s.card = 3 := by
      rw [hse]
      norm_num
    have h23 : (2 : ℕ) ≠ 3 := by norm_num
    have h25 : (2 : ℕ) ≠ 5 := by norm_num
    have h35 : (3 : ℕ) ≠ 5 := by norm_num
    have hsum : ∑ p ∈ s, (a p : ℝ) * Real.logb 2 (p : ℝ)
        = (a 2 : ℝ) + (a 3 : ℝ) * Real.logb 2 3 + (a 5 : ℝ) * Real.logb 2 5 := by
      rw [hse]
      simp [Finset.sum_insert, Finset.sum_pair, h23, h25, h35]
      ring
    have hsum2 : ∑ p ∈ s, (a p : ℝ) ^ 2 * Real.logb 2 (p : ℝ)
        = (a 2 : ℝ) ^ 2 + (a 3 : ℝ) ^ 2 * Real.logb 2 3 + (a 5 : ℝ) ^ 2 * Real.logb 2 5 := by
      rw [hse]
      simp [Finset.sum_insert, Finset.sum_pair, h23, h25, h35, logb_self2]
      ring
    have hhr : r = 2 ^ a 2 * 3 ^ a 3 * 5 ^ a 5 := by
      rw [hr, hse]
      simp [Finset.prod_insert, Finset.prod_pair, h23, h25, h35]
      ring
    have hA : (2 : ℝ) ≤ (a 2 : ℝ) := ha' 2 (by simp [hse])
    have hB : (2 : ℝ) ≤ (a 3 : ℝ) := ha' 3 (by simp [hse])
    have hC : (2 : ℝ) ≤ (a 5 : ℝ) := ha' 5 (by simp [hse])
    have hex : (3 : ℝ) ≤ (a 2 : ℝ) ∨ (3 : ℝ) ≤ (a 3 : ℝ) ∨ (3 : ℝ) ≤ (a 5 : ℝ) := by
      by_cases h : a 2 = 2
      · by_cases h' : a 3 = 2
        · by_cases h'' : a 5 = 2
          · exfalso
            apply hx3
            rw [hhr, h, h', h'']
            norm_num
          · right; right
            have hc : 2 ≤ a 5 := ha 5 (by simp [hse])
            exact_mod_cast (by omega : (3 : ℕ) ≤ a 5)
        · right; left
          have hb : 2 ≤ a 3 := ha 3 (by simp [hse])
          exact_mod_cast (by omega : (3 : ℕ) ≤ a 3)
      · left
        have hA2 : 2 ≤ a 2 := ha 2 (by simp [hse])
        exact_mod_cast (by omega : (3 : ℕ) ≤ a 2)
    have hcard : (4 : ℝ) * ((s.card : ℝ) - 1) = 8 := by
      rw [hc]; norm_num
    rw [hsum, hsum2, hcard]
    exact case_three _ _ hA hB hC logb_3 logb_5 hex


theorem final (s : Finset ℕ) (a : ℕ → ℕ) (r : ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (ha : ∀ p ∈ s, 2 ≤ a p) (hr : r = ∏ p ∈ s, p ^ a p)
    (hx : r ∉ ({36, 72, 900} : Finset ℕ))
    (hmain : ∑ p ∈ s, (a p : ℝ) ^ 2 * Real.logb 2 (p : ℝ)
        + 4 * ((s.card : ℝ) - 1) * ∑ p ∈ s, (a p : ℝ) * Real.logb 2 (p : ℝ)
      ≤ (∑ p ∈ s, (a p : ℝ) * Real.logb 2 (p : ℝ)) ^ 2) :
    (∏ p ∈ s, (p : ℝ) ^ ((a p : ℝ) ^ 2 / 4)) ≤
      (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 1 - (s.card : ℝ)) := by
  classical
  have hr0 : (0 : ℝ) < (r : ℝ) := by
    rw [hr]
    norm_cast
    refine Finset.prod_pos fun p hp' => pow_pos (Nat.Prime.pos (hp p hp')) _
  have hL := log_LHS s a hp
  have hR := log_RHS s a r hp hr
  have h2 : (0 : ℝ) < ∏ p ∈ s, (p : ℝ) ^ ((a p : ℝ) ^ 2 / 4) := by
    refine Finset.prod_pos fun p hp' => Real.rpow_pos_of_pos ?_ _
    have : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast Nat.Prime.pos (hp p hp')
    exact this
  have h3 : (0 : ℝ) < (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 1 - (s.card : ℝ)) :=
    Real.rpow_pos_of_pos hr0 _
  refine (Real.log_le_log_iff h2 h3).mp ?_
  rw [hL, hR]
  have := hmain
  nlinarith [hlog2]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_430643.main := by
  intro s a r hp ha hr hx
  classical
  exact OMA.Aux.final s a r hp ha hr hx (OMA.Aux.hmain s a r hp ha hr hx)
```
