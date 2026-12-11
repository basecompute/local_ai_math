# 084 · Interlacing sequences by polynomials?

- **Problem id:** `mo-334885` · **Tier:** hard · **Source:** MathOverflow — https://mathoverflow.net/questions/334885
- **lefttosolve.com:** https://lefttosolve.com/p/mo-334885 (open at launch; first solved there 2026-11-28; reference proof 357 lines)
- **Exactly what the model saw:** [`problems/hard/084-mo-334885/`](../../../problems/hard/084-mo-334885/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

Given $t=2^\ell$ where $\ell\in\mathbb N_{>0}$ and $M\in\mathbb Z$ and two sets of integers $\{a_1,\dots,a_t\}$ and $\{b_1,\dots,b_t\}$ with $0<a_1\leq \dots\leq a_t<M$ and $0<b_1\leq \dots\leq b_t<M$ we can find polynomials $f,g\in\mathbb Z[x]$ such that 

$$f(a_i)<g(b_{i})<f(a_{i+1})<g(b_{i+1})$$ holds at every $i\in\{1,\dots,t-1\}$.

 How small will $\max(f_\infty,g_\infty)$ be when $$d_{\max{}}=\max(\mathsf{deg}(f),\mathsf{deg}(g))=O(h(t))$$ where $f_\infty$ and $g_\infty$ refers to largest coefficient by magnitude and $h:\mathbb N_{\geq0}\rightarrow\mathbb N_{\geq0}$ is a strictly increasing function?

I am interested in whether it would be possible that $\max(f_\infty,g_\infty)$ exists at $h(t)=(\log t)^{\alpha}$ at fixed $\alpha\geq0$ and if it exists whether it is bound by $2^{(\log (tM))^\beta}$ at fixed $\beta\geq0$.

 Is there good references?

## Lean target

`OMA.S_mo_334885.main` in `OMAStatements.S_mo_334885`:

```lean
theorem main :
    (∀ (t : ℕ) (M : ℤ), 1 ≤ M → ∀ a b : Fin t → ℤ,
      Monotone a → Monotone b → (∀ i, 0 < a i ∧ a i < M) → (∀ i, 0 < b i ∧ b i < M) →
      ((∃ f g : ℤ[X], interlaces a b f g) ↔ StrictMono a ∧ StrictMono b) ∧
      (StrictMono a → StrictMono b → ∃ f g : ℤ[X], interlaces a b f g ∧
        max f.natDegree g.natDegree ≤ t-1 ∧
        ∀ k, max |f.coeff k| |g.coeff k| ≤ heightBound t M)) ∧
    ∀ ℓ : ℕ, let s := 2^ℓ
      ∃ a b : Fin (4*s) → ℤ, StrictMono a ∧ StrictMono b ∧
        (∀ i, 0 < a i ∧ a i < 6*(s:ℤ)+1) ∧ (∀ i, 0 < b i ∧ b i < 6*(s:ℤ)+1) ∧
        ∀ f g : ℤ[X], interlaces a b f g → 2*s-1 ≤ max f.natDegree g.natDegree
```

## Outcome

**Solved** on attempt 2 of 3 (247,234 output tokens, proof).

Totals over all attempts: 2 attempt(s), 755,503 output tokens, 83,481,508 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 508,269 | 633,227 | 60,727,032 | 228 | 228 | 0 |
| 2 | solved | 247,234 | 368,874 | 22,754,476 | 145 | 146 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_334885

namespace OMA.Aux
open Polynomial Finset OMA.S_mo_334885
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι] {t : ℕ}

lemma aux_abs_sub {x y : ℤ} : |x - y| ≤ |x| + |y| := by
  have := abs_sub_le x 0 y
  simpa using this

lemma aux_mul_le {a b c d : ℤ} (h1 : a ≤ c) (h2 : b ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b ≤ c * d :=
  (mul_le_mul_of_nonneg_right h1 hb).trans (mul_le_mul_of_nonneg_left h2 hc)

lemma aux_pow_le {A : ℤ} (hA : 1 ≤ A) {n m : ℕ} (h : n ≤ m) : A ^ n ≤ A ^ m := by
  have key : ∀ k : ℕ, A ^ n ≤ A ^ (n + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 : (0 : ℤ) ≤ A := by omega
      have h2 : A ^ (n + k) ≤ A ^ (n + k) * A := by
        calc A ^ (n+k) = A ^ (n+k) * 1 := (mul_one _).symm
          _ ≤ A ^ (n+k) * A := mul_le_mul_of_nonneg_left hA (pow_nonneg h0 (n+k))
      rw [Nat.add_succ, pow_succ]
      exact le_trans ih h2
  have hm : m = n + (m - n) := by omega
  rw [hm]; exact key (m - n)

lemma aux_one_le_abs {z : ℤ} (hz : z ≠ 0) : (1 : ℤ) ≤ |z| := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [abs_of_neg h]; omega
  · exact absurd h hz
  · rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ z)]; omega

noncomputable def P (x : Fin t → ℤ) (i : Fin t) : ℤ[X] :=
  ∏ j ∈ Finset.univ.erase i, ((if j < i then X - C (x j) else C (x j) - X) : ℤ[X])

def E (x : Fin t → ℤ) (i : Fin t) : ℤ := ∏ j ∈ Finset.univ.erase i, |x i - x j|

theorem eval_P_self {x : Fin t → ℤ} (hx : StrictMono x) (i : Fin t) :
    (P x i).eval (x i) = E x i := by
  simp only [P, E, eval_prod]
  refine Finset.prod_congr (M := ℤ) rfl (fun j hj => ?_)
  have hj' : j ≠ i := (Finset.mem_erase.mp hj).1
  rcases lt_trichotomy j i with h | h | h
  · rw [if_pos h]
    simp [eval_sub, eval_X, abs_of_nonneg (show (0 : ℤ) ≤ x i - x j by have := hx h; omega)]
  · exact (hj' h).elim
  · rw [if_neg (by omega : ¬ (j < i))]
    simp [eval_sub, eval_X, abs_of_neg (show (x i - x j) < 0 by have := hx h; omega)]

theorem eval_P_other {x : Fin t → ℤ} {i j : Fin t} (hij : i ≠ j) :
    (P x i).eval (x j) = 0 := by
  have hjk : j ≠ i := fun h => hij h.symm
  simp only [P, eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩) ?_
  rcases lt_trichotomy j i with h | h | h
  · rw [if_pos h]; simp
  · exact (hjk h).elim
  · rw [if_neg (by omega : ¬ (j < i))]; simp

lemma deg_le_one_lin {a : ℤ} : natDegree ((X - C a : ℤ[X])) ≤ 1 := by
  have := natDegree_sub_le (X : ℤ[X]) (C a)
  simpa [natDegree_X, natDegree_C] using this

lemma deg_le_one_lin' {a : ℤ} : natDegree ((C a - X : ℤ[X])) ≤ 1 := by
  have := natDegree_sub_le (C a) (X : ℤ[X])
  simpa [natDegree_X, natDegree_C] using this

lemma natDegree_P_le {x : Fin t → ℤ} (i : Fin t) : (P x i).natDegree ≤ t - 1 := by
  unfold P
  have h1 : (∏ j ∈ Finset.univ.erase i, ((if j < i then X - C (x j) else C (x j) - X) : ℤ[X])).natDegree
      ≤ ∑ j ∈ Finset.univ.erase i, natDegree ((if j < i then X - C (x j) else C (x j) - X) : ℤ[X]) :=
    natDegree_prod_le _ _
  have h2 : ∑ j ∈ Finset.univ.erase i, natDegree ((if j < i then X - C (x j) else C (x j) - X) : ℤ[X])
      ≤ ∑ j ∈ Finset.univ.erase i, (1 : ℕ) :=
    Finset.sum_le_sum (fun j hj => by
      rcases lt_trichotomy j i with h | h | h
      · rw [if_pos h]; exact deg_le_one_lin
      · exact ((Finset.mem_erase.mp hj).1 h).elim
      · rw [if_neg (by omega : ¬ (j < i))]; exact deg_le_one_lin')
  have h3 : ∑ j ∈ Finset.univ.erase i, (1 : ℕ) = (Finset.univ.erase i).card :=
    (Finset.card_eq_sum_ones _).symm
  have h4 : (Finset.univ.erase i).card = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  exact le_trans (le_trans h1 h2) (by rw [h3, h4])

lemma aux_abs_add {x y : ℤ} : |x + y| ≤ |x| + |y| := by
  have h := abs_sub_le x 0 (-y)
  simpa [sub_neg_eq_add] using h

lemma neg_Xc : (C (-1:ℤ) * X : ℤ[X]) = -X := by
  have h : (C (-1:ℤ) : ℤ[X]) = -1 := by rw [map_neg, C_1]
  rw [h, neg_mul, one_mul]

lemma linF1 {y : ℤ} : (X - C y : ℤ[X]) = C (-y) + C (1:ℤ) * X := by
  simp [sub_eq_add_neg, add_comm]

lemma linF2 {y : ℤ} : (C y - X : ℤ[X]) = C y + C (-1:ℤ) * X := by
  rw [sub_eq_add_neg, neg_Xc]

lemma coeff_prod_linear_le {s : Finset ι} (u v : ι → ℤ) (B : ℤ)
    (hB : 1 ≤ B) (hu : ∀ j ∈ s, |u j| ≤ B - 1) (hv : ∀ j ∈ s, |v j| ≤ 1) :
    ∀ n, |(∏ j ∈ s, (C (u j) + C (v j) * X : ℤ[X])).coeff n| ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    intro n
    simp only [prod_empty, coeff_one]
    cases n with
    | zero => simp
    | succ m => simp
  | @insert a s' ha ih =>
    set p := ∏ j ∈ s', (C (u j) + C (v j) * X : ℤ[X]) with hp
    have hIHp : ∀ m : ℕ, |p.coeff m| ≤ B ^ s'.card :=
      ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)) (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    have hB0 : (0 : ℤ) ≤ B := by omega
    have hB1 : (0 : ℤ) ≤ B - 1 := by omega
    have hpk : (0 : ℤ) ≤ B ^ s'.card := pow_nonneg hB0 _
    intro n
    rw [prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : (C (u a) + C (v a) * X) * p = C (u a) * p + C (v a) * (X * p) := by
      rw [add_mul, mul_assoc]
    cases n with
    | zero =>
      have hc : (C (u a) * p + C (v a) * (X * p)).coeff 0 = u a * p.coeff 0 := by
        rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]
      rw [h1, hc, abs_mul]
      calc |u a| * |p.coeff 0| ≤ B * B ^ s'.card :=
          aux_mul_le ((hu a (Finset.mem_insert_self a s')).trans (by omega)) (hIHp 0)
            (abs_nonneg _) hB0
        _ = B ^ s'.card * B := mul_comm _ _
        _ = B ^ (s'.card + 1) := (pow_succ B s'.card).symm
    | succ m =>
      have hc : (C (u a) * p + C (v a) * (X * p)).coeff (m + 1)
          = u a * p.coeff (m+1) + v a * p.coeff m := by
        rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul]
      rw [h1, hc]
      have h2 : |u a * p.coeff (m+1)| ≤ (B - 1) * B ^ s'.card := by
        rw [abs_mul]
        exact aux_mul_le (hu a (Finset.mem_insert_self a s')) (hIHp (m+1)) (abs_nonneg _) hB1
      have h3 : |v a * p.coeff m| ≤ 1 * B ^ s'.card := by
        rw [abs_mul]
        exact aux_mul_le (hv a (Finset.mem_insert_self a s')) (hIHp m) (abs_nonneg _) (by omega)
      calc |u a * p.coeff (m+1) + v a * p.coeff m|
          ≤ |u a * p.coeff (m+1)| + |v a * p.coeff m| := aux_abs_add
        _ ≤ (B - 1) * B ^ s'.card + 1 * B ^ s'.card := add_le_add h2 h3
        _ = B ^ s'.card * (B - 1 + 1) := by ring
        _ = B ^ s'.card * B := by rw [sub_add_cancel]
        _ = B ^ (s'.card + 1) := (pow_succ B s'.card).symm

lemma coeff_P_le {x : Fin t → ℤ} {B : ℤ} (hB : 1 ≤ B) (hx : ∀ i, |x i| ≤ B - 1) (i : Fin t) (n : ℕ) :
    |(P x i).coeff n| ≤ B ^ (t - 1) := by
  have he : (P x i) = ∏ j ∈ Finset.univ.erase i,
      (C (if j < i then -x j else x j) + C (if j < i then (1:ℤ) else (-1:ℤ)) * X : ℤ[X]) := by
    unfold P
    refine Finset.prod_congr (M := ℤ[X]) rfl (fun j hj => ?_)
    rcases lt_trichotomy j i with h | h | h
    · rw [if_pos h, if_pos h, if_pos h]; exact linF1
    · exact ((Finset.mem_erase.mp hj).1 h).elim
    · rw [if_neg (by omega : ¬ (j < i)), if_neg (by omega : ¬ (j < i)), if_neg (by omega : ¬ (j < i))]
      exact linF2
  rw [he]
  have hcard : (Finset.univ.erase i).card = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hmain := coeff_prod_linear_le (s := Finset.univ.erase i)
    (u := fun j => if j < i then -x j else x j)
    (v := fun j => if j < i then (1:ℤ) else (-1:ℤ)) (B := B) hB
    (fun j hj => if h : j < i then by simpa [h] using hx j else by simpa [h] using hx j)
    (fun j hj => if h : j < i then by simpa [h] else by simpa [h])
  rw [hcard] at hmain
  exact hmain n

lemma E_pos {x : Fin t → ℤ} (hx : StrictMono x) (i : Fin t) : 1 ≤ E x i := by
  unfold E
  have h0 : ∀ j ∈ Finset.univ.erase i, (1 : ℤ) ≤ |x i - x j| := by
    intro j hj
    have hj' : j ≠ i := (Finset.mem_erase.mp hj).1
    refine aux_one_le_abs ?_
    intro heq
    rcases lt_trichotomy j i with h | h | h
    · have := hx h; omega
    · exact absurd h hj'
    · have := hx h; omega
  calc (1 : ℤ) = ∏ j ∈ Finset.univ.erase i, (1 : ℤ) := (Finset.prod_const_one).symm
    _ ≤ ∏ j ∈ Finset.univ.erase i, |x i - x j| :=
        Finset.prod_le_prod (fun _ _ => by omega) (fun j hj => h0 j hj)

lemma E_nonneg {x : Fin t → ℤ} (i : Fin t) : 0 ≤ E x i := by
  unfold E
  exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)

lemma E_le {x : Fin t → ℤ} {B : ℤ} (hB : 1 ≤ B)
    (hx : ∀ i j : Fin t, i ≠ j → |x i - x j| ≤ B - 1) (i : Fin t) : E x i ≤ B ^ (t - 1) := by
  unfold E
  have h0 : ∀ j ∈ Finset.univ.erase i, |x i - x j| ≤ B := by
    intro j hj
    exact ((hx i j (Ne.symm (Finset.mem_erase.mp hj).1)).trans (by omega))
  have h1 : ∏ j ∈ Finset.univ.erase i, |x i - x j| ≤ ∏ j ∈ Finset.univ.erase i, B :=
    Finset.prod_le_prod (fun _ _ => abs_nonneg _) h0
  have h2 : ∏ j ∈ Finset.univ.erase i, (B : ℤ) = B ^ (Finset.univ.erase i).card := Finset.prod_const _
  have h3 : (Finset.univ.erase i).card = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  exact h1.trans (by rw [h2, h3])

def TE (x : Fin t → ℤ) : ℤ := ∏ i : Fin t, E x i
def TW (x : Fin t → ℤ) (i : Fin t) : ℤ := ∏ k ∈ Finset.univ.erase i, E x k

lemma TE_eq_TW {x : Fin t → ℤ} (i : Fin t) : E x i * TW x i = TE x :=
  Finset.mul_prod_erase Finset.univ (E x) (Finset.mem_univ i)

lemma TE_pos {x : Fin t → ℤ} (hx : StrictMono x) : 1 ≤ TE x := by
  unfold TE
  have h0 : ∀ i : Fin t, (1 : ℤ) ≤ E x i := fun i => E_pos hx i
  calc (1 : ℤ) = ∏ i : Fin t, (1 : ℤ) := Finset.prod_const_one.symm
    _ ≤ ∏ i : Fin t, E x i := Finset.prod_le_prod (fun _ _ => by omega) (fun i _ => h0 i)

lemma TE_le {x : Fin t → ℤ} {B : ℤ} (hB : 1 ≤ B)
    (hx : ∀ i j : Fin t, i ≠ j → |x i - x j| ≤ B - 1) : TE x ≤ B ^ (t * (t - 1)) := by
  unfold TE
  have h1b : ∀ n : ℕ, (1 : ℤ) ≤ B ^ n := by
    intro n
    have : B ^ 0 ≤ B ^ n := aux_pow_le hB (Nat.zero_le n)
    simpa using this
  have h1 : ∏ i : Fin t, E x i ≤ ∏ i : Fin t, B ^ (t - 1) :=
    Finset.prod_le_prod (fun i _ => E_nonneg i) (fun i _ => E_le hB hx i)
  have h2 : ∏ i : Fin t, (B ^ (t - 1) : ℤ) = B ^ (t * (t - 1)) := by
    rw [show (∏ i : Fin t, (B ^ (t-1) : ℤ)) = (B ^ (t-1)) ^ (Finset.card (Finset.univ : Finset (Fin t))) from
      Finset.prod_const _, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  exact h1.trans (by rw [h2])

lemma TW_le {x : Fin t → ℤ} {B : ℤ} (hB : 1 ≤ B)
    (hx : ∀ i j : Fin t, i ≠ j → |x i - x j| ≤ B - 1) (i : Fin t) :
    TW x i ≤ B ^ ((t - 1) * (t - 1)) := by
  unfold TW
  have h1b : ∀ n : ℕ, (1 : ℤ) ≤ B ^ n := by
    intro n
    have : B ^ 0 ≤ B ^ n := aux_pow_le hB (Nat.zero_le n)
    simpa using this
  have h1 : ∏ k ∈ Finset.univ.erase i, E x k ≤ ∏ k ∈ Finset.univ.erase i, B ^ (t - 1) :=
    Finset.prod_le_prod (fun k _ => E_nonneg k) (fun k hk => E_le hB hx k)
  have h2 : ∏ k ∈ Finset.univ.erase i, (B ^ (t - 1) : ℤ)
      = B ^ ((t - 1) * (Finset.univ.erase i).card) := by
    rw [Finset.prod_const, ← pow_mul]
  have h3 : (Finset.univ.erase i).card = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [h3] at h2
  exact h1.trans (by rw [h2])

noncomputable def FF (x y : Fin t → ℤ) : ℤ[X] :=
  ∑ i : Fin t, C ((2*(i:ℤ)+1) * TW x i * TE y) * P x i

noncomputable def GG (x y : Fin t → ℤ) : ℤ[X] :=
  ∑ i : Fin t, C ((2*(i:ℤ)+2) * TW y i * TE x) * P y i

lemma eval_sum (p : Fin t → ℤ[X]) (z : ℤ) : (∑ i : Fin t, p i).eval z = ∑ i : Fin t, (p i).eval z :=
  eval_finset_sum _ _ _

lemma eval_FF {x y : Fin t → ℤ} (hx : StrictMono x) (k : Fin t) :
    (FF x y).eval (x k) = (2*(k:ℤ)+1) * TE x * TE y := by
  unfold FF
  rw [eval_sum]
  have h1 : ∀ i : Fin t, i ≠ k → (C ((2*(i:ℤ)+1) * TW x i * TE y) * P x i).eval (x k) = 0 := by
    intro i hi
    rw [eval_mul, eval_C, eval_P_other hi]
    simp
  rw [Finset.sum_eq_single k (fun i _ hi => h1 i hi) (by simp)]
  rw [eval_mul, eval_C]
  rw [eval_P_self hx]
  have h2 : (2*(k:ℤ)+1) * TW x k * TE y * E x k = (2*(k:ℤ)+1) * TE y * (TW x k * E x k) := by ring
  rw [h2, mul_comm (TW x k) (E x k), TE_eq_TW]
  ring

lemma eval_GG {x y : Fin t → ℤ} (hy : StrictMono y) (k : Fin t) :
    (GG x y).eval (y k) = (2*(k:ℤ)+2) * TE x * TE y := by
  unfold GG
  rw [eval_sum]
  have h1 : ∀ i : Fin t, i ≠ k → (C ((2*(i:ℤ)+2) * TW y i * TE x) * P y i).eval (y k) = 0 := by
    intro i hi
    rw [eval_mul, eval_C, eval_P_other hi]
    simp
  rw [Finset.sum_eq_single k (fun i _ hi => h1 i hi) (by simp)]
  rw [eval_mul, eval_C]
  rw [eval_P_self hy]
  have h2 : (2*(k:ℤ)+2) * TW y k * TE x * E y k = (2*(k:ℤ)+2) * TE x * (TW y k * E y k) := by ring
  rw [h2, mul_comm (TW y k) (E y k), TE_eq_TW]
  try ring

lemma natDegree_sum_bound {s : Finset ι} {f : ι → ℤ[X]} {d : ℕ}
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simpa using natDegree_zero
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (natDegree_add_le _ _).trans
      (max_le_iff.mpr ⟨hf a (Finset.mem_insert_self a s'),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))⟩)

lemma natDegree_FF_le {x y : Fin t → ℤ} : (FF x y).natDegree ≤ t - 1 := by
  unfold FF
  refine natDegree_sum_bound (f := fun i : Fin t => C ((2*(i:ℤ)+1) * TW x i * TE y) * P x i)
    (d := t - 1) (fun i _ => ?_)
  exact le_trans (natDegree_C_mul_le _ _) (natDegree_P_le i)

lemma natDegree_GG_le {x y : Fin t → ℤ} : (GG x y).natDegree ≤ t - 1 := by
  unfold GG
  refine natDegree_sum_bound (f := fun i : Fin t => C ((2*(i:ℤ)+2) * TW y i * TE x) * P y i)
    (d := t - 1) (fun i _ => ?_)
  exact le_trans (natDegree_C_mul_le _ _) (natDegree_P_le i)


lemma aux_one_le_mul {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  calc (1:ℤ) = 1*1 := by ring
    _ ≤ a*b := aux_mul_le ha hb (by omega) (by linarith)

lemma aux_pow_le_base {A B : ℤ} (hA : 0 ≤ A) (hAB : A ≤ B) : ∀ n : ℕ, A ^ n ≤ B ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_add, pow_one, pow_add, pow_one]
    exact aux_mul_le ih hAB hA (pow_nonneg (by omega : (0 : ℤ) ≤ B) k)

lemma aux_E2 (t : ℕ) : (t-1)*(t-1) + t*(t-1) + (t-1) ≤ 2*t*t := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; simp
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have hu : u + 1 - 1 = u := by omega
    rw [hu]
    nlinarith

lemma coeff_FF_le {x y : Fin t → ℤ} {B : ℤ} (hB : 1 ≤ B) (hx : StrictMono x) (hy : StrictMono y)
    (hEx : ∀ i j : Fin t, i ≠ j → |x i - x j| ≤ B - 1)
    (hEy : ∀ i j : Fin t, i ≠ j → |y i - y j| ≤ B - 1)
    (hx0 : ∀ i, |x i| ≤ B - 1) (hy0 : ∀ i, |y i| ≤ B - 1) (n : ℕ) :
    |(FF x y).coeff n|
      ≤ (t : ℤ) * (2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1) + (t-1)) := by
  have h1b : ∀ k : ℕ, (1 : ℤ) ≤ B ^ k := by
    intro k
    have : B ^ 0 ≤ B ^ k := aux_pow_le hB (Nat.zero_le k)
    simpa using this
  unfold FF
  have hcs : (∑ i : Fin t, C ((2*(i:ℤ)+1) * TW x i * TE y) * P x i).coeff n
      = ∑ i : Fin t, (C ((2*(i:ℤ)+1) * TW x i * TE y) * P x i).coeff n := by simp
  rw [hcs]
  have h2 : |(∑ i : Fin t, (C ((2*(i:ℤ)+1) * TW x i * TE y) * P x i).coeff n)|
      ≤ ∑ i : Fin t, |(C ((2*(i:ℤ)+1) * TW x i * TE y) * P x i).coeff n| :=
    abs_sum_le_sum_abs _ _
  have h3 : ∑ i : Fin t, |(C ((2*(i:ℤ)+1) * TW x i * TE y) * P x i).coeff n|
      ≤ ∑ i : Fin t, ((2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1))) * B ^ (t-1) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h4 : (1 : ℤ) ≤ (2*(i:ℤ)+1) := by
      have : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
      omega
    have h5 : (1 : ℤ) ≤ TW x i := by
      unfold TW
      calc (1 : ℤ) = ∏ k ∈ Finset.univ.erase i, (1 : ℤ) := Finset.prod_const_one.symm
        _ ≤ ∏ k ∈ Finset.univ.erase i, E x k :=
            Finset.prod_le_prod (fun k _ => by omega) (fun k _ => E_pos hx k)
    have h6 : (1 : ℤ) ≤ TE y := TE_pos hy
    have hc : (1 : ℤ) ≤ (2*(i:ℤ)+1) * TW x i * TE y :=
      aux_one_le_mul (aux_one_le_mul h4 h5) h6
    have h7 : |(C ((2*(i:ℤ)+1) * TW x i * TE y) * P x i).coeff n|
        = |(2*(i:ℤ)+1) * TW x i * TE y| * |(P x i).coeff n| := by
      rw [coeff_C_mul, abs_mul]
    rw [h7]
    have h8 : |(2*(i:ℤ)+1) * TW x i * TE y| ≤ (2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1)) := by
      rw [abs_of_nonneg (by linarith [hc] : (0 : ℤ) ≤ _)]
      have h9 : (2*(i:ℤ)+1 : ℤ) ≤ 2*(t:ℤ) := by
        have hii : (i : ℕ) < t := Fin.isLt i
        have : (i : ℤ) ≤ (t : ℤ) := by omega
        omega
      have h10 : TW x i ≤ B ^ ((t-1)*(t-1)) := TW_le hB hEx i
      have h11 : TE y ≤ B ^ (t*(t-1)) := TE_le hB hEy
      have h12 : (2*(i:ℤ)+1) * TW x i ≤ 2*(t:ℤ) * B ^ ((t-1)*(t-1)) :=
        aux_mul_le h9 h10 (by linarith [h5]) (by linarith [h4])
      calc (2*(i:ℤ)+1) * TW x i * TE y
          ≤ (2*(t:ℤ) * B ^ ((t-1)*(t-1))) * TE y :=
            mul_le_mul_of_nonneg_right h12 (by linarith [h11])
        _ ≤ (2*(t:ℤ) * B ^ ((t-1)*(t-1))) * B ^ (t*(t-1)) :=
            mul_le_mul_of_nonneg_left h11 (by
              have : 0 ≤ B ^ ((t-1)*(t-1)) := pow_nonneg (by omega) _
              nlinarith)
        _ = (2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1)) := by
          rw [mul_assoc, ← pow_add]
    refine aux_mul_le h8 (coeff_P_le hB hx0 i n) (abs_nonneg _) ?_
    have : (0 : ℤ) ≤ B ^ ((t-1)*(t-1) + t*(t-1)) := pow_nonneg (by omega) _
    nlinarith [h8]
  have hC : ((2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1))) * B ^ (t-1)
      = (2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1) + (t-1)) := by
    rw [mul_assoc, ← pow_add]
  have h4 : ∑ i : Fin t, ((2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1))) * B ^ (t-1)
      = (t : ℤ) * (2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1) + (t-1)) := by
    rw [Finset.sum_congr rfl (fun _ _ => hC), Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
    ring
  exact h2.trans (h3.trans (le_of_eq h4))

lemma coeff_GG_le {x y : Fin t → ℤ} {B : ℤ} (hB : 1 ≤ B) (hx : StrictMono x) (hy : StrictMono y)
    (hEx : ∀ i j : Fin t, i ≠ j → |x i - x j| ≤ B - 1)
    (hEy : ∀ i j : Fin t, i ≠ j → |y i - y j| ≤ B - 1)
    (hx0 : ∀ i, |x i| ≤ B - 1) (hy0 : ∀ i, |y i| ≤ B - 1) (n : ℕ) :
    |(GG x y).coeff n|
      ≤ (t : ℤ) * (2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1) + (t-1)) := by
  have h1b : ∀ k : ℕ, (1 : ℤ) ≤ B ^ k := by
    intro k
    have : B ^ 0 ≤ B ^ k := aux_pow_le hB (Nat.zero_le k)
    simpa using this
  unfold GG
  have hcs : (∑ i : Fin t, C ((2*(i:ℤ)+2) * TW y i * TE x) * P y i).coeff n
      = ∑ i : Fin t, (C ((2*(i:ℤ)+2) * TW y i * TE x) * P y i).coeff n := by simp
  rw [hcs]
  have h2 : |(∑ i : Fin t, (C ((2*(i:ℤ)+2) * TW y i * TE x) * P y i).coeff n)|
      ≤ ∑ i : Fin t, |(C ((2*(i:ℤ)+2) * TW y i * TE x) * P y i).coeff n| :=
    abs_sum_le_sum_abs _ _
  have h3 : ∑ i : Fin t, |(C ((2*(i:ℤ)+2) * TW y i * TE x) * P y i).coeff n|
      ≤ ∑ i : Fin t, ((2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1))) * B ^ (t-1) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h4g : (1 : ℤ) ≤ (2*(i:ℤ)+2) := by
      have : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
      omega
    have h5 : (1 : ℤ) ≤ TW y i := by
      unfold TW
      calc (1 : ℤ) = ∏ k ∈ Finset.univ.erase i, (1 : ℤ) := Finset.prod_const_one.symm
        _ ≤ ∏ k ∈ Finset.univ.erase i, E y k :=
            Finset.prod_le_prod (fun k _ => by omega) (fun k _ => E_pos hy k)
    have h6 : (1 : ℤ) ≤ TE x := TE_pos hx
    have hc : (1 : ℤ) ≤ (2*(i:ℤ)+2) * TW y i * TE x :=
      aux_one_le_mul (aux_one_le_mul h4g h5) h6
    have h7 : |(C ((2*(i:ℤ)+2) * TW y i * TE x) * P y i).coeff n|
        = |(2*(i:ℤ)+2) * TW y i * TE x| * |(P y i).coeff n| := by
      rw [coeff_C_mul, abs_mul]
    rw [h7]
    have h8 : |(2*(i:ℤ)+2) * TW y i * TE x| ≤ (2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1)) := by
      rw [abs_of_nonneg (by linarith [hc] : (0 : ℤ) ≤ _)]
      have h9 : (2*(i:ℤ)+2 : ℤ) ≤ 2*(t:ℤ) := by
        have hii : (i : ℕ) < t := Fin.isLt i
        have : (i : ℤ) ≤ (t : ℤ) := by omega
        omega
      have h10 : TW y i ≤ B ^ ((t-1)*(t-1)) := TW_le hB hEy i
      have h11 : TE x ≤ B ^ (t*(t-1)) := TE_le hB hEx
      have h12 : (2*(i:ℤ)+2) * TW y i ≤ 2*(t:ℤ) * B ^ ((t-1)*(t-1)) :=
        aux_mul_le h9 h10 (by linarith [h5]) (by linarith [h4g])
      calc (2*(i:ℤ)+2) * TW y i * TE x
          ≤ (2*(t:ℤ) * B ^ ((t-1)*(t-1))) * TE x :=
            mul_le_mul_of_nonneg_right h12 (by linarith [h11])
        _ ≤ (2*(t:ℤ) * B ^ ((t-1)*(t-1))) * B ^ (t*(t-1)) :=
            mul_le_mul_of_nonneg_left h11 (by
              have : 0 ≤ B ^ ((t-1)*(t-1)) := pow_nonneg (by omega) _
              nlinarith)
        _ = (2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1)) := by
          rw [mul_assoc, ← pow_add]
    refine aux_mul_le h8 (coeff_P_le hB hy0 i n) (abs_nonneg _) ?_
    have : (0 : ℤ) ≤ B ^ ((t-1)*(t-1) + t*(t-1)) := pow_nonneg (by omega) _
    nlinarith [h8]
  have hC : ((2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1))) * B ^ (t-1)
      = (2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1) + (t-1)) := by
    rw [mul_assoc, ← pow_add]
  have h4 : ∑ i : Fin t, ((2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1))) * B ^ (t-1)
      = (t : ℤ) * (2*(t:ℤ)) * B ^ ((t-1)*(t-1) + t*(t-1) + (t-1)) := by
    rw [Finset.sum_congr rfl (fun _ _ => hC), Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
    ring
  exact h2.trans (h3.trans (le_of_eq h4))

lemma interlaces_FF_GG {x y : Fin t → ℤ} (hx : StrictMono x) (hy : StrictMono y) :
    interlaces x y (FF x y) (GG x y) := by
  have hT : (1 : ℤ) ≤ TE x * TE y :=
    aux_one_le_mul (TE_pos hx) (TE_pos hy)
  constructor
  · intro i
    rw [eval_FF hx, eval_GG hy]
    have hi : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
    nlinarith
  · intro i j hij
    rw [eval_GG hy, eval_FF hx]
    have h1 : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
    have h2 : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
    nlinarith

lemma final_bound (t : ℕ) (M : ℤ) (hM : 1 ≤ M) :
    (t : ℤ) * (2*(t:ℤ)) * (M+2) ^ ((t-1)*(t-1) + t*(t-1) + (t-1)) ≤ heightBound t M := by
  have h1 : (t : ℤ) * (2*(t:ℤ)) ≤ (t : ℤ) * (2*(t:ℤ)+1) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h2 : (M + 2 : ℤ) ≤ (M+1)^2 := by
    nlinarith
  have h3 : (0 : ℤ) ≤ M + 2 := by omega
  have hE : (t-1)*(t-1) + t*(t-1) + (t-1) ≤ 2*t*t := aux_E2 t
  have h4 : 2 * ((t-1)*(t-1) + t*(t-1) + (t-1)) ≤ 4*t*t + t := by
    calc 2 * ((t-1)*(t-1) + t*(t-1) + (t-1)) ≤ 2 * (2*t*t) := Nat.mul_le_mul_left 2 hE
      _ ≤ 4*t*t + t := by ring_nf; omega
  have h5 : (M+2 : ℤ) ^ ((t-1)*(t-1) + t*(t-1) + (t-1)) ≤ (M+1) ^ (4*t*t + t) := by
    refine le_trans (aux_pow_le_base h3 h2 _) ?_
    rw [← pow_mul]
    exact aux_pow_le (by omega) h4
  refine aux_mul_le h1 h5 (pow_nonneg h3 _) ?_
  positivity

lemma strict_of_mono_ne [LinearOrder α] {f : Fin t → α} (hf : Monotone f)
    (hne : ∀ i j : Fin t, i < j → f i ≠ f j) : StrictMono f := by
  intro i j hij
  refine lt_of_le_of_ne (hf (le_of_lt hij)) (hne i j hij)

theorem part1 (t : ℕ) (M : ℤ) (hM : 1 ≤ M) (a b : Fin t → ℤ)
    (ham : Monotone a) (hbm : Monotone b) (ha : ∀ i, 0 < a i ∧ a i < M) (hb : ∀ i, 0 < b i ∧ b i < M) :
    ((∃ f g : ℤ[X], interlaces a b f g) ↔ StrictMono a ∧ StrictMono b) ∧
    (StrictMono a → StrictMono b → ∃ f g : ℤ[X], interlaces a b f g ∧
      max f.natDegree g.natDegree ≤ t-1 ∧ ∀ k, max |f.coeff k| |g.coeff k| ≤ heightBound t M) := by
  constructor
  · constructor
    · rintro ⟨f, g, h1, h2⟩
      refine ⟨strict_of_mono_ne ham ?_, strict_of_mono_ne hbm ?_⟩
      · intro i j hij heq
        have ha1 := h1 i
        have ha2 := h2 i j hij
        have ha3 := h1 j
        rw [heq] at ha1
        omega
      · intro i j hij heq
        have ha1 := h1 i
        have ha2 := h2 i j hij
        have ha3 := h1 j
        rw [heq.symm] at ha3
        omega
    · intro h
      obtain ⟨hxa, hya⟩ := h
      exact Exists.intro (FF a b) (Exists.intro (GG a b) (interlaces_FF_GG hxa hya))
  · intro hxa hya
    have hB : (1 : ℤ) ≤ M + 2 := by omega
    have hEx : ∀ i j : Fin t, i ≠ j → |a i - a j| ≤ (M+2) - 1 := by
      intro i j hij
      have h1 := ha i
      have h2 := ha j
      have h3 : |a i - a j| ≤ M - 1 := by
        have : a i ≤ M - 1 := by omega
        have : a j ≤ M - 1 := by omega
        rw [abs_le]
        constructor <;> omega
      omega
    have hEy : ∀ i j : Fin t, i ≠ j → |b i - b j| ≤ (M+2) - 1 := by
      intro i j hij
      have h1 := hb i
      have h2 := hb j
      have h3 : |b i - b j| ≤ M - 1 := by
        have : b i ≤ M - 1 := by omega
        have : b j ≤ M - 1 := by omega
        rw [abs_le]
        constructor <;> omega
      omega
    have hax0 : ∀ i, |a i| ≤ (M+2) - 1 := by
      intro i
      have h1 := ha i
      have : a i ≤ M - 1 := by omega
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ a i)]
      omega
    have hbx0 : ∀ i, |b i| ≤ (M+2) - 1 := by
      intro i
      have h1 := hb i
      have : b i ≤ M - 1 := by omega
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ b i)]
      omega
    have hmain : interlaces a b (FF a b) (GG a b) ∧
        max (FF a b).natDegree (GG a b).natDegree ≤ t - 1 ∧
        ∀ k, max |(FF a b).coeff k| |(GG a b).coeff k| ≤ heightBound t M := by
      refine And.intro (interlaces_FF_GG hxa hya)
        (And.intro (max_le natDegree_FF_le natDegree_GG_le) ?_)
      intro k
      have hf := coeff_FF_le hB hxa hya hEx hEy hax0 hbx0 k
      have hg := coeff_GG_le hB hxa hya hEx hEy hax0 hbx0 k
      have hfin := final_bound t M hM
      rw [max_le_iff]
      exact ⟨hf.trans hfin, hg.trans hfin⟩
    refine Exists.intro (FF a b) ?_
    refine Exists.intro (GG a b) ?_
    exact hmain


end OMA.Aux

namespace OMA.Aux2
open Polynomial Finset OMA.S_mo_334885

def aseq' (s n : ℕ) : ℤ :=
  ((if n < 3*s then n + 1 + n/3 else 5*s + 1 + (n - 3*s) : ℕ) : ℤ)

def bseq' (s n : ℕ) : ℤ :=
  ((if n < 3*s then n + 1 + (n+2)/3 else 4*s + 1 + (n - 3*s) : ℕ) : ℤ)

def aseq (s : ℕ) : Fin (4*s) → ℤ := fun k => aseq' s k.val
def bseq (s : ℕ) : Fin (4*s) → ℤ := fun k => bseq' s k.val

theorem strictMono_aseq {s : ℕ} (hs : 1 ≤ s) : StrictMono (aseq s) := by
  intro i j hij
  have hi : (i : ℕ) < 4*s := Fin.isLt i
  have hj : (j : ℕ) < 4*s := Fin.isLt j
  have hij' : (i : ℕ) < (j : ℕ) := Fin.lt_def.mpr hij
  unfold aseq aseq'
  norm_cast
  split <;> split <;> omega

theorem strictMono_bseq {s : ℕ} (hs : 1 ≤ s) : StrictMono (bseq s) := by
  intro i j hij
  have hi : (i : ℕ) < 4*s := Fin.isLt i
  have hj : (j : ℕ) < 4*s := Fin.isLt j
  have hij' : (i : ℕ) < (j : ℕ) := Fin.lt_def.mpr hij
  unfold bseq bseq'
  norm_cast
  split <;> split <;> omega

theorem range_aseq {s : ℕ} (hs : 1 ≤ s) : ∀ i : Fin (4*s), 0 < aseq s i ∧ aseq s i < 6*(s:ℤ)+1 := by
  intro i
  have hi : (i : ℕ) < 4*s := Fin.isLt i
  unfold aseq aseq'
  norm_cast
  split <;> constructor <;> omega

theorem range_bseq {s : ℕ} (hs : 1 ≤ s) : ∀ i : Fin (4*s), 0 < bseq s i ∧ bseq s i < 6*(s:ℤ)+1 := by
  intro i
  have hi : (i : ℕ) < 4*s := Fin.isLt i
  unfold bseq bseq'
  norm_cast
  split <;> constructor <;> omega

-- values at block indices
theorem aseq_3m {s m : ℕ} (hm : m < s) : aseq s ⟨3*m, by omega⟩ = 4*(m:ℤ) + 1 := by
  have h1 : (⟨(3:ℕ)*m, by omega⟩ : Fin (4*s)).val = 3*m := rfl
  unfold aseq
  rw [h1, aseq', if_pos (show (3:ℕ)*m < 3*s by omega)]
  have h2 : (3:ℕ)*m/3 = m := by omega
  rw [h2]
  norm_cast
  ring

theorem aseq_3m2 {s m : ℕ} (hm : m < s) : aseq s ⟨3*m+2, by omega⟩ = 4*(m:ℤ) + 3 := by
  have h1 : (⟨(3:ℕ)*m+2, by omega⟩ : Fin (4*s)).val = 3*m+2 := rfl
  unfold aseq
  rw [h1, aseq', if_pos (show (3:ℕ)*m+2 < 3*s by omega)]
  have h2 : ((3:ℕ)*m+2)/3 = m := by omega
  rw [h2]
  norm_cast
  ring

theorem bseq_3m {s m : ℕ} (hm : m < s) : bseq s ⟨3*m, by omega⟩ = 4*(m:ℤ) + 1 := by
  have h1 : (⟨(3:ℕ)*m, by omega⟩ : Fin (4*s)).val = 3*m := rfl
  unfold bseq
  rw [h1, bseq', if_pos (show (3:ℕ)*m < 3*s by omega)]
  have h2 : ((3:ℕ)*m+2)/3 = m := by omega
  rw [h2]
  norm_cast
  ring

theorem bseq_3m1 {s m : ℕ} (hm : m < s) : bseq s ⟨3*m+1, by omega⟩ = 4*(m:ℤ) + 3 := by
  have h1 : (⟨(3:ℕ)*m+1, by omega⟩ : Fin (4*s)).val = 3*m+1 := rfl
  unfold bseq
  rw [h1, bseq', if_pos (show (3:ℕ)*m+1 < 3*s by omega)]
  have h2 : ((3:ℕ)*m+3)/3 = m+1 := by omega
  rw [h2]
  norm_cast
  ring

lemma root_of_neg_pos {p : ℝ[X]} {x y : ℝ} (hxy : x < y) (hx : p.eval x < 0) (hy : 0 < p.eval y) :
    ∃ r, x < r ∧ r < y ∧ p.eval r = 0 := by
  obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo (le_of_lt hxy)
    (Polynomial.continuous (p := p)).continuousOn (Set.mem_Ioo.mpr ⟨hx, hy⟩)
  exact ⟨r, hr.1, hr.2, hre⟩

lemma root_of_pos_neg {p : ℝ[X]} {x y : ℝ} (hxy : x < y) (hx : 0 < p.eval x) (hy : p.eval y < 0) :
    ∃ r, x < r ∧ r < y ∧ p.eval r = 0 := by
  obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo' (le_of_lt hxy)
    (Polynomial.continuous (p := p)).continuousOn (Set.mem_Ioo.mpr ⟨hy, hx⟩)
  exact ⟨r, hr.1, hr.2, hre⟩

theorem part2 (s : ℕ) (hs : 1 ≤ s) :
    ∃ a b : Fin (4*s) → ℤ, StrictMono a ∧ StrictMono b ∧
      (∀ i, 0 < a i ∧ a i < 6*(s:ℤ)+1) ∧ (∀ i, 0 < b i ∧ b i < 6*(s:ℤ)+1) ∧
      ∀ f g : ℤ[X], interlaces a b f g → 2*s-1 ≤ max f.natDegree g.natDegree := by
  refine ⟨aseq s, bseq s, strictMono_aseq hs, strictMono_bseq hs, range_aseq hs, range_bseq hs, ?_⟩
  intro f g hfg
  set P := f - g with hPdef
  have hneg : ∀ m : ℕ, m < s → P.eval (4*(m:ℤ)+1) < 0 := by
    intro m hm
    have h1 := hfg.1 ⟨3*m, by omega⟩
    rw [aseq_3m hm, bseq_3m hm] at h1
    rw [hPdef, eval_sub]
    omega
  have hpos : ∀ m : ℕ, m < s → 0 < P.eval (4*(m:ℤ)+3) := by
    intro m hm
    have h2 := hfg.2 (⟨3*m+1, by omega⟩ : Fin (4*s)) (⟨3*m+2, by omega⟩ : Fin (4*s))
      (Fin.mk_lt_mk.mpr (by omega))
    rw [bseq_3m1 hm, aseq_3m2 hm] at h2
    rw [hPdef, eval_sub]
    omega
  set Pr : ℝ[X] := P.map (algebraMap ℤ ℝ) with hPrdef
  have hmap : ∀ (x : ℤ), Pr.eval (x : ℝ) = ↑(P.eval x) := by
    intro x
    have h1 : Pr.eval (algebraMap ℤ ℝ x) = algebraMap ℤ ℝ (P.eval x) := by
      rw [hPrdef, eval_map, eval₂_hom]
    exact h1
  have hA : ∀ m : ℕ, m < s → Pr.eval ((4*(m:ℤ)+1 : ℤ) : ℝ) < 0 := by
    intro m hm
    rw [hmap]
    exact_mod_cast hneg m hm
  have hB : ∀ m : ℕ, m < s → 0 < Pr.eval ((4*(m:ℤ)+3 : ℤ) : ℝ) := by
    intro m hm
    rw [hmap]
    exact_mod_cast hpos m hm
  have hroot : ∀ i : Fin (2*s-1),
      ∃ x : ℝ, ((2*i.val+1 : ℤ) : ℝ) < x ∧ x < ((2*i.val+3 : ℤ) : ℝ) ∧ Pr.eval x = 0 := by
    intro i
    have hi : (i : ℕ) < 2*s - 1 := Fin.isLt i
    by_cases hpar : i.val % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, i.val = 2*m := ⟨i.val/2, by omega⟩
      have hm' : m < s := by omega
      have hz1 : ((2*i.val+1 : ℤ) : ℝ) = ((4*(m:ℤ)+1 : ℤ) : ℝ) := by
        rw [hm]; push_cast; ring
      have hz2 : ((2*i.val+3 : ℤ) : ℝ) = ((4*(m:ℤ)+3 : ℤ) : ℝ) := by
        rw [hm]; push_cast; ring
      have hlt : ((2*i.val+1 : ℤ) : ℝ) < ((2*i.val+3 : ℤ) : ℝ) := by
        norm_cast; omega
      obtain ⟨x, hx1, hx2, hx3⟩ :=
        root_of_neg_pos hlt (by rw [hz1]; exact hA m hm')
          (by rw [hz2]; exact hB m hm')
      exact ⟨x, hx1, hx2, hx3⟩
    · obtain ⟨m, hm⟩ : ∃ m, i.val = 2*m+1 := ⟨i.val/2, by omega⟩
      have hm' : m + 1 < s := by omega
      have hz1 : ((2*i.val+1 : ℤ) : ℝ) = ((4*(m:ℤ)+3 : ℤ) : ℝ) := by
        rw [hm]; push_cast; ring
      have hz2 : ((2*i.val+3 : ℤ) : ℝ) = ((4*((m+1 : ℕ):ℤ)+1 : ℤ) : ℝ) := by
        rw [hm]; push_cast; ring
      have hlt : ((2*i.val+1 : ℤ) : ℝ) < ((2*i.val+3 : ℤ) : ℝ) := by
        norm_cast; omega
      obtain ⟨x, hx1, hx2, hx3⟩ :=
        root_of_pos_neg hlt (by rw [hz1]; exact hB m (by omega))
          (by rw [hz2]; exact hA (m+1) hm')
      exact ⟨x, hx1, hx2, hx3⟩
  choose r hr using hroot
  have hinject : Function.Injective r := by
    intro i j hij
    by_cases h : i = j
    · exact h
    · rcases lt_trichotomy i j with hlt | hlt | hlt
      · exfalso
        have h1 := hr i
        have h2 := hr j
        have h3 : ((2*i.val+3 : ℤ) : ℝ) ≤ ((2*j.val+1 : ℤ) : ℝ) := by
          have h4 : (2*i.val+3 : ℕ) ≤ (2*j.val+1 : ℕ) := by
            have : (i : ℕ) + 1 ≤ (j : ℕ) := Fin.lt_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mpr hlt))
            omega
          exact_mod_cast h4
        linarith
      · exfalso; exact h hlt
      · exfalso
        have h1 := hr i
        have h2 := hr j
        have h3 : ((2*j.val+3 : ℤ) : ℝ) ≤ ((2*i.val+1 : ℤ) : ℝ) := by
          have h4 : (2*j.val+3 : ℕ) ≤ (2*i.val+1 : ℕ) := by
            have : (j : ℕ) + 1 ≤ (i : ℕ) := Fin.lt_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mpr hlt))
            omega
          exact_mod_cast h4
        linarith
  set S : Finset ℝ := Finset.image r Finset.univ with hSdef
  have hcard : S.card = 2*s - 1 := by
    rw [hSdef, Finset.card_image_of_injective _ hinject, Finset.card_univ, Fintype.card_fin]
  have heval : ∀ x ∈ S, Pr.eval x = 0 := by
    intro x hx
    rw [hSdef] at hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (hr i).2.2
  have hs0 : 0 < s := by omega
  have hne : Pr ≠ 0 := by
    intro hcon
    have h1 := hA 0 hs0
    rw [hcon] at h1
    simp only [eval_zero] at h1
    linarith
  have hdeg : ((2*s-1 : ℕ) : WithBot ℕ) ≤ Pr.degree := by
    by_contra hcn
    refine absurd (Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (s := S) ?_ heval) hne
    · rw [hcard]
      exact lt_of_not_ge hcn
  have h2 : (2*s-1 : ℕ) ≤ Pr.natDegree := by
    have h3 : ((2*s-1 : ℕ) : WithBot ℕ) ≤ (Pr.natDegree : WithBot ℕ) :=
      hdeg.trans (Polynomial.degree_le_natDegree)
    exact WithBot.coe_le_coe.mp h3
  exact le_trans h2 (le_trans (natDegree_map_le) (natDegree_sub_le f g))

end OMA.Aux2

theorem OMA.solution : type_of% @OMA.S_mo_334885.main := by
  refine ⟨?_, ?_⟩
  · exact fun t M hM a b ham hbm ha hb => OMA.Aux.part1 t M hM a b ham hbm ha hb
  · intro l
    exact OMA.Aux2.part2 (2^l) (Nat.one_le_pow l 2 (by decide))
```
