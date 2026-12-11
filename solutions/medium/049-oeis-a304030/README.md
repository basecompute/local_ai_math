# 049 · A304030: a(n) is the number of steps at which the Collatz ('3x+1') trajectory of n crosses its initial value, or -1 if the number of crossi

- **Problem id:** `oeis-a304030` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A304030
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a304030 (open at launch; first solved there 2026-11-28; reference proof 34 lines)
- **Exactly what the model saw:** [`problems/medium/049-oeis-a304030/`](../../../problems/medium/049-oeis-a304030/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Some treatments of the Collatz conjecture view trajectories as starting to cycle when they reach 1, continuing with 4, 2, 1, 4, 2, 1, ..., while others view trajectories as terminating as soon as 1 is reached; this sequence treats trajectories as terminating at 1. · If the Collatz conjecture is true, then for n > 1, a(n) == n (mod 2). · If there exists any number n whose Collatz trajectory enters a cycle that includes values above and below n, then the number of crossings would be infinite. If the Collatz conjecture is true, then there exists no such value of n.

## Lean target

`OMA.S_oeis_a304030.main` in `OMAStatements.S_oeis_a304030`:

```lean
theorem main : (∀ m : ℕ, 1 ≤ m → ∃ t, x m t = 1) →
    ∀ n : ℕ, 1 < n → crossings n % 2 = n % 2
```

## Outcome

**Solved** on attempt 1 of 3 (47,859 output tokens, proof).

Totals over all attempts: 1 attempt(s), 47,859 output tokens, 1,187,130 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 47,859 | 76,615 | 1,187,130 | 39 | 40 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a304030
import Mathlib

namespace OMA.Aux

open OMA.S_oeis_a304030

theorem bool_two (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

theorem x_stop (n : ℕ) (h : ∃ t, x n t = 1) : x n (stop n) = 1 := by
  have hset : ({t : ℕ | x n t = 1} : Set ℕ).Nonempty := by
    obtain ⟨t, ht⟩ := h; exact ⟨t, ht⟩
  exact Nat.sInf_mem hset

theorem x_lt_stop (n t : ℕ) (h : ∃ s, x n s = 1) (ht : t < stop n) : x n t ≠ 1 := by
  have hb : BddBelow ({s : ℕ | x n s = 1} : Set ℕ) := ⟨0, fun s _ => Nat.zero_le s⟩
  intro hc
  have : stop n ≤ t := csInf_le hb hc
  omega

theorem x_zero (n : ℕ) : x n 0 = n := by
  show collatz^[0] n = n
  simp

theorem x_one (n : ℕ) : x n 1 = collatz n := by
  show collatz^[1] n = collatz n
  simp

theorem x_add (n a b : ℕ) : x n (a + b) = x (x n a) b := by
  show collatz^[a + b] n = collatz^[b] (collatz^[a] n)
  rw [add_comm, Function.iterate_add_apply]

theorem x_mul (n t q : ℕ) (h : x n t = n) : x n (t * q) = n := by
  have key : (collatz^[t])^[q] n = n := Function.iterate_fixed h q
  show collatz^[t * q] n = n
  rw [Function.iterate_mul]
  exact key

theorem no_return (n : ℕ) (hn : 1 < n) (h : ∃ t, x n t = 1) :
    ∀ t, 1 ≤ t → t ≤ stop n → x n t ≠ n := by
  intro t ht1 htL
  by_contra hc
  have hstop : x n (stop n) = 1 := x_stop n h
  have htne : t ≠ stop n := by
    intro he; subst he; rw [hstop] at hc; omega
  have hlt : t < stop n := Nat.lt_of_le_of_ne htL htne
  have hp : x n (t * (stop n / t)) = n := x_mul n t (stop n / t) hc
  have hEq : x n (stop n) = x n (stop n % t) := by
    have h2 : t * (stop n / t) + stop n % t = stop n := Nat.div_add_mod (stop n) t
    calc x n (stop n)
        = x n (t * (stop n / t) + stop n % t) := congr_arg (x n) h2.symm
      _ = x (x n (t * (stop n / t))) (stop n % t) := x_add n _ _
      _ = x n (stop n % t) := congr_arg (fun k => x k (stop n % t)) hp
  have hmod : stop n % t < stop n :=
    Nat.lt_trans (Nat.mod_lt _ (by omega)) hlt
  exact x_lt_stop n (stop n % t) h hmod (by rw [← hEq]; exact hstop)

theorem parity_sign (f : ℕ → Bool) : ∀ L, 1 ≤ L →
    (((Finset.Ico 1 L).filter fun t => f t ≠ f (t + 1)).card) % 2 =
      if f 1 = f L then 0 else 1 := by
  intro L
  induction L with
  | zero => intro h; exact absurd h (by omega)
  | succ L ih =>
    intro hL
    by_cases hcase : L = 0
    · subst hcase
      simp
    · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hcase
      have IH := ih hL1
      have hIco : Finset.Ico 1 (L + 1) = insert L (Finset.Ico 1 L) := by
        ext t
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot : L ∉ (Finset.Ico 1 L).filter (fun t => f t ≠ f (t + 1)) := by
        intro hm; rw [Finset.mem_filter, Finset.mem_Ico] at hm; omega
      rw [hIco, Finset.filter_insert]
      by_cases hb : f L ≠ f (L + 1)
      · rw [if_pos hb, Finset.card_insert_of_notMem hnot]
        rcases (bool_two (f 1)) with h1 | h1 <;>
          rcases (bool_two (f L)) with hL' | hL' <;>
            rcases (bool_two (f (L + 1))) with hn | hn <;>
              simp_all <;> omega
      · rw [if_neg hb]
        rcases (bool_two (f 1)) with h1 | h1 <;>
          rcases (bool_two (f L)) with hL' | hL' <;>
            rcases (bool_two (f (L + 1))) with hn | hn <;>
              simp_all <;> omega

theorem decide_pos_true (a : ℤ) (h : 0 < a) : decide (0 < a) = true := decide_eq_true h

theorem decide_pos_false (a : ℤ) (h : a ≤ 0) : decide (0 < a) = false := by
  rw [decide_eq_false]; omega

theorem prod_neg_iff_bool (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b < 0 ↔ (decide (0 < a)) ≠ (decide (0 < b)) := by
  have ha' : 0 < a ∨ a < 0 := by omega
  have hb' : 0 < b ∨ b < 0 := by omega
  rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;>
    simp [decide_pos_true, decide_pos_false, h1, h2, Int.mul_neg_iff] <;> omega

end OMA.Aux

open OMA.S_oeis_a304030

theorem OMA.solution : type_of% @OMA.S_oeis_a304030.main := by
  intro hCC n hn
  have hn1 : 1 ≤ n := by omega
  have hex : ∃ t, x n t = 1 := hCC n hn1
  have hstop : x n (stop n) = 1 := OMA.Aux.x_stop n hex
  have hLpos : 1 ≤ stop n := by
    by_contra h
    have hz : stop n = 0 := by omega
    rw [hz, OMA.Aux.x_zero n] at hstop
    omega
  have hnoRet := OMA.Aux.no_return n hn hex
  have hvnz : ∀ t, 1 ≤ t → t ≤ stop n → ((x n t : ℤ) - n) ≠ 0 := by
    intro t ht1 htL h
    apply hnoRet t ht1 htL
    have : ((x n t : ℤ)) = (n : ℤ) := by
      omega
    exact_mod_cast this
  have hseteq : (Finset.range (stop n)).filter
      (fun t => ((x n (t + 1) : ℤ) - n) * ((x n t : ℤ) - n) < 0)
      = (Finset.Ico 1 (stop n)).filter
        (fun t => decide (0 < ((x n t : ℤ) - n)) ≠ decide (0 < ((x n (t + 1) : ℤ) - n))) := by
    apply Finset.ext
    intro t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨ht, hprod⟩
      have ht0 : t ≠ 0 := by
        intro h0
        subst h0
        have hz : ((x n (0 : ℕ) : ℤ) - n) = 0 := by
          rw [OMA.Aux.x_zero]
          simp
        rw [hz] at hprod
        omega
      refine ⟨⟨by omega, ht⟩,
        (OMA.Aux.prod_neg_iff_bool _ _ (hvnz (t + 1) (by omega) (by omega))
          (hvnz t (by omega) (by omega))).mp hprod |>.symm⟩
    · rintro ⟨⟨h1, ht⟩, hne⟩
      exact ⟨ht, (OMA.Aux.prod_neg_iff_bool _ _ (hvnz (t + 1) (by omega) (by omega))
        (hvnz t h1 (by omega))).mpr hne.symm⟩
  have hcard : crossings n % 2 =
      if decide (0 < ((x n 1 : ℤ) - n)) = decide (0 < ((x n (stop n) : ℤ) - n)) then 0 else 1 := by
    show ((Finset.range (stop n)).filter
        (fun t => ((x n (t + 1) : ℤ) - n) * ((x n t : ℤ) - n) < 0)).card % 2 = _
    rw [hseteq]
    exact OMA.Aux.parity_sign (fun t => decide (0 < ((x n t : ℤ) - n))) (stop n) hLpos
  have hlast : decide (0 < ((x n (stop n) : ℤ) - n)) = false := by
    rw [hstop]
    exact OMA.Aux.decide_pos_false _ (by omega)
  have heven : n % 2 = 0 → decide (0 < ((x n 1 : ℤ) - n)) = false := by
    intro hmod
    have hx : x n 1 = n / 2 := by
      rw [OMA.Aux.x_one, collatz, if_pos hmod]
    rw [hx]
    exact OMA.Aux.decide_pos_false _ (by push_cast; omega)
  have hodd : n % 2 = 1 → decide (0 < ((x n 1 : ℤ) - n)) = true := by
    intro hmod
    have hx : x n 1 = 3 * n + 1 := by
      rw [OMA.Aux.x_one, collatz, if_neg (show ¬(n % 2 = 0) by omega)]
    rw [hx]
    exact OMA.Aux.decide_pos_true _ (by push_cast; omega)
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · rw [hcard, heven hmod, hlast]
    simp
    omega
  · rw [hcard, hodd hmod, hlast]
    simp
    omega
```
