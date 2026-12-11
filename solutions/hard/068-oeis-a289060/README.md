# 068 · A289060: a(n) = 3*a(n-1) - 3*a(n-2) + *a(n-3) for n >= 8, where a(0) = 2, a(1) = 4, a(2) = 7, a(3) = 11, a(4) = 17, a(5) = 25, a(6) = 36, a

- **Problem id:** `oeis-a289060` · **Tier:** hard · **Source:** OEIS conjectures — https://oeis.org/A289060
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a289060 (open at launch; first solved there 2026-11-28; reference proof 147 lines)
- **Exactly what the model saw:** [`problems/hard/068-oeis-a289060/`](../../../problems/hard/068-oeis-a289060/)
- **Budget per attempt:** 500,000 output tokens, 150 min

## Statement

Conjecture: a(n) is the number of letters (0's and 1's) in the n-th iterate of the mapping 00->0010, 01->010, 10->011, starting with 00; see A289057.

## Lean target

`OMA.S_oeis_a289060.main` in `OMAStatements.S_oeis_a289060`:

```lean
theorem main : ∀ n : ℕ, ((word n).length : ℤ) = reference n
```

## Outcome

**Solved** on attempt 2 of 3 (260,087 output tokens, proof).

Totals over all attempts: 2 attempt(s), 388,508 output tokens, 17,906,266 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | timeout | 128,421 | 195,815 | 4,233,612 | 52 | 53 | 1 |
| 2 | solved | 260,087 | 338,903 | 13,672,654 | 71 | 73 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a289060
import Mathlib
open OMA.S_oeis_a289060

namespace OMA.Aux


def onePow (n : ℕ) : List Bool := List.replicate n true

@[simp] lemma onePow_zero : onePow 0 = [] := rfl
lemma onePow_succ (k : ℕ) : onePow (k + 1) = true :: onePow k := by
  simp [onePow, List.replicate_succ]
lemma hc (k : ℕ) : (true :: onePow k : List Bool) = onePow (k + 1) := (onePow_succ k).symm
lemma onePow_add (a b : ℕ) : onePow a ++ onePow b = onePow (a + b) :=
  (List.replicate_add a b true).symm
lemma onePow_two (a : ℕ) : ([true, true] : List Bool) ++ onePow a = onePow (a + 2) := by
  show List.replicate 2 true ++ List.replicate a true = List.replicate (a + 2) true
  rw [← List.replicate_add, add_comm 2 a]
lemma onePow_two' (a : ℕ) : onePow a ++ ([true, true] : List Bool) = onePow (a + 2) := by
  show List.replicate a true ++ List.replicate 2 true = List.replicate (a + 2) true
  rw [← List.replicate_add]

lemma rw11 (ys : List Bool) :
    rewrite (true :: true :: ys) = [true] ++ rewrite (true :: ys) := rfl

inductive TokNE
  | zz
  | oo
  | cc (k : ℕ)

def tIn : TokNE → List Bool
  | .zz => [false, false]
  | .oo => [false, true]
  | .cc k => onePow (k + 1) ++ [false]

def tOut : TokNE → List Bool
  | .zz => [false, false, true, false]
  | .oo => [false, true, false]
  | .cc k => onePow k ++ [false, true, true]

def joinB (L : List (List Bool)) : List Bool := L.foldr (· ++ ·) []

@[simp] lemma joinB_cons (t : List Bool) (ts : List (List Bool)) :
    joinB (t :: ts) = t ++ joinB ts := rfl
@[simp] lemma joinB_nil : joinB ([] : List (List Bool)) = [] := rfl

@[simp] lemma tIn_zz : tIn .zz = [false, false] := rfl
@[simp] lemma tIn_oo : tIn .oo = [false, true] := rfl
@[simp] lemma tIn_cc (k : ℕ) : tIn (.cc k) = onePow (k + 1) ++ [false] := rfl
@[simp] lemma tOut_cc (k : ℕ) : tOut (.cc k) = onePow k ++ [false, true, true] := rfl
@[simp] lemma tOut_zz : tOut .zz = [false, false, true, false] := rfl
@[simp] lemma tOut_oo : tOut .oo = [false, true, false] := rfl

lemma step_zz (xs : List Bool) :
    rewrite ([false, false] ++ xs) = [false, false, true, false] ++ rewrite xs := rfl

lemma step_oo (xs : List Bool) :
    rewrite ([false, true] ++ xs) = [false, true, false] ++ rewrite xs := rfl

lemma step_cc (k : ℕ) (xs : List Bool) :
    rewrite (onePow (k + 1) ++ ([false] ++ xs)) =
      onePow k ++ ([false, true, true] ++ rewrite xs) := by
  induction k with
  | zero => exact rfl
  | succ k ih =>
    have h2 : (onePow (k + 1 + 1) ++ ([false] ++ xs) : List Bool) =
        true :: true :: (onePow k ++ ([false] ++ xs)) := by
      rw [onePow_succ, onePow_succ]; rfl
    rw [h2, rw11]
    have hY : (true :: (onePow k ++ ([false] ++ xs)) : List Bool) =
        onePow (k + 1) ++ ([false] ++ xs) := by
      rw [← List.cons_append, hc]
    rw [hY, ih]
    exact congrArg (fun Y => Y ++ ([false, true, true] ++ rewrite xs)) (hc k)

lemma rewrite_onePow (k : ℕ) : rewrite (onePow (k + 1)) = onePow (k + 1) := by
  induction k with
  | zero => exact rfl
  | succ k ih =>
    have h2 : (onePow (k + 1 + 1) : List Bool) = true :: true :: onePow k := by
      rw [onePow_succ, onePow_succ]
    rw [h2, rw11, hc, ih]
    rfl

lemma rewrite_tok (τ : List TokNE) (xs : List Bool) :
    rewrite (joinB (τ.map tIn) ++ xs) = joinB (τ.map tOut) ++ rewrite xs := by
  induction τ with
  | nil => simp
  | cons t ts ih =>
    cases t with
    | zz =>
      simp only [List.map_cons, tIn_zz, tOut_zz, joinB_cons, List.append_assoc]
      rw [step_zz, ih]
    | oo =>
      simp only [List.map_cons, tIn_oo, tOut_oo, joinB_cons, List.append_assoc]
      rw [step_oo, ih]
    | cc k =>
      simp only [List.map_cons, tIn_cc, tOut_cc, joinB_cons, List.append_assoc]
      rw [step_cc, ih]




def beta : List TokNE :=
  [.zz, .cc 0, .oo, .cc 0, .cc 0, .oo, .cc 0, .cc 1, .cc 0, .oo]

def eps6 : List TokNE := [.cc 1, .cc 1, .cc 1, .cc 0]

def eps (m : ℕ) : List TokNE :=
  [.cc (m - 7), .cc (m - 5), .cc (m - 5), .cc (m - 6)]

def B6 : List Bool :=
  [false,false,true,false,false,true,true,false,true,false,false,true,true,false,true,true,
   false,true,false,false,true,true,true,false,true,true,false,true,true,false,true,false]

def sig : ℕ → List TokNE
  | 0 => beta ++ eps6
  | n+1 => sig n ++ if 7 ≤ n+1 then eps (n+1) else []

def pTf (a : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => if a ≤ n+1 then pTf a n ++ joinB ((eps (n+1)).map tIn) else pTf a n

def pGf (a : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => if a ≤ n+1 then pGf a n ++ joinB ((eps (n+1)).map tOut) else pGf a n

-- concrete checks
lemma B6_in : joinB ((beta ++ eps6).map tIn) = B6 := by decide
lemma B6_out_beta : joinB (beta.map tOut) = B6 := by decide
lemma O6_split : joinB (eps6.map tOut) = joinB ((eps 7).map tIn) ++ [true, true] := by decide
example : joinB ((eps 7).map tIn) =
    [true,false,true,true,true,false,true,true,true,false,true,true,false] := by decide
lemma word6 : word 6 = B6 ++ onePow 4 := by decide
example : word 5 = joinB (beta.map tIn) ++ onePow 4 := by decide
example : sig 6 = beta ++ eps6 := by simp [sig]
example : pTf 7 6 = [] := by decide
example : pTf 7 7 = joinB ((eps 7).map tIn) := by decide
example : pGf 7 6 = [] := by decide
example : (joinB ((eps 7).map tOut) : List Bool) =
    [false,true,true,true,true,false,true,true,true,true,false,true,true,true,false,true,true] := by decide


end OMA.Aux

namespace OMA.Aux

end OMA.Aux

namespace OMA.Aux

lemma mergeF (a : ℕ) (R : List Bool) :
    ([false, true, true] : List Bool) ++ (onePow a ++ R) =
      [false] ++ (onePow (a + 2) ++ R) := by
  show ([false] ++ ([true, true] : List Bool)) ++ (onePow a ++ R) = _
  rw [List.append_assoc]
  conv_lhs => arg 2; rw [← List.append_assoc, onePow_two a]

lemma swap_shape (k : ℕ) :
    ([true, true] : List Bool) ++ (onePow k ++ ([false, true, true] ++ (onePow (k + 2) ++ ([false, true, true] ++ (onePow (k + 2) ++ ([false, true, true] ++ (onePow (k + 1) ++ ([false, true, true])))))))) =
      onePow (k + 2) ++ ([false] ++ (onePow (k + 2 + 2) ++ ([false] ++ (onePow (k + 2 + 2) ++ ([false] ++ (onePow (k + 1 + 2) ++ ([false] ++ ([true, true])))))))) := by
  rw [← List.append_assoc, onePow_two k]
  rw [mergeF (k + 2)]
  rw [mergeF (k + 2)]
  rw [mergeF (k + 1)]
  rw [show ([false, true, true] : List Bool) = ([false] ++ [true, true]) from rfl]

lemma swap (m : ℕ) (h : 7 ≤ m) :
    ([true, true] : List Bool) ++ joinB ((eps m).map tOut) =
      joinB ((eps (m + 1)).map tIn) ++ [true, true] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  have h1 : (k + 7) + 1 = k + 8 := by omega
  rw [h1]
  have e7 : eps (k + 7) = [.cc k, .cc (k + 2), .cc (k + 2), .cc (k + 1)] := by
    simp [eps]
  have e8 : eps (k + 8) = [.cc (k + 1), .cc (k + 3), .cc (k + 3), .cc (k + 2)] := by
    simp [eps]
  rw [e7, e8]
  simp only [List.map_cons, List.map_nil, joinB_cons, joinB_nil, tIn_cc, tOut_cc]
  simp only [List.append_assoc, List.append_nil]
  exact swap_shape k

end OMA.Aux

namespace OMA.Aux

-- joinB respects concatenation
lemma joinB_append (l1 l2 : List (List Bool)) :
    joinB (l1 ++ l2) = joinB l1 ++ joinB l2 := by
  induction l1 with
  | nil => simp [joinB_nil]
  | cons a as ih =>
      have h1 : joinB ((a :: as) ++ l2) = a ++ joinB (as ++ l2) := joinB_cons a (as ++ l2)
      rw [h1, ih]
      exact (List.append_assoc a (joinB as) (joinB l2)).symm

lemma B6_out : joinB ((beta ++ eps6).map tOut) = B6 ++ joinB (eps6.map tOut) := by
  rw [List.map_append, joinB_append, B6_out_beta]

-- pTf / pGf basic facts
lemma pTf_of_lt : ∀ (a n : ℕ), n < a → pTf a n = []
  | _, 0, _ => rfl
  | a, n+1, h => by
      rw [pTf]
      rw [if_neg (by omega : ¬ (a ≤ n+1))]
      exact pTf_of_lt a n (by omega)

lemma pTf_succ (a n : ℕ) (h : a ≤ n+1) :
    pTf a (n+1) = pTf a n ++ joinB ((eps (n+1)).map tIn) := by
  rw [pTf, if_pos h]

lemma pGf_of_lt : ∀ (a n : ℕ), n < a → pGf a n = []
  | _, 0, _ => rfl
  | a, n+1, h => by
      rw [pGf]
      rw [if_neg (by omega : ¬ (a ≤ n+1))]
      exact pGf_of_lt a n (by omega)

lemma pGf_succ (a n : ℕ) (h : a ≤ n+1) :
    pGf a (n+1) = pGf a n ++ joinB ((eps (n+1)).map tOut) := by
  rw [pGf, if_pos h]

lemma pGf_head (m n : ℕ) (h1 : 7 ≤ m) (h2 : m ≤ n) :
    pGf m n = joinB ((eps m).map tOut) ++ pGf (m+1) n := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  obtain ⟨j, hjn⟩ : ∃ j, (k + 7) + j = n := ⟨n - (k+7), by omega⟩
  subst hjn
  induction j with
  | zero =>
      rw [show ((k + 7 : ℕ) + 0) = k + 6 + 1 by omega]
      rw [pGf, if_pos (by omega : k + 7 ≤ k + 6 + 1)]
      rw [pGf_of_lt (k+7) (k+6) (by omega)]
      rw [pGf_of_lt (k + 7 + 1) (k + 6 + 1) (by omega)]
      rw [List.append_nil, List.nil_append]
  | succ j ih =>
      rw [show ((k + 7) + j.succ : ℕ) = ((k + 7) + j) + 1 by omega]
      rw [pGf_succ (k+7) ((k+7)+j) (by omega)]
      rw [ih (by omega : (k + 7 : ℕ) ≤ (k + 7) + j)]
      rw [List.append_assoc]
      rw [pGf_succ (k + 7 + 1) ((k+7)+j) (by omega)]

-- sig decompositions
lemma tIn_sig : ∀ n : ℕ, joinB ((sig n).map tIn) = B6 ++ pTf 7 n := by
  intro n
  induction n with
  | zero =>
      rw [show sig 0 = beta ++ eps6 from rfl]
      rw [B6_in, pTf_of_lt 7 0 (by omega)]
      rw [List.append_nil]
  | succ n ih =>
      rw [show sig (n+1) = sig n ++ (if 7 ≤ n+1 then eps (n+1) else []) from rfl]
      rw [List.map_append, joinB_append, ih]
      by_cases h : 7 ≤ n+1
      · rw [if_pos h, pTf_succ 7 n h]
        rw [List.append_assoc]
      · rw [if_neg h, pTf_of_lt 7 (n+1) (by omega)]
        rw [show (n : ℕ) = n + 1 - 1 by omega]
        rw [pTf_of_lt 7 (n+1-1) (by omega)]
        simp

lemma tOut_sig : ∀ n : ℕ, joinB ((sig n).map tOut) = B6 ++ joinB (eps6.map tOut) ++ pGf 7 n := by
  intro n
  induction n with
  | zero =>
      rw [show sig 0 = beta ++ eps6 from rfl]
      rw [List.map_append, joinB_append, B6_out_beta, pGf_of_lt 7 0 (by omega)]
      rw [List.append_assoc]
      rw [List.append_nil]
  | succ n ih =>
      rw [show sig (n+1) = sig n ++ (if 7 ≤ n+1 then eps (n+1) else []) from rfl]
      rw [List.map_append, joinB_append, ih]
      by_cases h : 7 ≤ n+1
      · rw [if_pos h, pGf_succ 7 n h]
        rw [List.append_assoc B6, List.append_assoc B6]
        rw [List.append_assoc (joinB (eps6.map tOut))]
        rfl
      · rw [if_neg h, pGf_of_lt 7 (n+1) (by omega)]
        rw [show (n : ℕ) = n + 1 - 1 by omega]
        rw [pGf_of_lt 7 (n+1-1) (by omega)]
        simp

-- peeling
def peel (m n : ℕ) : List Bool :=
  pTf 7 m ++ ([true, true] ++ (pGf m n ++ onePow (2*n - 8)))

lemma peel_step (m n : ℕ) (h1 : 7 ≤ m) (h2 : m ≤ n) : peel m n = peel (m+1) n := by
  show pTf 7 m ++ ([true,true] ++ (pGf m n ++ onePow (2*n-8))) = peel (m+1) n
  rw [pGf_head m n h1 h2]
  rw [List.append_assoc]
  conv_lhs => arg 2; rw [← List.append_assoc]
  conv_lhs => arg 2; arg 1; rw [swap m h1]
  conv_lhs => arg 2; rw [List.append_assoc]
  rw [← List.append_assoc, ← pTf_succ 7 m (by omega)]
  rfl

lemma peel_iterate (m n d : ℕ) (h1 : 7 ≤ m) (h2 : m + d ≤ n + 1) :
    peel m n = peel (m + d) n := by
  induction d with
  | zero => rw [Nat.add_zero]
  | succ d ih =>
    have hd : m + d ≤ n := by omega
    have hd1 : 7 ≤ m + d := by omega
    rw [show (m + (d+1) : ℕ) = m + d + 1 by omega]
    rw [← peel_step (m + d) n hd1 hd]
    exact ih (by omega)

lemma peel_end (n : ℕ) (h : 6 ≤ n) :
    peel (n+1) n = pTf 7 (n+1) ++ onePow (2*n - 6) := by
  show pTf 7 (n+1) ++ ([true,true] ++ (pGf (n+1) n ++ onePow (2*n - 8))) = _
  rw [pGf_of_lt (n+1) n (by omega)]
  rw [List.nil_append]
  rw [onePow_two (2*n - 8)]
  rw [show (2*n - 8 + 2 : ℕ) = 2*n - 6 by omega]

lemma chain (n : ℕ) (h : 6 ≤ n) :
    joinB (eps6.map tOut) ++ pGf 7 n ++ onePow (2*n - 8) =
      pTf 7 (n+1) ++ onePow (2*n - 6) := by
  have h77 : pTf 7 7 = joinB ((eps 7).map tIn) := by
    rw [pTf_succ 7 6 (by omega), pTf_of_lt 7 6 (by omega), List.nil_append]
  have hstart : joinB (eps6.map tOut) ++ pGf 7 n ++ onePow (2*n-8) = peel 7 n := by
    rw [peel, O6_split, ← h77]
    show (pTf 7 7 ++ [true,true]) ++ (pGf 7 n ++ onePow (2*n-8)) = _
    rw [List.append_assoc]
  have hmid : peel 7 n = peel (7 + (n - 6)) n :=
    peel_iterate 7 n (n - 6) (by omega) (by omega)
  have hend : 7 + (n - 6) = n + 1 := by omega
  rw [hstart, hmid, hend, peel_end n h]

end OMA.Aux

namespace OMA.Aux

theorem word_CF (n : ℕ) (h : 6 ≤ n) :
    word n = joinB ((sig n).map tIn) ++ onePow (2*n - 8) := by
  induction n with
  | zero => exact absurd h (by omega)
  | succ n ih =>
    by_cases hn : 6 ≤ n
    · calc word (n+1)
        _ = rewrite (word n) := rfl
        _ = rewrite (joinB ((sig n).map tIn) ++ onePow (2*n - 8)) := by rw [ih hn]
        _ = joinB ((sig n).map tOut) ++ rewrite (onePow (2*n - 8)) :=
            rewrite_tok (sig n) (onePow (2*n - 8))
        _ = joinB ((sig n).map tOut) ++ onePow (2*n - 8) := by
          rw [show (2*n - 8 : ℕ) = (2*n - 9) + 1 by omega]
          rw [rewrite_onePow]
        _ = (B6 ++ joinB (eps6.map tOut) ++ pGf 7 n) ++ onePow (2*n - 8) := by
          rw [tOut_sig]
        _ = B6 ++ (joinB (eps6.map tOut) ++ pGf 7 n ++ onePow (2*n - 8)) := by
          rw [List.append_assoc B6, List.append_assoc B6]
        _ = B6 ++ (pTf 7 (n+1) ++ onePow (2*n - 6)) := by rw [chain n hn]
        _ = joinB ((sig (n+1)).map tIn) ++ onePow (2*(n+1) - 8) := by
          rw [show (2*(n+1) - 8 : ℕ) = 2*n - 6 by omega]
          rw [tIn_sig (n+1)]
          rw [← List.append_assoc]
    · have hn5 : n = 5 := by omega
      subst hn5
      rw [word6, tIn_sig, pTf_of_lt 7 6 (by omega), List.append_nil]

theorem len_B6 : (B6.length : ℤ) = 32 := by norm_num [B6]

lemma len_onePow (n : ℕ) : (onePow n).length = n := by
  simp [onePow]

lemma len_tIn_cc (k : ℕ) : (tIn (.cc k)).length = k + 2 := by
  show (onePow (k + 1) ++ [false]).length = k + 2
  rw [List.length_append, List.length_singleton, len_onePow]

lemma len_chunk (m : ℕ) (h : 7 ≤ m) :
    (joinB ((eps m).map tIn)).length = 4*m - 15 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  rw [show eps (k + 7) = [.cc k, .cc (k + 2), .cc (k + 2), .cc (k + 1)] by simp [eps]]
  show (joinB (([.cc k, .cc (k+2), .cc (k+2), .cc (k+1)] : List TokNE).map tIn)).length
    = 4*(k+7) - 15
  show (joinB (([.cc k, .cc (k+2), .cc (k+2), .cc (k+1)] : List TokNE).map tIn)).length
    = 4*(k+7) - 15
  simp only [List.map_cons, List.map_nil, joinB_cons, joinB_nil]
  simp only [List.length_append, List.length_nil, len_tIn_cc]
  omega

theorem pTlen_int (n : ℕ) (h : 6 ≤ n) :
    ((pTf 7 n).length : ℤ) = 2*(n:ℤ)^2 - 13*(n:ℤ) + 6 := by
  induction n with
  | zero => exact absurd h (by omega)
  | succ n ih =>
    by_cases hn : 6 ≤ n
    · rw [pTf_succ 7 n (by omega)]
      have hc : ((joinB ((eps (n+1)).map tIn)).length : ℤ) = (4*(n:ℤ) - 11) := by
        rw [len_chunk (n+1) (by omega)]
        push_cast
        omega


      rw [List.length_append, Nat.cast_add]
      rw [hc, ih hn]
      push_cast
      ring
    · have hn5 : n = 5 := by omega
      subst hn5
      rw [pTf_of_lt 7 6 (by omega)]
      norm_num

theorem len_word_int (n : ℕ) (h : 6 ≤ n) :
    ((word n).length : ℤ) = 2*(n:ℤ)^2 - 11*(n:ℤ) + 30 := by
  have hsub : ((2*n - 8 : ℕ) : ℤ) = 2*(n:ℤ) - 8 := by
    rw [Nat.cast_sub (by omega : 8 ≤ 2*n), Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [word_CF n h]
  rw [List.length_append, len_onePow, tIn_sig, List.length_append]
  push_cast
  rw [len_B6, pTlen_int n h, hsub]
  ring

end OMA.Aux

namespace OMA.Aux

theorem reference_quad (n : ℕ) (h : 5 ≤ n) :
    reference n = 2*(n:ℤ)^2 - 11*(n:ℤ) + 30 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 8 with hn | hn
    · interval_cases n <;> decide
    · have hrec : reference n
        = 3 * reference (n - 1) - 3 * reference (n - 2) + reference (n - 3) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
        exact rfl
      rw [hrec, ih (n-1) (by omega) (by omega), ih (n-2) (by omega) (by omega),
        ih (n-3) (by omega) (by omega)]
      have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        rfl
      have e2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]
        push_cast
        rfl
      have e3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ n)]
        push_cast
        rfl
      rw [e1, e2, e3]
      ring

theorem final (n : ℕ) : ((word n).length : ℤ) = reference n := by
  rcases lt_or_ge n 8 with h | h
  · interval_cases n <;> decide
  · rw [len_word_int n (by omega), reference_quad n (by omega)]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a289060.main := by
  intro n
  exact OMA.Aux.final n
```
