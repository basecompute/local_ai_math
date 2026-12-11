# 004 · A071282: Denominators of Peirce sequence of order 3.

- **Problem id:** `oeis-a071282` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A071282
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a071282 (open at launch; first solved there 2026-11-27; reference proof 7 lines)
- **Exactly what the model saw:** [`problems/simple/004-oeis-a071282/`](../../../problems/simple/004-oeis-a071282/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

Conjectures from Colin Barker, Mar 29 2017: G.f.: (3*x^5 + 2*x^4 + 3*x^3 + x^2 + 3*x + 2)/(1 - x^6). a(n) = a(n-6) for n>5.

## Lean target

`OMA.S_oeis_a071282.main` in `OMAStatements.S_oeis_a071282`:

```lean
theorem main : ∀ i : ℕ, denominatorAt 3 i = ([2, 3, 1, 3, 2, 3] : List ℕ)[i % 6]!
```

## Outcome

**Solved** on attempt 1 of 3 (54,062 output tokens, proof).

Totals over all attempts: 1 attempt(s), 76,265 output tokens, 1,642,761 total tokens, plus 1 model-server error(s) that were retried and not counted as attempts.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| – | infra_error | 22,203 | 32,544 | 280,175 | 17 | 18 | 0 |
| 1 | solved | 54,062 | 83,308 | 1,362,586 | 38 | 40 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a071282

namespace OMA.Aux
open OMA.S_oeis_a071282 (Symbol)

lemma peirce_two (x : ℕ) : S_oeis_a071282.peirce 2 x = S_oeis_a071282.expandStream 1 (S_oeis_a071282.peirce 1) x := by
  simp [S_oeis_a071282.peirce]

lemma peirce_three (x : ℕ) : S_oeis_a071282.peirce 3 x = S_oeis_a071282.expandStream 2 (S_oeis_a071282.peirce 2) x := by
  simp [S_oeis_a071282.peirce]

lemma es2_4q (q : ℕ) (old : ℕ → Symbol) :
    S_oeis_a071282.expandStream 2 old (4*q) = old (2*q) := by
  simp [S_oeis_a071282.expandStream]
  exact congrArg old (by omega)

lemma es2_4q2 (q : ℕ) (old : ℕ → Symbol) :
    S_oeis_a071282.expandStream 2 old (4*q+2) = Symbol.den 3 := by
  simp [S_oeis_a071282.expandStream]

lemma es1_3q (q : ℕ) (old : ℕ → Symbol) :
    S_oeis_a071282.expandStream 1 old (3*q) =
      if (q+1) % 2 = 1 then Symbol.den 2 else old q := by
  simp [S_oeis_a071282.expandStream]

lemma es1_3q1 (q : ℕ) (old : ℕ → Symbol) :
    S_oeis_a071282.expandStream 1 old (3*q+1) =
      if (q+1) % 2 = 1 then Symbol.sep else Symbol.den 2 := by
  simp [S_oeis_a071282.expandStream]
  rw [show ((3*q+1)/3) = q by omega]

lemma es1_3q2 (q : ℕ) (old : ℕ → Symbol) :
    S_oeis_a071282.expandStream 1 old (3*q+2) = old q := by
  simp [S_oeis_a071282.expandStream]
  congr
  omega

-- peirce 2 at even arguments
lemma p2_6q (q : ℕ) : S_oeis_a071282.peirce 2 (6*q) = Symbol.den 2 := by
  rw [show (6:ℕ)*q = 3*(2*q) by ring, peirce_two, es1_3q]
  rw [if_pos (show (2*q+1) % 2 = 1 by omega)]

lemma p2_6q2 (q : ℕ) : S_oeis_a071282.peirce 2 (6*q+2) = Symbol.den 1 := by
  rw [show (6:ℕ)*q+2 = 3*(2*q)+2 by ring, peirce_two, es1_3q2, S_oeis_a071282.peirce.eq_2]
  rw [if_pos (show (2*q) % 2 = 0 by omega)]

lemma p2_6q4 (q : ℕ) : S_oeis_a071282.peirce 2 (6*q+4) = Symbol.den 2 := by
  rw [show (6:ℕ)*q+4 = 3*(2*q+1)+1 by ring, peirce_two, es1_3q1]
  rw [if_neg (show ¬((2*q+1+1) % 2 = 1) by omega)]

-- peirce 3 at even arguments
lemma p3_12q (q : ℕ) : S_oeis_a071282.peirce 3 (12*q) = Symbol.den 2 := by
  rw [show (12:ℕ)*q = 4*(3*q) by ring, peirce_three, es2_4q]
  rw [show (2:ℕ)*(3*q) = 6*q by ring]
  exact p2_6q q

lemma p3_12q2 (q : ℕ) : S_oeis_a071282.peirce 3 (12*q+2) = Symbol.den 3 := by
  rw [show (12:ℕ)*q+2 = 4*(3*q)+2 by ring, peirce_three, es2_4q2]

lemma p3_12q4 (q : ℕ) : S_oeis_a071282.peirce 3 (12*q+4) = Symbol.den 1 := by
  rw [show (12:ℕ)*q+4 = 4*(3*q+1) by ring, peirce_three, es2_4q]
  rw [show (2:ℕ)*(3*q+1) = 6*q+2 by ring]
  exact p2_6q2 q

lemma p3_12q6 (q : ℕ) : S_oeis_a071282.peirce 3 (12*q+6) = Symbol.den 3 := by
  rw [show (12:ℕ)*q+6 = 4*(3*q+1)+2 by ring, peirce_three, es2_4q2]

lemma p3_12q8 (q : ℕ) : S_oeis_a071282.peirce 3 (12*q+8) = Symbol.den 2 := by
  rw [show (12:ℕ)*q+8 = 4*(3*q+2) by ring, peirce_three, es2_4q]
  rw [show (2:ℕ)*(3*q+2) = 6*q+4 by ring]
  exact p2_6q4 q

lemma p3_12q10 (q : ℕ) : S_oeis_a071282.peirce 3 (12*q+10) = Symbol.den 3 := by
  rw [show (12:ℕ)*q+10 = 4*(3*q+2)+2 by ring, peirce_three, es2_4q2]

-- denominatorAt values
lemma dA_6q (q : ℕ) : S_oeis_a071282.denominatorAt 3 (6*q) = 2 := by
  unfold S_oeis_a071282.denominatorAt
  rw [show (2:ℕ)*(6*q) = 12*q by ring, p3_12q]

lemma dA_6q1 (q : ℕ) : S_oeis_a071282.denominatorAt 3 (6*q+1) = 3 := by
  unfold S_oeis_a071282.denominatorAt
  rw [show (2:ℕ)*(6*q+1) = 12*q+2 by ring, p3_12q2]

lemma dA_6q2 (q : ℕ) : S_oeis_a071282.denominatorAt 3 (6*q+2) = 1 := by
  unfold S_oeis_a071282.denominatorAt
  rw [show (2:ℕ)*(6*q+2) = 12*q+4 by ring, p3_12q4]

lemma dA_6q3 (q : ℕ) : S_oeis_a071282.denominatorAt 3 (6*q+3) = 3 := by
  unfold S_oeis_a071282.denominatorAt
  rw [show (2:ℕ)*(6*q+3) = 12*q+6 by ring, p3_12q6]

lemma dA_6q4 (q : ℕ) : S_oeis_a071282.denominatorAt 3 (6*q+4) = 2 := by
  unfold S_oeis_a071282.denominatorAt
  rw [show (2:ℕ)*(6*q+4) = 12*q+8 by ring, p3_12q8]

lemma dA_6q5 (q : ℕ) : S_oeis_a071282.denominatorAt 3 (6*q+5) = 3 := by
  unfold S_oeis_a071282.denominatorAt
  rw [show (2:ℕ)*(6*q+5) = 12*q+10 by ring, p3_12q10]

-- list values
lemma L0 (q : ℕ) : ([2, 3, 1, 3, 2, 3] : List ℕ)[(6*q)%6]! = 2 := by
  have h : (6*q) % 6 = 0 := by omega
  rw [h]
  rfl

lemma L1 (q : ℕ) : ([2, 3, 1, 3, 2, 3] : List ℕ)[(6*q+1)%6]! = 3 := by
  have h : (6*q+1) % 6 = 1 := by omega
  rw [h]
  rfl

lemma L2 (q : ℕ) : ([2, 3, 1, 3, 2, 3] : List ℕ)[(6*q+2)%6]! = 1 := by
  have h : (6*q+2) % 6 = 2 := by omega
  rw [h]
  rfl

lemma L3 (q : ℕ) : ([2, 3, 1, 3, 2, 3] : List ℕ)[(6*q+3)%6]! = 3 := by
  have h : (6*q+3) % 6 = 3 := by omega
  rw [h]
  rfl

lemma L4 (q : ℕ) : ([2, 3, 1, 3, 2, 3] : List ℕ)[(6*q+4)%6]! = 2 := by
  have h : (6*q+4) % 6 = 4 := by omega
  rw [h]
  rfl

lemma L5 (q : ℕ) : ([2, 3, 1, 3, 2, 3] : List ℕ)[(6*q+5)%6]! = 3 := by
  have h : (6*q+5) % 6 = 5 := by omega
  rw [h]
  rfl

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a071282.main := by
  intro i
  have hc : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by
    omega
  rcases hc with h | h | h | h | h | h
  · have hk : i = 6*(i/6) := by omega
    rw [hk, Aux.L0, Aux.dA_6q]
  · have hk : i = 6*(i/6)+1 := by omega
    rw [hk, Aux.L1, Aux.dA_6q1]
  · have hk : i = 6*(i/6)+2 := by omega
    rw [hk, Aux.L2, Aux.dA_6q2]
  · have hk : i = 6*(i/6)+3 := by omega
    rw [hk, Aux.L3, Aux.dA_6q3]
  · have hk : i = 6*(i/6)+4 := by omega
    rw [hk, Aux.L4, Aux.dA_6q4]
  · have hk : i = 6*(i/6)+5 := by omega
    rw [hk, Aux.L5, Aux.dA_6q5]
```
