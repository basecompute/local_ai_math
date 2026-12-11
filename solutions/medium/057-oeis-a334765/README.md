# 057 · A334765: Numbers m such that the numbers of 1's in the binary expansion of m equals the negative sum of balanced ternary trits of m.

- **Problem id:** `oeis-a334765` · **Tier:** medium · **Source:** OEIS conjectures — https://oeis.org/A334765
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a334765 (open at launch; first solved there 2026-11-27; reference proof 58 lines)
- **Exactly what the model saw:** [`problems/medium/057-oeis-a334765/`](../../../problems/medium/057-oeis-a334765/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

a(116) = 32770, a(117) = 32771 and a(118) = 32772 is the first time that three consecutive numbers appear in this sequence. Conjecture: There is no occurrence of four or more consecutive numbers. Tested by exhaustive search up to a(n) = 3^26.

## Lean target

`OMA.S_oeis_a334765.main` in `OMAStatements.S_oeis_a334765`:

```lean
theorem main :
    (∀ n : ℕ, ¬ (∀ i : Fin 4, digitMatch (n+i.val) = true)) ∧
    (∀ i : Fin 3, digitMatch (32770+i.val) = true) ∧
    (∀ n : Fin 32770, ¬ (∀ i : Fin 3, digitMatch (n.val+i.val) = true)) ∧
    (List.range 32770).countP digitMatch = 115
```

## Outcome

**Solved** on attempt 1 of 3 (191,245 output tokens, proof).

Totals over all attempts: 1 attempt(s), 191,245 output tokens, 11,788,722 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 191,245 | 279,205 | 11,788,722 | 101 | 104 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a334765

namespace OMA.Aux

open OMA.S_oeis_a334765

abbrev PC (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-! # Binary digit sums -/

theorem PC_even (m : ℕ) : PC (2 * m) = PC m := by
  cases m with
  | zero => rfl
  | succ k =>
      show (Nat.digits 2 (2 * (k + 1))).sum = (Nat.digits 2 (k + 1)).sum
      rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) (by omega : 0 < 2 * (k + 1))]
      have h1 : (2 * (k + 1)) % 2 = 0 := by omega
      have h2 : (2 * (k + 1)) / 2 = k + 1 := by omega
      rw [h1, h2]
      simp only [List.sum_cons]
      omega

theorem PC_odd (m : ℕ) : PC (2 * m + 1) = PC m + 1 := by
  show (Nat.digits 2 (2 * m + 1)).sum = (Nat.digits 2 m).sum + 1
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) (by omega : 0 < 2 * m + 1)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]
  simp only [List.sum_cons]
  omega

theorem PC_le (m : ℕ) : PC (m + 1) ≤ PC m + 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      rcases (show ∃ k, m = 2 * k ∨ m = 2 * k + 1 by exact ⟨m / 2, by omega⟩) with ⟨k, hk | hk⟩
      · rw [hk]
        show PC (2 * k + 1) ≤ PC (2 * k) + 1
        rw [PC_odd, PC_even]
      · rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, PC_even, PC_odd]
        have := ih k (by omega)
        omega

theorem PC_step_even : ∀ k, k % 2 = 0 → PC (k + 1) = PC k + 1 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  rw [PC_odd, PC_even]

theorem PC_step_41 : ∀ k, k % 4 = 1 → PC (k + 1) = PC k := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 1 := ⟨k / 4, by omega⟩
  have g1 : PC ((4 * m + 1) + 1) = PC m + 1 := by
    have e : (4 * m + 1) + 1 = 2 * (2 * m + 1) := by omega
    rw [e, PC_even, PC_odd]
  have g2 : PC (4 * m + 1) = PC m + 1 := by
    have e : 4 * m + 1 = 2 * (2 * m) + 1 := by omega
    rw [e, PC_odd, PC_even]
  rw [g1, g2]

theorem PC_step_83 : ∀ k, k % 8 = 3 → PC (k + 1) + 1 = PC k := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = 8 * m + 3 := ⟨k / 8, by omega⟩
  have g1 : PC ((8 * m + 3) + 1) = PC m + 1 := by
    have e : (8 * m + 3) + 1 = 2 * (2 * (2 * m + 1)) := by omega
    rw [e, PC_even, PC_even, PC_odd]
  have g2 : PC (8 * m + 3) = PC m + 2 := by
    have e : 8 * m + 3 = 2 * (2 * (2 * m) + 1) + 1 := by omega
    rw [e, PC_odd, PC_odd, PC_even]
  rw [g1, g2]

theorem PC_step_87 : ∀ k, k % 8 = 7 → PC (k + 1) + 2 ≤ PC k := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = 8 * m + 7 := ⟨k / 8, by omega⟩
  have g1 : PC (8 * m + 7 + 1) = PC (m + 1) := by
    have e1 : 8 * m + 7 + 1 = 2 * (4 * m + 4) := by omega
    have e2 : 4 * m + 4 = 2 * (2 * m + 2) := by omega
    have e3 : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [e1, PC_even, e2, PC_even, e3, PC_even]
  have g2 : PC (8 * m + 7) = PC m + 3 := by
    have e1 : 8 * m + 7 = 2 * (4 * m + 3) + 1 := by omega
    have e2 : 4 * m + 3 = 2 * (2 * m + 1) + 1 := by omega
    rw [e1, PC_odd, e2, PC_odd, PC_odd]
  rw [g1, g2]
  have hle := PC_le m
  omega

/-! # Balanced ternary digit sums -/

theorem BS_zero : balancedSum 0 = 0 := by
  rw [balancedSum]
  rfl

theorem BS_step (n : ℕ) (h : n ≠ 0) :
    balancedSum n = (n : ℤ) - 3 * ↑((n + 1) / 3) + balancedSum ((n + 1) / 3) := by
  rw [balancedSum]
  simp only [if_neg h]

theorem BS_3m (m : ℕ) : balancedSum (3 * m) = balancedSum m := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  · rw [BS_step (3 * m) (by omega)]
    have hq : (3 * m + 1) / 3 = m := by omega
    rw [hq]
    have hc : (((3 * m : ℕ) : ℤ)) = 3 * (m : ℤ) := by push_cast; ring
    omega

theorem BS_3m1 (m : ℕ) : balancedSum (3 * m + 1) = 1 + balancedSum m := by
  rw [BS_step (3 * m + 1) (by omega)]
  have hq : (3 * m + 1 + 1) / 3 = m := by omega
  rw [hq]
  have hc : (((3 * m + 1 : ℕ) : ℤ)) = 3 * (m : ℤ) + 1 := by push_cast; ring
  omega

theorem BS_3m2 (m : ℕ) : balancedSum (3 * m + 2) = -1 + balancedSum (m + 1) := by
  rw [BS_step (3 * m + 2) (by omega)]
  have hq : (3 * m + 2 + 1) / 3 = m + 1 := by omega
  rw [hq]
  have hc : (((3 * m + 2 : ℕ) : ℤ)) = 3 * ((m : ℤ) + 1) - 1 := by push_cast; ring
  omega

theorem D_3m (m : ℕ) : balancedSum (3 * m + 1) - balancedSum (3 * m) = 1 := by
  rw [BS_3m1, BS_3m]; omega

theorem D_3m1 (m : ℕ) :
    balancedSum (3 * m + 2) - balancedSum (3 * m + 1) =
      (balancedSum (m + 1) - balancedSum m) - 2 := by
  rw [BS_3m2, BS_3m1]; omega

theorem D_3m2 (m : ℕ) : balancedSum (3 * m + 3) - balancedSum (3 * m + 2) = 1 := by
  have h1 : 3 * m + 3 = 3 * (m + 1) := by omega
  rw [h1, BS_3m, BS_3m2]; omega

theorem D_le_one (n : ℕ) : balancedSum (n + 1) - balancedSum n ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
      · have h1 : n = 3 * (n / 3) := by omega
        rw [h1, D_3m]
      · have h1 : n = 3 * (n / 3) + 1 := by omega
        rw [h1, D_3m1]
        have := ih (n / 3) (by omega)
        omega
      · have h1 : n = 3 * (n / 3) + 2 := by omega
        have h2 : (3 * (n / 3) + 2) + 1 = 3 * (n / 3) + 3 := by omega
        rw [h1, h2, D_3m2]

theorem D_ne_zero (n : ℕ) : balancedSum (n + 1) - balancedSum n ≠ 0 := by
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · have h1 : n = 3 * (n / 3) := by omega
    rw [h1, D_3m]; omega
  · have h1 : n = 3 * (n / 3) + 1 := by omega
    rw [h1, D_3m1]
    have := D_le_one (n / 3)
    omega
  · have h1 : n = 3 * (n / 3) + 2 := by omega
    have h2 : (3 * (n / 3) + 2) + 1 = 3 * (n / 3) + 3 := by omega
    rw [h1, h2, D_3m2]; omega

theorem D_eq_one (n : ℕ) (h : n % 3 ≠ 1) : balancedSum (n + 1) - balancedSum n = 1 := by
  rcases (show n % 3 = 0 ∨ n % 3 = 2 by omega) with h1 | h1
  · have hn : n = 3 * (n / 3) := by omega
    rw [hn, D_3m]
  · have hn : n = 3 * (n / 3) + 2 := by omega
    have h2 : (3 * (n / 3) + 2) + 1 = 3 * (n / 3) + 3 := by omega
    rw [hn, h2, D_3m2]

theorem D_le_neg (n : ℕ) (h : n % 3 = 1) : balancedSum (n + 1) - balancedSum n ≤ -1 := by
  have h1 : n = 3 * (n / 3) + 1 := by omega
  rw [h1, D_3m1]
  have := D_le_one (n / 3)
  omega

theorem digitMatch_F (n : ℕ) : digitMatch n = true ↔ (PC n : ℤ) + balancedSum n = 0 := by
  simp only [digitMatch, decide_eq_true_eq, PC]
  omega

theorem step_cond :
    ∀ k, (PC k : ℤ) + balancedSum k = 0 → (PC (k + 1) : ℤ) + balancedSum (k + 1) = 0 →
      (k % 2 = 0 ∧ k % 3 = 1) ∨ (k % 8 = 3 ∧ k % 3 ≠ 1) := by
  intro k h1 h2
  have h1' : (PC k : ℤ) + balancedSum k = 0 := h1
  have h2' : (PC (k + 1) : ℤ) + balancedSum (k + 1) = 0 := h2
  have hd : ((PC (k + 1) : ℤ) - (PC k : ℤ)) + (balancedSum (k + 1) - balancedSum k) = 0 := by omega
  rcases (show k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 4 ∨ k % 8 = 5 ∨
      k % 8 = 6 ∨ k % 8 = 7 by omega) with h | h | h | h | h | h | h | h
  · left
    have he : k % 2 = 0 := by omega
    have hp : ((PC (k + 1) : ℤ) - (PC k : ℤ)) = 1 := by
      rw [PC_step_even k he]; omega
    refine ⟨he, ?_⟩
    by_contra hc
    have hdd := D_eq_one k hc
    omega
  · exfalso
    have hp : ((PC (k + 1) : ℤ) - (PC k : ℤ)) = 0 := by
      rw [PC_step_41 k (by omega : k % 4 = 1)]; omega
    exact D_ne_zero k (by omega)
  · left
    have he : k % 2 = 0 := by omega
    have hp : ((PC (k + 1) : ℤ) - (PC k : ℤ)) = 1 := by
      rw [PC_step_even k he]; omega
    refine ⟨he, ?_⟩
    by_contra hc
    have hdd := D_eq_one k hc
    omega
  · right
    have hp : ((PC (k + 1) : ℤ) - (PC k : ℤ)) = -1 := by
      have h8 := PC_step_83 k h
      omega
    refine ⟨h, ?_⟩
    by_contra hc
    have hdd := D_le_neg k hc
    omega
  · left
    have he : k % 2 = 0 := by omega
    have hp : ((PC (k + 1) : ℤ) - (PC k : ℤ)) = 1 := by
      rw [PC_step_even k he]; omega
    refine ⟨he, ?_⟩
    by_contra hc
    have hdd := D_eq_one k hc
    omega
  · exfalso
    have hp : ((PC (k + 1) : ℤ) - (PC k : ℤ)) = 0 := by
      rw [PC_step_41 k (by omega : k % 4 = 1)]; omega
    exact D_ne_zero k (by omega)
  · left
    have he : k % 2 = 0 := by omega
    have hp : ((PC (k + 1) : ℤ) - (PC k : ℤ)) = 1 := by
      rw [PC_step_even k he]; omega
    refine ⟨he, ?_⟩
    by_contra hc
    have hdd := D_eq_one k hc
    omega
  · exfalso
    have hp : ((PC (k + 1) : ℤ) - (PC k : ℤ)) ≤ -2 := by
      have h8 := PC_step_87 k h
      omega
    have hdd := D_le_one k
    omega

theorem noFour : ∀ n : ℕ, ¬ (∀ i : Fin 4, digitMatch (n + i.val) = true) := by
  intro n h
  have h0 : digitMatch n = true := h ⟨0, by omega⟩
  have h1 : digitMatch (n + 1) = true := h ⟨1, by omega⟩
  have h2 : digitMatch (n + 2) = true := h ⟨2, by omega⟩
  have h3 : digitMatch (n + 3) = true := h ⟨3, by omega⟩
  have f0 : (PC n : ℤ) + balancedSum n = 0 := (digitMatch_F n).mp h0
  have f1 : (PC (n + 1) : ℤ) + balancedSum (n + 1) = 0 := (digitMatch_F (n + 1)).mp h1
  have f2 : (PC (n + 2) : ℤ) + balancedSum (n + 2) = 0 := (digitMatch_F (n + 2)).mp h2
  have f3 : (PC (n + 3) : ℤ) + balancedSum (n + 3) = 0 := (digitMatch_F (n + 3)).mp h3
  have c0 := step_cond n f0 f1
  have c1 := step_cond (n + 1) f1 f2
  have c2 := step_cond (n + 2) f2 f3
  rcases c0 with ⟨e0, t0⟩ | ⟨o0, t0⟩
  · rcases c1 with ⟨e1, t1⟩ | ⟨o1, t1⟩
    · omega
    · rcases c2 with ⟨e2, t2⟩ | ⟨o2, t2⟩
      · omega
      · omega
  · rcases c1 with ⟨e1, t1⟩ | ⟨o1, t1⟩
    · rcases c2 with ⟨e2, t2⟩ | ⟨o2, t2⟩
      · omega
      · omega
    · omega

/-! # Fast (definitionally reducible) evaluation of `digitMatch` -/

def pcAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n = 0 then 0 else n % 2 + pcAux k (n/2)

def balOff : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => (if n = 0 then 3 else n + 3 - 3*((n+1)/3)) + balOff k ((n+1)/3)

def mm (n : ℕ) : Bool := decide (pcAux 17 n + balOff 11 n = 33)

theorem pcAux_eq : ∀ k : ℕ, ∀ n : ℕ, n < 2^k → pcAux (k+1) n = (Nat.digits 2 n).sum := by
  intro k
  induction k with
  | zero =>
      intro n hn
      have : n = 0 := by omega
      subst this
      rfl
  | succ k ih =>
      intro n hn
      have h2 : (2:ℕ)^(k+1) = 2 * 2^k := by ring
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rfl
      · have hn0' : n ≠ 0 := by omega
        have hq : n / 2 < 2^k := by omega
        rw [pcAux, if_neg hn0', ih (n/2) hq,
          Nat.digits_of_two_le_of_pos (by decide : (2:ℕ) ≤ 2) hn0]
        simp only [List.sum_cons]

theorem balOff_eq :
    ∀ k : ℕ, ∀ n : ℕ, n ≤ 3^k → (balOff (k+1) n : ℤ) = balancedSum n + 3 * (k+1) := by
  intro k
  induction k with
  | zero =>
      intro n hn
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · have h0 : (balOff 1 0 : ℤ) = 3 := by decide
        rw [BS_zero, h0]
        omega
      · have h0 : balancedSum 1 = 1 := by
          rw [BS_step 1 (by decide), BS_zero]
          norm_num
        have h1 : (balOff 1 1 : ℤ) = 4 := by decide
        rw [h0, h1]
        omega
  | succ k ih =>
      intro n hn
      have hp : (3:ℕ)^(k+1) = 3 * 3^k := by ring
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · have hi := ih 0 (by omega)
        have hu : (balOff (k+1+1) 0 : ℤ) = (3 : ℤ) + (balOff (k+1) 0 : ℤ) := by
          show ((balOff (k+1+1) 0 : ℕ) : ℤ) = _
          rw [balOff]
          norm_cast
        rw [BS_zero] at hi ⊢
        omega
      · have hn0' : n ≠ 0 := by omega
        have hq : (n+1)/3 ≤ 3^k := by omega
        have hi := ih ((n+1)/3) hq
        have hst := BS_step n hn0'
        have hum : (balOff (k+1+1) n : ℤ) =
            ((n + 3 - 3*((n+1)/3) : ℕ) : ℤ) + (balOff (k+1) ((n+1)/3) : ℤ) := by
          show ((balOff (k+1+1) n : ℕ) : ℤ) = _
          rw [balOff, if_neg hn0']
          push_cast
          rfl
        have hsub : ((n + 3 - 3*((n+1)/3) : ℕ) : ℤ) = (n : ℤ) + 3 - 3*((n+1)/3 : ℤ) := by
          have hge : 3 * ((n+1)/3) ≤ n + 3 := by omega
          omega
        rw [hum, hsub, hst, hi]
        ring_nf
        omega

theorem h2_16 : (2:ℕ)^16 = 65536 := by decide
theorem h3_10 : (3:ℕ)^10 = 59049 := by decide

theorem mm_eq (n : ℕ) (hn : n ≤ 32772) : mm n = digitMatch n := by
  have hpow2 := h2_16
  have hpow3 := h3_10
  have hp : pcAux 17 n = (Nat.digits 2 n).sum := pcAux_eq 16 n (by omega)
  have hb : (balOff 11 n : ℤ) = balancedSum n + 33 := by
    have h := balOff_eq 10 n (by omega)
    norm_num at h
    exact h
  have hiff : (pcAux 17 n + balOff 11 n = 33) ↔ ((Nat.digits 2 n).sum : ℤ) = -balancedSum n := by
    constructor
    · intro h
      have h1 : (pcAux 17 n : ℤ) + (balOff 11 n : ℤ) = 33 := by exact_mod_cast h
      rw [hp] at h1
      rw [hb] at h1
      omega
    · intro h
      have h1 : ((Nat.digits 2 n).sum : ℤ) + (balOff 11 n : ℤ) = 33 := by
        rw [hb]
        omega
      have h2 : (pcAux 17 n : ℤ) + (balOff 11 n : ℤ) = 33 := by
        rw [hp]
        omega
      exact_mod_cast h2
  show decide (pcAux 17 n + balOff 11 n = 33) = decide (((Nat.digits 2 n).sum : ℤ) = -balancedSum n)
  by_cases h : pcAux 17 n + balOff 11 n = 33
  · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]
  · rw [decide_eq_false h, decide_eq_false (fun hh => h (hiff.mpr hh))]

def Lexp : List ℕ := [0, 41, 68, 131, 132, 368, 384, 528, 1095, 1098, 1100, 1106, 1112, 1122,
  1124, 1152, 1176, 1346, 1824, 2561, 3282, 3284, 3336, 3344, 3392, 3524, 4098, 4101, 4104,
  4112, 4118, 4128, 4172, 4352, 4496, 4739, 4740, 5504, 6224, 9856, 9857, 9869, 9896, 9923,
  9924, 10004, 10247, 10250, 10274, 10337, 10571, 10572, 10580, 10625, 10760, 10816, 10817,
  11328, 12288, 12299, 12300, 12308, 12354, 12356, 13568, 16407, 16410, 16413, 16417, 16422,
  16434, 16436, 16440, 16449, 16458, 16460, 16466, 16485, 16488, 16496, 16513, 16592, 16647,
  16650, 16652, 16658, 16664, 16674, 16676, 16736, 16896, 16916, 17160, 17168, 17216, 17408,
  17456, 18592, 18593, 18752, 21506, 25152, 29525, 29528, 29552, 29697, 29714, 29769, 29777,
  30272, 30336, 30740, 30984, 30992, 31748, 32770, 32771, 32772]

set_option maxHeartbeats 4000000000 in
set_option maxRecDepth 400000 in
theorem filter_mm : (List.range 32773).filter mm = Lexp := by decide

theorem filter_congr' {p q : ℕ → Bool} (l : List ℕ) (h : ∀ x ∈ l, p x = q x) :
    l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : p a = q a := h a List.mem_cons_self
      have ht : ∀ x ∈ t, p x = q x := fun x hx => h x (List.mem_cons_of_mem a hx)
      have hrec := ih ht
      rw [List.filter_cons, List.filter_cons, ha, hrec]

set_option maxHeartbeats 4000000000 in
set_option maxRecDepth 400000 in
theorem filter_dg : (List.range 32773).filter digitMatch = Lexp := by
  have hh : ∀ x ∈ (List.range 32773 : List ℕ), digitMatch x = mm x := by
    intro x hx
    have hxl : x < 32773 := by
      rw [List.mem_range] at hx
      exact hx
    exact (mm_eq x (by omega)).symm
  rw [← filter_mm]
  exact filter_congr' _ hh

set_option maxRecDepth 400000 in
theorem memLexp (k : ℕ) (hk : k ≤ 32772) (h : digitMatch k = true) : k ∈ Lexp := by
  have h1 : k ∈ (List.range 32773).filter digitMatch := by
    rw [List.mem_filter]
    exact ⟨by rw [List.mem_range]; omega, h⟩
  rw [filter_dg] at h1
  exact h1

set_option maxRecDepth 400000 in
theorem dmatch_of_mem (k : ℕ) (hk : k ≤ 32772) (h : k ∈ Lexp) : digitMatch k = true := by
  have h1 : k ∈ (List.range 32773).filter digitMatch := by
    rw [filter_dg]
    exact h
  rw [List.mem_filter] at h1
  exact h1.2

set_option maxRecDepth 400000 in
theorem dm32770 : digitMatch 32770 = true := dmatch_of_mem _ (by omega) (by decide)
theorem dm32771 : digitMatch 32771 = true := dmatch_of_mem _ (by omega) (by decide)
theorem dm32772 : digitMatch 32772 = true := dmatch_of_mem _ (by omega) (by decide)

set_option maxHeartbeats 4000000000 in
set_option maxRecDepth 400000 in
theorem lexp_nr_bool :
    Lexp.all (fun m =>
      if m < 32770 then (decide (m + 1 ∈ Lexp) && decide (m + 2 ∈ Lexp)) = false else true)
      = true := by
  decide

set_option maxRecDepth 400000 in
theorem Lexp_nr : ∀ m ∈ Lexp, m < 32770 → ¬(m + 1 ∈ Lexp ∧ m + 2 ∈ Lexp) := by
  intro m hm hlt hcon
  have H := (List.all_eq_true.mp lexp_nr_bool) m hm
  rw [if_pos hlt] at H
  have h1 : decide (m + 1 ∈ Lexp) = true := decide_eq_true hcon.1
  have h2 : decide (m + 2 ∈ Lexp) = true := decide_eq_true hcon.2
  rw [h1, h2] at H
  simp at H

end OMA.Aux

set_option maxHeartbeats 4000000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a334765.main := by
  refine ⟨Aux.noFour, ?_, ?_, ?_⟩
  · -- three consecutive terms at 32770, 32771, 32772
    intro i
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
      have := i.isLt
      omega
    rcases hi with h | h | h
    · have h2 : (32770 : ℕ) + i.val = 32770 := by omega
      rw [h2]
      exact Aux.dm32770
    · have h2 : (32770 : ℕ) + i.val = 32771 := by omega
      rw [h2]
      exact Aux.dm32771
    · have h2 : (32770 : ℕ) + i.val = 32772 := by omega
      rw [h2]
      exact Aux.dm32772
  · -- the first run of three starts at 32770
    intro n hn
    have h0 : S_oeis_a334765.digitMatch (↑n : ℕ) = true := hn ⟨0, by omega⟩
    have h1 : S_oeis_a334765.digitMatch (↑n + 1) = true := hn ⟨1, by omega⟩
    have h2 : S_oeis_a334765.digitMatch (↑n + 2) = true := hn ⟨2, by omega⟩
    have hnlt : (↑n : ℕ) < 32770 := n.isLt
    have m0 : (↑n : ℕ) ∈ Aux.Lexp := Aux.memLexp _ (by omega) h0
    have m1 : (↑n + 1 : ℕ) ∈ Aux.Lexp := Aux.memLexp _ (by omega) h1
    have m2 : (↑n + 2 : ℕ) ∈ Aux.Lexp := Aux.memLexp _ (by omega) h2
    exact Aux.Lexp_nr _ m0 hnlt ⟨m1, m2⟩
  · -- there are exactly 115 terms below 32770
    have key : List.range 32773 = List.range 32770 ++ [32770, 32771, 32772] := by
      rw [show (32773 : ℕ) = 32770 + 3 by rfl, List.range_add,
        show List.map (fun x => 32770 + x) (List.range 3) = [32770, 32771, 32772] by rfl]
    have hf : (List.range 32773).filter S_oeis_a334765.digitMatch = Aux.Lexp := Aux.filter_dg
    have h3 : List.filter S_oeis_a334765.digitMatch [32770, 32771, 32772] = [32770, 32771, 32772] := by
      rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_nil,
        if_pos Aux.dm32770, if_pos Aux.dm32771, if_pos Aux.dm32772]
    have hlen : Aux.Lexp.length = 118 := by decide
    have hmain : ((List.range 32770).filter S_oeis_a334765.digitMatch).length = 115 := by
      rw [key] at hf
      rw [List.filter_append, h3] at hf
      have hl := congrArg (fun l : List ℕ => l.length) hf
      rw [List.length_append] at hl
      simp only [List.length_cons, List.length_nil] at hl
      omega
    rw [List.countP_eq_length_filter]
    exact hmain
```
