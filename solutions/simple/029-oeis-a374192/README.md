# 029 · A374192: Number of iterations required to reach 1 or 10 in a modified Collatz trajectory where x -> x/2 if x is even, x -> x+1 if x is odd 

- **Problem id:** `oeis-a374192` · **Tier:** simple · **Source:** OEIS conjectures — https://oeis.org/A374192
- **lefttosolve.com:** https://lefttosolve.com/p/oeis-a374192 (open at launch; first solved there 2026-11-28; reference proof 14 lines)
- **Exactly what the model saw:** [`problems/simple/029-oeis-a374192/`](../../../problems/simple/029-oeis-a374192/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

It is conjectured that this iteration always reaches one of two cycles [1,2] or [10,5,6,3].

## Lean target

`OMA.S_oeis_a374192.main` in `OMAStatements.S_oeis_a374192`:

```lean
theorem main : ∀ n : ℕ, 0 < n → ReachesCycle n
```

## Outcome

**Solved** on attempt 1 of 3 (24,684 output tokens, proof).

Totals over all attempts: 1 attempt(s), 24,684 output tokens, 437,206 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 24,684 | 42,090 | 437,206 | 20 | 21 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_oeis_a374192

/-!
Every positive integer reaches one of the two cycles of OEIS A374192
(`step n = if n % 2 = 0 then n / 2 else if n % 3 = 0 then 3 * n + 1 else n + 1`).

The proof is by strong induction on `n`, splitting on `n % 2` and `n % 3`:
* `n` even, `n >= 2`:  `n --> n/2 < n`.
* `n` odd, `3 ∤ n`:    `n = 1` is already in a cycle, and otherwise
                       `n --> n + 1 --> (n+1)/2 < n`.
* `n ≡ 3 [12]`:        `n = 3` goes to `10`; otherwise with `n = 12j+3`, `j ≥ 1`,
                       `n --> 36j+10 --> 18j+5 --> 18j+6 --> 9j+3 < n`.
* `n ≡ 9 [12]`:        with `n = 12j+9`,
                       `n --> 36j+28 --> 18j+14 --> 9j+7 < n`.
-/

namespace OMA.Aux

open OMA.S_oeis_a374192

lemma s_even {n : ℕ} (h : n % 2 = 0) : step n = n / 2 := by
  unfold step
  rw [if_pos h]

lemma s_odd_not3 {n : ℕ} (h : n % 2 ≠ 0) (h3 : n % 3 ≠ 0) : step n = n + 1 := by
  unfold step
  rw [if_neg h, if_neg h3]

lemma s_odd_3 {n : ℕ} (h : n % 2 ≠ 0) (h3 : n % 3 = 0) : step n = 3 * n + 1 := by
  unfold step
  rw [if_neg h, if_pos h3]

/-- If one `step` takes `a` to `b` and `b` reaches a cycle, then so does `a`. -/
lemma hr {a b : ℕ} (hab : step a = b) (hb : ReachesCycle b) : ReachesCycle a := by
  obtain ⟨k, hk⟩ := hb
  refine ⟨k + 1, ?_⟩
  cases hk with
  | inl h => exact Or.inl (by rw [Function.iterate_succ, Function.comp_apply, hab, h])
  | inr h => exact Or.inr (by rw [Function.iterate_succ, Function.comp_apply, hab, h])

lemma rc_1 : ReachesCycle 1 := ⟨0, Or.inl rfl⟩
lemma rc_10 : ReachesCycle 10 := ⟨0, Or.inr rfl⟩

theorem reaches : ∀ n : ℕ, 0 < n → ReachesCycle n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h2 : n % 2 = 0
    · -- `n` even: one step halves it
      have hs : step n = n / 2 := s_even h2
      exact hr hs (ih (n / 2) (by omega) (by omega))
    · by_cases h3 : n % 3 = 0
      · -- `n` odd and divisible by 3
        by_cases hn3 : n = 3
        · subst hn3
          exact hr (by rw [s_odd_3] <;> omega) rc_10
        · by_cases h12 : n % 12 = 3
          · -- `n = 12 * j + 3` with `j ≥ 1`
            obtain ⟨j, hj⟩ : ∃ j, n = 12 * j + 3 := ⟨n / 12, by omega⟩
            subst hj
            have e1 : step (12 * j + 3) = 36 * j + 10 := by
              rw [s_odd_3] <;> omega
            have e2 : step (36 * j + 10) = 18 * j + 5 := by
              rw [s_even] <;> omega
            have e3 : step (18 * j + 5) = 18 * j + 6 := by
              rw [s_odd_not3] <;> omega
            have e4 : step (18 * j + 6) = 9 * j + 3 := by
              rw [s_even] <;> omega
            exact hr e1 (hr e2 (hr e3 (hr e4 (ih (9 * j + 3) (by omega) (by omega)))))
          · -- `n = 12 * j + 9`
            obtain ⟨j, hj⟩ : ∃ j, n = 12 * j + 9 := ⟨n / 12, by omega⟩
            subst hj
            have e1 : step (12 * j + 9) = 36 * j + 28 := by
              rw [s_odd_3] <;> omega
            have e2 : step (36 * j + 28) = 18 * j + 14 := by
              rw [s_even] <;> omega
            have e3 : step (18 * j + 14) = 9 * j + 7 := by
              rw [s_even] <;> omega
            exact hr e1 (hr e2 (hr e3 (ih (9 * j + 7) (by omega) (by omega))))
      · -- `n` odd and not divisible by 3
        by_cases hn1 : n = 1
        · subst hn1
          exact rc_1
        · have e1 : step n = n + 1 := s_odd_not3 h2 h3
          have e2 : step (n + 1) = (n + 1) / 2 := s_even (by omega)
          exact hr e1 (hr e2 (ih ((n + 1) / 2) (by omega) (by omega)))

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a374192.main := by
  exact OMA.Aux.reaches
```
