# 041 · Recursion for the number of partitions of $m^n-1$ into powers of $m$

- **Problem id:** `mo-449981` · **Tier:** medium · **Source:** MathOverflow — https://mathoverflow.net/questions/449981
- **lefttosolve.com:** https://lefttosolve.com/p/mo-449981 (open at launch; first solved there 2026-11-28; reference proof 29 lines)
- **Exactly what the model saw:** [`problems/medium/041-mo-449981/`](../../../problems/medium/041-mo-449981/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

• Let $a(n,m)$ be the number of partitions of $m^n-1$ into powers of $m$. In other words,
$$a(n,m)=[z^{m^n-1}] \prod\limits_{k\geqslant 0} \frac{1}{1-z^{m^k}}$$

• Let
$$
R(n,m,q)=\sum\limits_{j=0}^{m(q+1)-1}R(n-1,m,j),\\
R(0,m,q)=1
$$

I conjecture that $$R(n,m,0)=a(n+1,m)$$

Here is the PARI/GP prog to check it numerically:

 [code] 
Is there a way to prove it?

## Lean target

`OMA.S_mo_449981.main` in `OMAStatements.S_mo_449981`:

```lean
theorem main : ∀ (m n : ℕ), 1 ≤ m →
    R m n 0 = coeff (m^(n+1)-1) (series m n)
```

## Outcome

**Solved** on attempt 2 of 3 (51,546 output tokens, proof).

Totals over all attempts: 2 attempt(s), 251,552 output tokens, 9,384,882 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | token_budget | 200,006 | 230,694 | 7,806,023 | 66 | 69 | 0 |
| 2 | solved | 51,546 | 85,521 | 1,578,859 | 41 | 43 | 1 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import OMAStatements.S_mo_449981

namespace OMA.Aux
open OMA.S_mo_449981 Finset PowerSeries

theorem coeff_geometric (k N : ℕ) : coeff N (geometric k) = if k ∣ N then 1 else 0 := by
  rw [geometric, coeff_mk]

theorem mul_div_le (N K : ℕ) : K * (N / K) ≤ N := by
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self N K

theorem coeff_mul_geometric (f : PowerSeries ℕ) (K N : ℕ) (hK : 1 ≤ K) :
    coeff N (f * geometric K) = ∑ a ∈ range (N / K + 1), coeff (N - K * a) f := by
  classical
  have hsum : coeff N (f * geometric K)
      = ∑ i ∈ (range (N+1)).filter (fun i => K ∣ (N - i)), coeff i f := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j (geometric K))]
    simp only [coeff_geometric, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [hsum]
  refine Finset.sum_bij (fun a _ => (N - a) / K) ?_ ?_ ?_ ?_
  · intro a ha
    have hmem := Finset.mem_filter.mp ha
    have haN : a ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hmem.1)
    have hk : K * ((N - a) / K) = N - a := Nat.mul_div_cancel' hmem.2
    have hle : (N - a) / K ≤ N / K := Nat.div_le_div_right (by omega)
    rw [Finset.mem_range, Nat.lt_succ_iff]
    omega
  · intro a₁ ha₁ a₂ ha₂ h
    have h1 := Finset.mem_filter.mp ha₁
    have h2 := Finset.mem_filter.mp ha₂
    have e1 : a₁ ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp h1.1)
    have e2 : a₂ ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp h2.1)
    have k1 : K * ((N - a₁) / K) = N - a₁ := Nat.mul_div_cancel' h1.2
    have k2 : K * ((N - a₂) / K) = N - a₂ := Nat.mul_div_cancel' h2.2
    have key : N - a₁ = N - a₂ := by rw [← k1, ← k2, h]
    omega
  · intro b hb
    have hb' : b ≤ N / K := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have hle : K * b ≤ N := Nat.le_trans (Nat.mul_le_mul_left K hb') (mul_div_le N K)
    have h2 : N - (N - K * b) = K * b := Nat.sub_sub_self hle
    have hdiv : (N - (N - K * b)) / K = b := by
      rw [h2]
      exact Nat.mul_div_cancel_left b (by omega)
    exact ⟨N - K * b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨b, h2⟩⟩, hdiv⟩
  · intro a ha
    have h1 := Finset.mem_filter.mp ha
    show coeff a f = coeff (N - K * ((N - a) / K)) f
    have k1 : K * ((N - a) / K) = N - a := Nat.mul_div_cancel' h1.2
    have e1 : a ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp h1.1)
    rw [k1, Nat.sub_sub_self e1]

theorem div_mul_sub_one (K L : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) : (K * L - 1) / K = L - 1 := by
  have h2 : K * (L - 1) = K * L - K := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hkl : K ≤ K * L := Nat.le_mul_of_pos_right _ (by omega)
  have hdeq : K * L - 1 = (K - 1) + K * (L - 1) := by omega
  rw [hdeq, Nat.add_mul_div_left _ _ (by omega : 0 < K)]
  rw [Nat.div_eq_of_lt (by omega : K - 1 < K), zero_add]

theorem sub_mul_reflect {K L a : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (ha : a < L) :
    K * L - 1 - K * (L - 1 - a) = K * (a + 1) - 1 := by
  have h1 : K * (L - 1 - a) = K * (L - 1) - K * a := Nat.mul_sub_left_distrib K (L - 1) a
  have h2 : K * (L - 1) = K * L - K := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have h3 : K * (a + 1) = K * a + K := by rw [Nat.mul_add, Nat.mul_one]
  have h4 : K * a ≤ K * (L - 1) := Nat.mul_le_mul_left K (by omega)
  have h5 : K ≤ K * L := Nat.le_mul_of_pos_right _ (by omega)
  have h6 : K * (a + 1) ≤ K * L := Nat.mul_le_mul_left K (by omega)
  omega

theorem R_eq_coeff : ∀ (m : ℕ), 1 ≤ m → ∀ n q, R m n q = coeff (m^(n+1) * (q+1) - 1) (series m n) := by
  intro m hm n
  induction n with
  | zero =>
    intro q
    rw [show R m 0 q = 1 from rfl, show series m 0 = geometric 1 from rfl]
    rw [coeff_geometric, if_pos (Nat.one_dvd _)]
  | succ n ih =>
    intro q
    have hK : 1 ≤ m^(n+1) := Nat.pow_pos (by omega : 0 < m)
    have hL : 1 ≤ m*(q+1) := mul_pos (by omega : (0:ℕ) < m) (Nat.succ_pos q)
    rw [show R m (n+1) q = ∑ j ∈ range (m*(q+1)), R m n j from rfl,
        Finset.sum_congr rfl (fun j _ => ih j),
        show series m (n+1) = series m n * geometric (m^(n+1)) from rfl,
        coeff_mul_geometric _ _ _ hK]
    have heqT : m^(n+2)*(q+1) = m^(n+1)*(m*(q+1)) := by
      rw [show m^(n+2) = m^(n+1)*m from by rw [Nat.pow_succ], Nat.mul_assoc]
    rw [heqT]
    rw [div_mul_sub_one _ _ hK hL, Nat.sub_add_cancel hL]
    rw [← Finset.sum_range_reflect (fun a => coeff (m^(n+1)*(m*(q+1)) - 1 - m^(n+1)*a) (series m n)) (m*(q+1))]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [sub_mul_reflect hK hL (Finset.mem_range.mp ha)]

theorem main_proof : ∀ (m n : ℕ), 1 ≤ m → R m n 0 = coeff (m^(n+1)-1) (series m n) := by
  intro m n hm
  have := R_eq_coeff m hm n 0
  rw [Nat.mul_one] at this
  exact this

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_449981.main := by
  exact OMA.Aux.main_proof
```
