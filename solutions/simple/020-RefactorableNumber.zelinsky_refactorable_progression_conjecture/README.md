# 020 · Zelinsky's Conjecture (2002, Conjecture 32)

- **Problem id:** `RefactorableNumber.zelinsky_refactorable_progression_conjecture` · **Tier:** simple · **Source:** Wikipedia — https://en.wikipedia.org/wiki/Refactorable_number
- **lefttosolve.com:** https://lefttosolve.com/p/RefactorableNumber.zelinsky_refactorable_progression_conjecture (open at launch; first solved there 2026-11-27; reference proof 11 lines)
- **Exactly what the model saw:** [`problems/simple/020-RefactorableNumber.zelinsky_refactorable_progression_conjecture/`](../../../problems/simple/020-RefactorableNumber.zelinsky_refactorable_progression_conjecture/)
- **Budget per attempt:** 200,000 output tokens, 60 min

## Statement

**Zelinsky's Conjecture (2002, Conjecture 32):** Every arithmetic progression of positive
integers containing a refactorable number contains infinitely many; equivalently, for every modulus
$m \ge 1$ and refactorable $n_0$, some refactorable $n > n_0$ satisfies $n \equiv n_0 \pmod m$.

## Lean target

`RefactorableNumber.zelinsky_refactorable_progression_conjecture` in `FormalConjectures.Wikipedia.RefactorableNumber`:

```lean
theorem zelinsky_refactorable_progression_conjecture :
    ∀ m n₀ : ℕ, 1 ≤ m → n₀.IsRefactorable →
      ∃ n : ℕ, n₀ < n ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m]
```

## Outcome

**Solved** on attempt 1 of 3 (55,769 output tokens, proof).

Totals over all attempts: 1 attempt(s), 55,769 output tokens, 2,447,017 total tokens.

## Attempts

`infra_error` rows are model-server errors: retried, not counted as attempts.

| Attempt | Outcome | Output tokens | Input tokens (uncached) | Total tokens (incl. cache reads) | Turns | Tool calls | `./check` runs |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | solved | 55,769 | 107,216 | 2,447,017 | 40 | 41 | 2 |

## Accepted proof

[`Solution.lean`](Solution.lean), accepted by `harness/check.py` (see [`verdict.json`](verdict.json)):

```lean
import FormalConjectures.Wikipedia.RefactorableNumber

/-!
# Zelinsky's Conjecture (2002, Conjecture 32) is true

We prove that for every modulus $m \ge 1$ and every refactorable $n_0$ there is a refactorable
$n > n_0$ with $n \equiv n_0 \pmod m$.

Construction: put $d = \varphi(m)$, $s = \varphi(d)$, let $q$ be a prime larger than
$m n_0 d$, and set $n = n_0 \, q^{q^s - 1}$.

* Congruence: since $\gcd(q, m) = 1$, Euler gives $q^{d} \equiv 1 \pmod m$; and since
  $\gcd(q, d) = 1$, Euler again gives $q^{s} = q^{\varphi(d)} \equiv 1 \pmod d$, so
  $d \mid q^s - 1$, hence $q^{q^s-1} \equiv 1 \pmod m$ and $n \equiv n_0 \pmod m$.
* Refactorability: $\gcd(q, n_0) = 1$ gives $\tau(n) = \tau(n_0)\,(q^s - 1 + 1)
  = \tau(n_0)\, q^s$, and $q^s \mid q^{q^s - 1}$ because $s \le q^s - 1$; together with
  $\tau(n_0) \mid n_0$ this yields $\tau(n) \mid n$.
-/

/-- The number of divisors of a prime power. -/
theorem OMA.card_divisors_prime_pow {p k : ℕ} (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem OMA.solution : type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture := by
  intro m n₀ hm hn
  obtain ⟨hn₀, htau⟩ := hn
  let d := Nat.totient m
  let s := Nat.totient d
  let K := m * n₀ * d
  have hd1 : 0 < d := Nat.totient_pos.mpr hm
  have hs1 : 0 < s := Nat.totient_pos.mpr hd1
  have hK : 0 < K := Nat.mul_pos (Nat.mul_pos hm hn₀) hd1
  -- a prime $q$ exceeding $m n_0 \varphi(m)$ is coprime to $m$, to $n_0$ and to $\varphi(m)$
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (K + 1)
  have hq2 : 2 ≤ q := hqp.two_le
  have hq0 : 0 < q := hqp.pos
  have hKq : K < q := Nat.lt_of_lt_of_le (Nat.lt_succ_self K) hq
  have hmK : m ∣ K := by unfold K; exact ⟨n₀ * d, by ring⟩
  have hnK : n₀ ∣ K := by unfold K; exact ⟨m * d, by ring⟩
  have hdK : d ∣ K := by unfold K; exact ⟨m * n₀, by ring⟩
  have hqm : q.Coprime m := hqp.coprime_iff_not_dvd.mpr fun h =>
    Nat.not_lt_of_le (Nat.le_of_dvd hm h) (Nat.lt_of_le_of_lt (Nat.le_of_dvd hK hmK) hKq)
  have hqn : q.Coprime n₀ := hqp.coprime_iff_not_dvd.mpr fun h =>
    Nat.not_lt_of_le (Nat.le_of_dvd hn₀ h) (Nat.lt_of_le_of_lt (Nat.le_of_dvd hK hnK) hKq)
  have hqd : q.Coprime d := hqp.coprime_iff_not_dvd.mpr fun h =>
    Nat.not_lt_of_le (Nat.le_of_dvd hd1 h) (Nat.lt_of_le_of_lt (Nat.le_of_dvd hK hdK) hKq)
  have h1qs : 1 ≤ q ^ s := Nat.one_le_pow s q hq0
  -- $s + 1 \le 2^s \le q^s$, i.e. $s \le q^s - 1$
  set E := q ^ s - 1 with hE
  have hsq : s ≤ E := by
    have h2 : s < 2 ^ s := Nat.lt_two_pow_self (n := s)
    have h3 : 2 ^ s ≤ q ^ s := Nat.pow_le_pow_left hq2 s
    rw [hE]
    omega
  have hE1 : 1 ≤ E := by rw [hE]; omega
  -- $q^s \equiv 1 \pmod d$, so $d \mid E$, hence $q^E \equiv 1 \pmod m$
  have hdE : d ∣ E := by
    rw [hE, ← Nat.modEq_iff_dvd' h1qs]
    exact (Nat.ModEq.pow_totient hqd).symm
  have hqE : q ^ E ≡ 1 [MOD m] := by
    obtain ⟨k, hk⟩ := hdE
    rw [hk, Nat.pow_mul]
    simpa using Nat.ModEq.pow k (Nat.ModEq.pow_totient hqm)
  use n₀ * q ^ E
  constructor
  · have h2E : 2 ≤ q ^ E := Nat.le_trans hq2 (by simpa using Nat.pow_le_pow_right hq0 hE1)
    nlinarith
  · constructor
    · show 1 ≤ n₀ * q ^ E ∧ (n₀ * q ^ E).divisors.card ∣ n₀ * q ^ E
      constructor
      · nlinarith [Nat.one_le_pow E q hq0]
      · rw [Nat.Coprime.card_divisors_mul (Nat.Coprime.pow_right E hqn.symm),
        OMA.card_divisors_prime_pow hqp, Nat.sub_add_cancel h1qs, hE]
        exact Nat.mul_dvd_mul htau (Nat.pow_dvd_pow q hsq)
    · simpa using Nat.ModEq.mul_left n₀ hqE
```
