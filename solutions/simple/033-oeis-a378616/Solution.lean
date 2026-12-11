import OMAStatements.S_oeis_a378616

/-!
# A378616: greatest non prime power <= prime(n)

For `n ≥ 1` the value `a n` equals `prime n - 1` exactly when `prime n - 1` is not a prime power.
Since `prime n` itself is a prime power, `a n ≤ prime n - 1`, and equality holds if and only if
`prime n - 1` is admissible for `Nat.findGreatest`.

The number theory content is: for a prime `p`, `p - 1` is a prime power iff `p` is a Fermat prime
`2^(2^m) + 1`.  Indeed `p - 1 = q^k` forces `q = 2` (as `p` is odd), and `2^k + 1` prime forces `k`
to be a power of two (`Nat.pow_of_pow_add_prime`).
-/

namespace OMA.Aux

/-- The `k`-th prime (zero indexed) is prime. -/
lemma prime_nth (k : ℕ) : Nat.Prime (Nat.nth Nat.Prime k) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

/-- `2 ^ (2 ^ m)` is a prime power. -/
lemma two_pow_isPrimePow (m : ℕ) : IsPrimePow (2 ^ (2 ^ m)) :=
  Nat.Prime.isPrimePow Nat.prime_two |>.pow (by positivity)

/-- A prime `p` has `p - 1` a prime power exactly for the Fermat primes. -/
lemma sub_one_prime_pow {p : ℕ} (hp : Nat.Prime p) :
    IsPrimePow (p - 1) ↔ ∃ m, p = 2 ^ (2 ^ m) + 1 := by
  constructor
  · intro h
    obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff (p - 1)).mp h
    -- `p = 2` would give `q ^ k = 1`, impossible for a prime `q`
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hqk
      have hq1 : q ^ k = 1 := by omega
      rcases Nat.pow_eq_one.mp hq1 with h1 | h2'
      · exact absurd h1 (Nat.Prime.ne_one hq)
      · exact absurd h2' (by omega)
    -- `p` is odd, hence `2 ∣ q ^ k`, so `q = 2`
    have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hp2
    obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
    have hd : 2 ∣ q ^ k := by
      use t
      omega
    have h2q : 2 ∣ q := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
    have hq2 : q = 2 := by
      rcases Nat.Prime.eq_one_or_self_of_dvd hq 2 h2q with h' | h'
      · omega
      · omega
    rw [hq2] at hqk
    have hprime : Nat.Prime (2 ^ k + 1) := by
      have hpp : 2 ≤ p := Nat.Prime.two_le hp
      have h2 : 2 ^ k + 1 = p := by omega
      rwa [h2]
    -- `2 ^ k + 1` prime forces `k` to be a power of two
    obtain ⟨m, hm⟩ := Nat.pow_of_pow_add_prime (by norm_num) (by omega) hprime
    refine ⟨m, ?_⟩
    rw [← hm]
    have hpp : 2 ≤ p := Nat.Prime.two_le hp
    omega
  · rintro ⟨m, rfl⟩
    have h1 : IsPrimePow (2 ^ (2 ^ m)) := two_pow_isPrimePow m
    simpa [Nat.add_sub_cancel] using h1

end OMA.Aux

open OMA.S_oeis_a378616

theorem OMA.solution : type_of% @OMA.S_oeis_a378616.main := by
  intro n hn
  have hp : Nat.Prime (prime n) := Aux.prime_nth (n - 1)
  have hge1 : (1 : ℕ) ≤ prime n := Nat.Prime.one_le hp
  -- `a n` is at most `prime n` and is not a prime power (`1` witnesses the search)
  have ha_le : a n ≤ prime n := Nat.findGreatest_le (prime n)
  have ha_np : ¬ IsPrimePow (a n) := by
    have h2 := Nat.findGreatest_spec (P := fun k => ¬ IsPrimePow k) hge1 not_isPrimePow_one
    exact h2
  -- `prime n` is a prime power, so `a n ≠ prime n`
  have hp_np : IsPrimePow (prime n) := Nat.Prime.isPrimePow hp
  have ha_ne : a n ≠ prime n := by
    intro he
    rw [he] at ha_np
    exact ha_np hp_np
  constructor
  · intro h
    rintro ⟨_, m, hm⟩
    have hs : IsPrimePow (prime n - 1) := by
      rw [hm]
      have h1 : IsPrimePow (2 ^ (2 ^ m)) := Aux.two_pow_isPrimePow m
      simpa [Nat.add_sub_cancel] using h1
    rw [← h] at hs
    exact ha_np hs
  · intro h
    -- not a Fermat prime: `prime n - 1` is not a prime power, hence it is the answer
    have hnp : ¬ IsPrimePow (prime n - 1) := by
      rintro hh
      obtain ⟨m, hm⟩ := (Aux.sub_one_prime_pow hp).mp hh
      exact h ⟨hn, m, hm⟩
    have hle : prime n - 1 ≤ a n := Nat.le_findGreatest (by omega) hnp
    have : a n ≤ prime n := ha_le
    omega
