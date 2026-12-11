import OMAStatements.S_oeis_a057663
import Mathlib

open Nat Finset

namespace OMA.Aux

/-- If `1 < a ∣ n` and `1 < n`, then at least `n / a` numbers below `n` share the factor `a` with
`n`, hence are not coprime to `n`: `φ n ≤ n - n / a`. -/
theorem totient_le_sub_div {n a : ℕ} (ha : 1 < a) (hnd : a ∣ n) (hn : 1 < n) :
    Nat.totient n ≤ n - n / a := by
  classical
  set T := (Finset.range (n / a)).image (fun j => a * j) with hT
  have hTsub : T ⊆ Finset.range n := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    have hj' : j < n / a := Finset.mem_range.mp hj
    have h2 : a * (n / a) = n := Nat.mul_div_cancel' hnd
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj' (by omega)) (by omega))
  have hcard : T.card = n / a := by
    rw [hT, Finset.card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left (by omega) e)]
    rw [Finset.card_range]
  have hdisj : Disjoint T ((Finset.range n).filter (fun x => n.Coprime x)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
    have hc : Nat.Coprime n (a * j) := (Finset.mem_filter.mp h2).2
    have hd : a ∣ Nat.gcd n (a * j) := Nat.dvd_gcd hnd (dvd_mul_right a j)
    rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hd
    have : a ≤ 1 := Nat.le_of_dvd (by decide) hd
    omega
  calc Nat.totient n
      = ((Finset.range n).filter (fun x => n.Coprime x)).card := Nat.totient_eq_card_coprime n
    _ ≤ (Finset.range n \ T).card := by
        refine Finset.card_le_card (Finset.subset_iff.mpr fun m hm => ?_)
        rw [Finset.mem_sdiff]
        refine ⟨(Finset.mem_filter.mp hm).1, fun h => ?_⟩
        exact (Finset.disjoint_left.mp hdisj) h hm
    _ = n - n / a := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hcard, Finset.card_range]

/-- `n ^ 2 < 2 ^ n` for `10 ≤ n`. -/
theorem sq_lt_two_pow : ∀ n : ℕ, 10 ≤ n → n ^ 2 < 2 ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rcases Nat.lt_or_ge n 10 with hn | hn
    · have hn2 : n = 9 := by omega
      subst hn2
      norm_num
    · have h1 : n ^ 2 < 2 ^ n := ih hn
      have hA : 2 * n + 1 ≤ 3 * n := by omega
      have hB : 3 * n ≤ n * n := by
        rw [Nat.mul_comm 3 n, Nat.mul_comm n n]
        exact Nat.mul_le_mul_left n (by omega)
      have h2 : 2 * n + 1 ≤ n ^ 2 := by
        rw [pow_two]
        exact Nat.le_trans hA hB
      calc (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left h2 (n ^ 2)
        _ = 2 * n ^ 2 := by ring
        _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 2 ^ (n + 1) := by rw [Nat.pow_succ]; ring

/-- `(k - 1) ^ 2 < k + 2 ^ k` for every `k ≥ 1`. -/
theorem key (k : ℕ) (hk : 1 ≤ k) : (k - 1) ^ 2 < k + 2 ^ k := by
  rcases Nat.lt_or_ge k 10 with h | h
  · interval_cases k <;> norm_num
  · have := sq_lt_two_pow k h
    have h2 : (k - 1) ^ 2 ≤ k ^ 2 := by
      rw [pow_two, pow_two]
      exact Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le k 1)
    omega

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a057663.main := by
  intro k hk
  have hA : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  constructor
  · intro h
    have hn1 : 1 < k + 2 ^ k := by
      have : 1 < (2 : ℕ) ^ k := Nat.one_lt_pow (by omega) (by decide)
      omega
    have hφk : 1 ≤ Nat.totient k := Nat.totient_pos.mpr (by omega)
    have hφkn : Nat.totient k ≤ k := Nat.totient_le k
    have hbound : (k + 2 ^ k) - Nat.totient (k + 2 ^ k) ≤ k - 1 := by omega
    have hnp : (k + 2 ^ k).Prime := by
      by_contra hnp2
      obtain ⟨a, had, ha2, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ k + 2 ^ k) hnp2
      obtain ⟨b, hab⟩ := had
      have hb1 : 1 ≤ b := by
        by_contra hc
        have hb0 : b = 0 := by omega
        rw [hb0] at hab
        omega
      have hb2 : 1 < b := by
        by_contra hc
        have hbs1 : b ≤ 1 := by omega
        rcases Nat.eq_or_lt_of_le hbs1 with hbe | hbe
        · rw [hbe, Nat.mul_one] at hab
          omega
        · omega
      have hdiva : (k + 2 ^ k) / a = b :=
        Nat.div_eq_of_eq_mul_left (by omega : 0 < a) (hab.trans (Nat.mul_comm a b))
      have hdivb : (k + 2 ^ k) / b = a := Nat.div_eq_of_eq_mul_left hb1 hab
      have hdva : a ∣ k + 2 ^ k := ⟨b, hab⟩
      have hdvb : b ∣ k + 2 ^ k := ⟨a, hab.trans (Nat.mul_comm a b)⟩
      have hφa : Nat.totient (k + 2 ^ k) ≤ (k + 2 ^ k) - b := by
        rw [← hdiva]
        exact OMA.Aux.totient_le_sub_div ha2 hdva hn1
      have hφb : Nat.totient (k + 2 ^ k) ≤ (k + 2 ^ k) - a := by
        rw [← hdivb]
        exact OMA.Aux.totient_le_sub_div hb2 hdvb hn1
      have htlen : Nat.totient (k + 2 ^ k) ≤ k + 2 ^ k := Nat.totient_le (k + 2 ^ k)
      have hbn : b ≤ k + 2 ^ k := Nat.le_of_dvd (by omega) hdvb
      have hana : a ≤ (k + 2 ^ k) - Nat.totient (k + 2 ^ k) := by omega
      have hbnb : b ≤ (k + 2 ^ k) - Nat.totient (k + 2 ^ k) := by omega
      have habk : a ≤ k - 1 := by omega
      have hbbk : b ≤ k - 1 := by omega
      have hab1 : a * b ≤ (k - 1) ^ 2 := by
        have hmul : a * b ≤ (k - 1) * (k - 1) := Nat.mul_le_mul habk hbbk
        rw [pow_two]
        exact hmul
      have := OMA.Aux.key k hk
      omega
    have hφk1 : Nat.totient k = k - 1 := by
      have h1 : Nat.totient (k + 2 ^ k) = k + 2 ^ k - 1 := Nat.totient_prime hnp
      omega
    have hk' : k.Prime := (Nat.totient_eq_iff_prime (by omega : 0 < k)).mp hφk1
    exact ⟨hk', hnp⟩
  · rintro ⟨hkp, hnp⟩
    rw [Nat.totient_prime hnp, Nat.totient_prime hkp]
    omega
