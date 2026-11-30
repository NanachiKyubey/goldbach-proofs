import Mathlib.Data.Nat.Prime.Defs

/-- Below the fourth power of a lower bound on the prime factors, excluding
    sorted triples of primes leaves only primes and products of two primes. -/
theorem Conjectures.Cuts.Task41ae3e50d9307f3128d493d5 :
    (∀ (x1 x2 : ℕ), (2 : ℕ) ≤ x1 → x2 ≤ x1.minFac → x1 < x2 ^ (4 : ℕ) → (¬∃ (x6 : ℕ) (x7 : ℕ) (x8 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ Nat.Prime x8 ∧ x6 ≤ x7 ∧ x7 ≤ x8 ∧ x6 * x7 * x8 = x1) → Nat.Prime x1 ∨ Nat.Prime x1.minFac ∧ Nat.Prime (x1 / x1.minFac)) := by
  intro m z hm hz hfour htriple
  by_cases hmPrime : m.Prime
  · exact Or.inl hmPrime
  let a := m.minFac
  let q := m / a
  have ha : a.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  refine Or.inr ⟨ha, ?_⟩
  change q.Prime
  by_contra hq
  have haq : a ≤ q := Nat.minFac_le_div (by omega) hmPrime
  have hqTwo : 2 ≤ q := ha.two_le.trans haq
  have hqa : q * a = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  let b := q.minFac
  let d := q / b
  have hb : b.Prime := Nat.minFac_prime (by omega : q ≠ 1)
  have hbd : b ≤ d := Nat.minFac_le_div (by omega) hq
  have hdb : d * b = q := Nat.div_mul_cancel (Nat.minFac_dvd q)
  have hqm : q ∣ m := ⟨a, hqa.symm⟩
  have hab : a ≤ b := Nat.minFac_le_of_dvd hb.two_le ((Nat.minFac_dvd q).trans hqm)
  have habd : a * b * d = m := by
    calc
      a * b * d = d * b * a := by ac_rfl
      _ = m := by rw [hdb, hqa]
  -- A prime remainder gives the excluded sorted triple. A composite remainder
  -- contributes at least the square of its least prime factor.
  by_cases hd : d.Prime
  · exact htriple ⟨a, b, d, ha, hb, hd, hab, hbd, habd⟩
  have hdTwo : 2 ≤ d := hb.two_le.trans hbd
  have hdm : d ∣ m := dvd_trans (show d ∣ q from ⟨b, hdb.symm⟩) hqm
  have had : a ≤ d.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : d ≠ 1)).two_le ((Nat.minFac_dvd d).trans hdm)
  have hzSq : z^2 ≤ d := (Nat.pow_le_pow_left (hz.trans had) 2).trans
    (Nat.minFac_sq_le_self (by omega) hd)
  apply (Nat.not_le_of_lt hfour)
  calc
    z^4 = (z * z) * z^2 := by simp [pow_succ, Nat.mul_assoc]
    _ ≤ (a * b) * d := Nat.mul_le_mul (Nat.mul_le_mul hz (hz.trans hab)) hzSq
    _ = m := habd
