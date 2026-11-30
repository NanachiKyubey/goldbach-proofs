import Mathlib.Data.Nat.Prime.Defs

theorem Conjectures.Cuts.Task0b85519af4cac30b2dd95686 :
    ∀ (x1 : ℤ) (x2 x3 x4 : ℕ), x3 < x2 → x4 < x2 → ↑x2 ∣ x1 - ↑x3 - ↑x4 →
      ((∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ↑x8 + ↑x9 = x1 ∧ x8 % x2 = x3 ∧ x9 % x2 = x4) ↔
       ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ↑x8 + ↑x9 = x1 ∧ x8 % x2 = x3) := by
  intro x1 x2 x3 x4 hx3 hx4 hdvd
  constructor
  · rintro ⟨p, q, hp, hq, hsum, hpm, _⟩
    exact ⟨p, q, hp, hq, hsum, hpm⟩
  · rintro ⟨p, q, hp, hq, hsum, hpm⟩
    refine ⟨p, q, hp, hq, hsum, hpm, ?_⟩
    obtain ⟨k, hk⟩ := hdvd
    have hdiv : (x2 : ℤ) ∣ (q : ℤ) - (x4 : ℤ) := by
      refine ⟨k - (p / x2 : ℕ), ?_⟩
      have hpdiv : p = x2 * (p / x2) + x3 := by
        have := Nat.div_add_mod p x2
        omega
      have hpz : (p : ℤ) = (x2 : ℤ) * ((p / x2 : ℕ) : ℤ) + (x3 : ℤ) := by exact_mod_cast hpdiv
      have h1 : (q : ℤ) - (x4 : ℤ) = (x1 - (x3 : ℤ) - (x4 : ℤ)) - ((p : ℤ) - (x3 : ℤ)) := by omega
      rw [h1, hk, hpz]
      have h2 : (x2 : ℤ) * ((p / x2 : ℕ) : ℤ) + (x3 : ℤ) - (x3 : ℤ) =
          (x2 : ℤ) * ((p / x2 : ℕ) : ℤ) := by omega
      rw [h2, ← Int.mul_sub]
    have hmod0 : ((q : ℤ) - (x4 : ℤ)) % (x2 : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdiv
    have hqm : (q : ℤ) % (x2 : ℤ) = (x4 : ℤ) % (x2 : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod0
    have hx4m : (x4 : ℤ) % (x2 : ℤ) = (x4 : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hx4m] at hqm
    have hqcast : ((q % x2 : ℕ) : ℤ) = (q : ℤ) % (x2 : ℤ) := Int.natCast_emod q x2
    omega
