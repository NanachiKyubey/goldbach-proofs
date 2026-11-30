import Mathlib

theorem Conjectures.Cuts.Taskb659a10f2d5609ee012497c1 : (∀ (x1 : ℕ), ∃ (x2 : ℕ), x1 < x2 ∧ Nat.Prime x2 ∧ x2 % (4 : ℕ) = (1 : ℕ)) := by
  intro x1
  set a := (2 : ℕ) * Nat.factorial (x1 + 1) with ha
  have ha1 : 1 ≤ a := by
    rw [ha]
    have hf : 1 ≤ Nat.factorial (x1 + 1) := Nat.succ_le_of_lt (Nat.factorial_pos (x1 + 1))
    linarith
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by nlinarith : a * a + 1 ≠ 1)
  have hpa : ¬ p ∣ a := by
    intro h
    have hsq : p ∣ a * a := h.mul_right a
    have hsub : p ∣ (a * a + 1) - a * a := Nat.dvd_sub hdvd hsq
    have h1 : p ∣ 1 := by simpa using hsub
    exact hp.not_dvd_one h1
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    have h2a : (2 : ℕ) ∣ a := by
      rw [ha]
      exact Nat.dvd_mul_right 2 (Nat.factorial (x1 + 1))
    have hsub : (2 : ℕ) ∣ (a * a + 1) - a * a := Nat.dvd_sub hdvd (h2a.mul_right a)
    simp only [Nat.add_sub_cancel_left] at hsub
    exact absurd hsub (by decide : ¬ (2 : ℕ) ∣ 1)
  have hgt : x1 < p := by
    by_contra hle
    have hfac : p ∣ Nat.factorial (x1 + 1) := by
      rw [hp.dvd_factorial]
      omega
    have hpa' : p ∣ a := by
      rw [ha, Nat.mul_comm]
      exact hfac.mul_right 2
    exact hpa hpa'
  haveI : Fact p.Prime := ⟨hp⟩
  have hz : ((a * a + 1 : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdvd
  have hy : ((a : ℤ) : ZMod p) ^ 2 = -1 := by
    have hadd : ((a : ℤ) : ZMod p) ^ 2 + 1 = 0 := by
      calc ((a : ℤ) : ZMod p) ^ 2 + 1 = ((a * a + 1 : ℤ) : ZMod p) := by push_cast; ring
        _ = 0 := hz
    rw [add_eq_zero_iff_eq_neg] at hadd
    simpa using hadd
  have hmod : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hy
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h1
    · exact absurd h2 hp2
    · exact h1
  exact ⟨p, hgt, hp, by omega⟩
