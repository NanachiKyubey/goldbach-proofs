import Mathlib

theorem Conjectures.Cuts.Task41443d02e0eda127ab9653cb : (∀ (x1 x2 : ℕ), (0 : ℕ) < x2 → (∏ x4 ∈ x2.primeFactors, if x4 ∣ x1 then ↑x4 / (↑x4 - (1 : ℝ)) else (1 : ℝ)) = ↑(x1.gcd x2) / ↑(x1.gcd x2).totient) := by
  intro N W hW
  let d := Nat.gcd N W
  change _ = (d : ℝ) / (d.totient : ℝ)
  have hd : 0 < d := Nat.gcd_pos_of_pos_right N hW
  have hFactors : W.primeFactors.filter (fun p => p ∣ N) = d.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp, hpW, _⟩, hpN⟩ => ⟨hp, Nat.dvd_gcd hpN hpW, hd.ne'⟩,
      fun ⟨hp, hpd, _⟩ => ⟨⟨hp, Nat.dvd_trans hpd (Nat.gcd_dvd_right N W), hW.ne'⟩,
        Nat.dvd_trans hpd (Nat.gcd_dvd_left N W)⟩⟩
  rw [← Finset.prod_filter, hFactors, Finset.prod_div_distrib]
  have hTotient : (d.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd).ne'
  have hPredPos (p : ℕ) (hp : p ∈ d.primeFactors) : 0 < (p : ℝ) - 1 := by
    apply sub_pos.mpr
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hDenom : (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
    (Finset.prod_pos hPredPos).ne'
  have hPredCast : (∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  have hEuler := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors d)
  simp only [Nat.cast_mul, Nat.cast_prod, hPredCast] at hEuler
  apply (div_eq_div_iff hDenom hTotient).2
  rw [mul_comm _ (d.totient : ℝ)]
  exact hEuler
