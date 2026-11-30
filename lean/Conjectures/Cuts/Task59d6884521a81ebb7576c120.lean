import Mathlib

-- Reflection symmetry t -> 1 - t implies the integral over (x10 n \ x8 n) is real,
-- adapting the arc-reflection method from Discussion #4721 and Conjectures.Cuts.Task1ebcbc34ab48b907b922baf3.

theorem Conjectures.Cuts.Task59d6884521a81ebb7576c120 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊√(↑x9 : ℝ) / (↑(Nat.log (2 : ℕ) (x9 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x9 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑((256 : ℕ) * x9 x10 * x4 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → |(∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x10 x14 \ x8 x14).indicator (x5 x14) x17).im| ≤ x11 * (↑x14 : ℝ) / (2 : ℝ)) := by
  dsimp only
  intro e he
  refine ⟨0, ?_⟩
  intro n _ _
  have harc : ∀ (Q R : ℕ) (t : ℝ),
      (1 - t ∈ {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
          |x - (a : ℝ) / q| ≤ (R : ℝ) / ((q : ℝ) * n)}) ↔
        (t ∈ {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
          |x - (a : ℝ) / q| ≤ (R : ℝ) / ((q : ℝ) * n)}) := by
    suffices hdir : ∀ (Q R : ℕ) (t : ℝ),
        (t ∈ {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
            |x - (a : ℝ) / q| ≤ (R : ℝ) / ((q : ℝ) * n)}) →
          (1 - t ∈ {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
            |x - (a : ℝ) / q| ≤ (R : ℝ) / ((q : ℝ) * n)}) by
      intro Q R t
      constructor
      · intro h
        simpa [sub_sub_cancel] using hdir Q R (1 - t) h
      · exact hdir Q R t
    rintro Q R t ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩
    refine ⟨q, q - a, hq1, hqQ, Nat.sub_le q a, ?_, ?_⟩
    · refine Nat.coprime_of_dvd fun p hp hpa hpq => hp.not_dvd_one ?_
      have hpa' : p ∣ a := by
        rw [← Nat.sub_sub_self haq]
        exact Nat.dvd_sub hpq hpa
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hpa' hpq
    · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : ((q - a : ℕ) : ℝ) = (q : ℝ) - (a : ℝ) := Nat.cast_sub haq
      rw [hsub]
      have hid : 1 - t - ((q : ℝ) - (a : ℝ)) / (q : ℝ) = -(t - (a : ℝ) / (q : ℝ)) := by
        field_simp
        ring
      rw [hid, abs_neg]
      exact hdist
  have hphase_nat : ∀ (m : ℕ) (x : ℝ),
      Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑m : ℝ) * (1 - x))) : ℂ) * Complex.I) =
        starRingEnd ℂ (Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑m : ℝ) * x)) : ℂ) * Complex.I)) := by
    intro m x
    have hconj : starRingEnd ℂ (Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑m : ℝ) * x)) : ℂ) * Complex.I)) =
        Complex.exp (-(↑((2 : ℝ) * Real.pi * ((↑m : ℝ) * x)) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    rw [hconj]
    have harg : (↑((2 : ℝ) * Real.pi * ((↑m : ℝ) * (1 - x))) : ℂ) * Complex.I =
        -(↑((2 : ℝ) * Real.pi * ((↑m : ℝ) * x)) : ℂ) * Complex.I + ↑m * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hf : ∀ t : ℝ,
      ((∑ x6 ∈ Finset.range (n + 1),
          (↑(if Nat.Prime x6 then Real.log (↑x6 : ℝ) else (0 : ℝ)) : ℂ) *
            Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x6 : ℝ) * (1 - t))) : ℂ) * Complex.I)) ^ 2 *
        Complex.exp ((↑((2 : ℝ) * Real.pi * (-(↑n : ℝ) * (1 - t))) : ℂ) * Complex.I)) =
      starRingEnd ℂ
        ((∑ x6 ∈ Finset.range (n + 1),
          (↑(if Nat.Prime x6 then Real.log (↑x6 : ℝ) else (0 : ℝ)) : ℂ) *
            Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x6 : ℝ) * t)) : ℂ) * Complex.I)) ^ 2 *
        Complex.exp ((↑((2 : ℝ) * Real.pi * (-(↑n : ℝ) * t)) : ℂ) * Complex.I)) := by
    intro t
    have hsum :
        (∑ x6 ∈ Finset.range (n + 1),
          (↑(if Nat.Prime x6 then Real.log (↑x6 : ℝ) else (0 : ℝ)) : ℂ) *
            Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x6 : ℝ) * (1 - t))) : ℂ) * Complex.I)) =
        starRingEnd ℂ
          (∑ x6 ∈ Finset.range (n + 1),
            (↑(if Nat.Prime x6 then Real.log (↑x6 : ℝ) else (0 : ℝ)) : ℂ) *
              Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x6 : ℝ) * t)) : ℂ) * Complex.I)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [map_mul, Complex.conj_ofReal, hphase_nat]
    have hexp_n :
        Complex.exp ((↑((2 : ℝ) * Real.pi * (-(↑n : ℝ) * (1 - t))) : ℂ) * Complex.I) =
        starRingEnd ℂ (Complex.exp ((↑((2 : ℝ) * Real.pi * (-(↑n : ℝ) * t)) : ℂ) * Complex.I)) := by
      have hconj : starRingEnd ℂ (Complex.exp ((↑((2 : ℝ) * Real.pi * (-(↑n : ℝ) * t)) : ℂ) * Complex.I)) =
          Complex.exp (-(↑((2 : ℝ) * Real.pi * (-(↑n : ℝ) * t)) : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring_nf
      rw [hconj]
      have harg : (↑((2 : ℝ) * Real.pi * (-(↑n : ℝ) * (1 - t))) : ℂ) * Complex.I =
          -(↑((2 : ℝ) * Real.pi * (-(↑n : ℝ) * t)) : ℂ) * Complex.I + (-((↑n : ℂ))) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add]
      have hper : Complex.exp ((-((↑n : ℂ))) * (2 * Real.pi * Complex.I)) = 1 := by
        simpa using Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ))
      rw [hper, mul_one]
    rw [map_mul, map_pow, hsum, hexp_n]
  have him : ∀ (A B : Set ℝ) (F : ℝ → ℂ),
      (∀ t, 1 - t ∈ A ↔ t ∈ A) → (∀ t, 1 - t ∈ B ↔ t ∈ B) → (∀ t, F (1 - t) = starRingEnd ℂ (F t)) →
      (∫ x in (0 : ℝ)..(1 : ℝ), (A \ B).indicator F x).im = 0 := by
    intro A B F hA hB hF
    let g : ℝ → ℂ := (A \ B).indicator F
    have hg : ∀ t, g (1 - t) = starRingEnd ℂ (g t) := by
      intro t
      dsimp [g]
      by_cases ht : t ∈ A \ B
      · have h1t : 1 - t ∈ A \ B := ⟨(hA t).mpr ht.1, fun h => ht.2 ((hB t).mp h)⟩
        rw [Set.indicator_of_mem h1t, Set.indicator_of_mem ht, hF t]
      · have h1t : 1 - t ∉ A \ B := fun h => ht ⟨(hA t).mp h.1, fun h2 => h.2 ((hB t).mpr h2)⟩
        rw [Set.indicator_of_notMem h1t, Set.indicator_of_notMem ht, map_zero]
    have hint : (∫ t in (0 : ℝ)..(1 : ℝ), g t) = starRingEnd ℂ (∫ t in (0 : ℝ)..(1 : ℝ), g t) := by
      calc (∫ t in (0 : ℝ)..(1 : ℝ), g t)
          = ∫ t in (0 : ℝ)..(1 : ℝ), g (1 - t) := by
            have h := (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) g 1).symm
            simp only [sub_zero, sub_self] at h
            exact h
        _ = ∫ t in (0 : ℝ)..(1 : ℝ), starRingEnd ℂ (g t) := by simp_rw [hg]
        _ = starRingEnd ℂ (∫ t in (0 : ℝ)..(1 : ℝ), g t) := by
            simp [intervalIntegral, integral_conj]
    exact Complex.conj_eq_iff_im.mp hint.symm
  rw [him _ _ _ (harc _ _) (harc _ _) hf, abs_zero]
  positivity
