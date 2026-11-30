import Mathlib

open scoped BigOperators

namespace Conjectures.Cuts.Taskcfe8ef824f9dbcb2c33366ee_aux

private noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I)

private lemma star_phase (x : ℝ) :
    star (phase x) = Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) := by
  dsimp only [phase]
  change (starRingEnd ℂ) (Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I)) =
    Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private lemma phase_mul_star (j k : ℕ) (t : ℝ) :
    phase ((j : ℝ) * t) * star (phase ((k : ℝ) * t)) =
      Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
  rw [star_phase]
  dsimp only [phase]
  rw [← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    Int.cast_sub, Int.cast_natCast]
  ring

private lemma int_exp_half (m : ℤ) :
    intervalIntegral
      (fun t : ℝ => Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
      (-(1 / 2 : ℝ)) (1 / 2 : ℝ) MeasureTheory.volume = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
    norm_num
  · simp only [hm, ↓reduceIte]
    set c : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      dsimp only [c]
      have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero hm0 (mul_ne_zero (mul_ne_zero two_ne_zero hpi0) Complex.I_ne_zero)
    have hderiv : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
      simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hexp_eq : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * (-(1 / 2 : ℝ) : ℂ)) := by
      have hdiff : c * ((1 / 2 : ℝ) : ℂ) =
          c * (-(1 / 2 : ℝ) : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp only [c]
        push_cast
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I m, mul_one]
    rw [hexp_eq]
    simp only [Complex.ofReal_neg, sub_self]

private lemma parseval_half (A : Finset ℕ) :
    intervalIntegral
      (fun t : ℝ => ‖∑ k ∈ A, phase ((k : ℝ) * t)‖ ^ (2 : ℕ))
      (-(1 / 2 : ℝ)) (1 / 2 : ℝ) MeasureTheory.volume = (A.card : ℝ) := by
  let S : ℝ → ℂ := fun t => ∑ k ∈ A, phase ((k : ℝ) * t)
  have hpoint : ∀ t : ℝ,
      ((‖S t‖ ^ (2 : ℕ) : ℝ) : ℂ) =
        ∑ j ∈ A, ∑ k ∈ A,
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
    intro t
    have hns : ((‖S t‖ ^ (2 : ℕ) : ℝ) : ℂ) = S t * star (S t) := by
      have hmc := Complex.mul_conj (S t)
      rw [Complex.normSq_eq_norm_sq] at hmc
      exact hmc.symm
    rw [hns]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact phase_mul_star j k t
  have hcomplex :
      ((intervalIntegral (fun t : ℝ => ‖S t‖ ^ (2 : ℕ)) (-(1 / 2 : ℝ)) (1 / 2 : ℝ) MeasureTheory.volume : ℝ) : ℂ) =
        (A.card : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    calc
      intervalIntegral (fun t : ℝ => ((‖S t‖ ^ (2 : ℕ) : ℝ) : ℂ)) (-(1 / 2 : ℝ)) (1 / 2 : ℝ) MeasureTheory.volume
        = intervalIntegral
            (fun t : ℝ => ∑ j ∈ A, ∑ k ∈ A,
              Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
            (-(1 / 2 : ℝ)) (1 / 2 : ℝ) MeasureTheory.volume :=
          intervalIntegral.integral_congr fun t _ => hpoint t
      _ = ∑ j ∈ A,
            intervalIntegral
              (fun t : ℝ => ∑ k ∈ A,
                Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
              (-(1 / 2 : ℝ)) (1 / 2 : ℝ) MeasureTheory.volume := by
          refine intervalIntegral.integral_finsetSum fun j _ => ?_
          have hcont : Continuous (fun t : ℝ => ∑ k ∈ A,
              Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))) := by
            fun_prop
          exact hcont.intervalIntegrable _ _
      _ = ∑ j ∈ A, ∑ k ∈ A,
            intervalIntegral
              (fun t : ℝ =>
                Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
              (-(1 / 2 : ℝ)) (1 / 2 : ℝ) MeasureTheory.volume := by
          refine Finset.sum_congr rfl fun j _ => ?_
          refine intervalIntegral.integral_finsetSum fun k _ => ?_
          have hcont : Continuous (fun t : ℝ =>
              Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))) := by
            fun_prop
          exact hcont.intervalIntegrable _ _
      _ = ∑ j ∈ A, ∑ k ∈ A, if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          exact int_exp_half ((j : ℤ) - (k : ℤ))
      _ = ∑ j ∈ A, ∑ k ∈ A, if j = k then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          by_cases hjk : j = k
          · subst hjk; simp
          · have hz : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
            simp [hjk, hz]
      _ = (A.card : ℂ) := by
          simp
  exact_mod_cast hcomplex

private def sqfBound (q : ℕ) : ℕ :=
  if 4 ∣ q ∨ 9 ∣ q ∨ 25 ∣ q ∨ 49 ∣ q then 0
  else (10000 + q.totient - 1) / q.totient

private lemma sqfBound_sum_le : (∑ q ∈ Finset.Icc 1 105, sqfBound q) ≤ 60000 := by
  have h1 : (∑ q ∈ Finset.Ico 1 16, sqfBound q) = 41418 := by decide
  have h2 : (∑ q ∈ Finset.Ico 16 31, sqfBound q) = 5912 := by decide
  have h3 : (∑ q ∈ Finset.Ico 31 46, sqfBound q) = 4450 := by decide
  have h4 : (∑ q ∈ Finset.Ico 46 61, sqfBound q) = 2238 := by decide
  have h5 : (∑ q ∈ Finset.Ico 61 76, sqfBound q) = 2567 := by decide
  have h6 : (∑ q ∈ Finset.Ico 76 91, sqfBound q) = 1774 := by decide
  have h7 : (∑ q ∈ Finset.Ico 91 106, sqfBound q) = 1489 := by decide
  have hcc : Finset.Icc 1 105 = Finset.Ico 1 106 := rfl
  rw [hcc,
    ← Finset.sum_Ico_consecutive sqfBound (by omega : 1 ≤ 91) (by omega : 91 ≤ 106),
    ← Finset.sum_Ico_consecutive sqfBound (by omega : 1 ≤ 76) (by omega : 76 ≤ 91),
    ← Finset.sum_Ico_consecutive sqfBound (by omega : 1 ≤ 61) (by omega : 61 ≤ 76),
    ← Finset.sum_Ico_consecutive sqfBound (by omega : 1 ≤ 46) (by omega : 46 ≤ 61),
    ← Finset.sum_Ico_consecutive sqfBound (by omega : 1 ≤ 31) (by omega : 31 ≤ 46),
    ← Finset.sum_Ico_consecutive sqfBound (by omega : 1 ≤ 16) (by omega : 16 ≤ 31),
    h1, h2, h3, h4, h5, h6, h7]
  norm_num

private lemma term_le_sqfBound (q : ℕ) (hq1 : 1 ≤ q) (hq2 : q ≤ 105) :
    (ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ) ≤ (sqfBound q : ℝ) / 10000 := by
  have hphi_pos : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  have hphi_real : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr hphi_pos
  by_cases hdiv : 4 ∣ q ∨ 9 ∣ q ∨ 25 ∣ q ∨ 49 ∣ q
  · have hns : ¬ Squarefree q := by
      intro hs
      rcases hdiv with h | h | h | h
      · exact (by decide : ¬ IsUnit (2 : ℕ)) (hs 2 (by simpa [pow_two] using h))
      · exact (by decide : ¬ IsUnit (3 : ℕ)) (hs 3 (by simpa [pow_two] using h))
      · exact (by decide : ¬ IsUnit (5 : ℕ)) (hs 5 (by simpa [pow_two] using h))
      · exact (by decide : ¬ IsUnit (7 : ℕ)) (hs 7 (by simpa [pow_two] using h))
    have hmu : ArithmeticFunction.moebius q = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns
    simp [sqfBound, hdiv, hmu]
  · have hmu_sq : (ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) ≤ 1 := by
      have habs : |ArithmeticFunction.moebius q| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      have h1 : (ArithmeticFunction.moebius q) ^ 2 ≤ 1 := by
        nlinarith [abs_le.mp habs]
      exact_mod_cast h1
    have hdiv_nat : 10000 ≤ sqfBound q * q.totient := by
      dsimp only [sqfBound]
      simp only [hdiv, ↓reduceIte]
      have hmod : 10000 ≤ ((10000 + q.totient - 1) / q.totient) * q.totient := by
        have := Nat.lt_div_mul_add hphi_pos (a := 10000 + q.totient - 1)
        omega
      exact hmod
    have hdiv_real : (1 : ℝ) / (q.totient : ℝ) ≤ (sqfBound q : ℝ) / 10000 := by
      rw [div_le_div_iff₀ hphi_real (by norm_num)]
      have hcast : (10000 : ℝ) ≤ (sqfBound q : ℝ) * (q.totient : ℝ) := by exact_mod_cast hdiv_nat
      linarith
    calc
      (ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ)
        ≤ 1 / (q.totient : ℝ) := by exact div_le_div_of_nonneg_right hmu_sq hphi_real.le
      _ ≤ (sqfBound q : ℝ) / 10000 := hdiv_real

private lemma moebius_totient_sum_le :
    ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
      (ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ) ≤ 6 := by
  calc
    ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
        (ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), (sqfBound q : ℝ) / 10000 := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
        exact term_le_sqfBound q hq1 hq2
    _ = ((∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), sqfBound q : ℕ) : ℝ) / 10000 := by
        rw [← Finset.sum_div, Nat.cast_sum]
    _ ≤ (60000 : ℝ) / 10000 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast sqfBound_sum_le
    _ = 6 := by norm_num

end Conjectures.Cuts.Taskcfe8ef824f9dbcb2c33366ee_aux

open Conjectures.Cuts.Taskcfe8ef824f9dbcb2c33366ee_aux

theorem Conjectures.Cuts.Taskcfe8ef824f9dbcb2c33366ee : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); ∀ (x2 : ℕ), (4000000000000000000 : ℕ) < x2 → (30 : ℕ) ∣ x2 → ↑x2 < Real.exp (Real.exp (19 / 5 : ℝ)) → ∑ x6 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x7 ∈ Finset.range x6 with x7.Coprime x6, ∫ (x8 : ℝ) in -((105 : ℝ) / (↑x6 * ↑x2))..(105 : ℝ) / (↑x6 * ↑x2), ‖↑(ArithmeticFunction.moebius x6) / ↑x6.totient * ∑ x9 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x9 * x8)‖ ^ (2 : ℕ) ≤ (6 : ℝ) * ↑x2) := by
  intro x1 x2 hx2_big _hx2_div _hx2_top
  let V : ℝ → ℂ := fun t => ∑ x9 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x9 * t)
  have hV_int : IntervalIntegrable (fun t : ℝ => ‖V t‖ ^ (2 : ℕ)) MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    have hcont : Continuous (fun t : ℝ => ‖V t‖ ^ (2 : ℕ)) := by
      dsimp only [V, x1]
      fun_prop
    exact hcont.intervalIntegrable _ _
  have hparseval :
      ∫ (t : ℝ) in -(1 / 2 : ℝ)..(1 / 2 : ℝ), ‖V t‖ ^ (2 : ℕ) = (x2 : ℝ) := by
    have hV_eq : (fun t : ℝ => ‖V t‖ ^ (2 : ℕ)) =
        fun t : ℝ => ‖∑ k ∈ Finset.Icc (1 : ℕ) x2, phase ((k : ℝ) * t)‖ ^ (2 : ℕ) := rfl
    rw [hV_eq, parseval_half (Finset.Icc (1 : ℕ) x2)]
    simp
  have hbound_each : ∀ x6 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
      ∑ _x7 ∈ Finset.range x6 with _x7.Coprime x6,
        ∫ (x8 : ℝ) in -((105 : ℝ) / (↑x6 * ↑x2))..(105 : ℝ) / (↑x6 * ↑x2),
          ‖↑(ArithmeticFunction.moebius x6) / ↑x6.totient * V x8‖ ^ (2 : ℕ)
      ≤ (ArithmeticFunction.moebius x6 : ℝ) ^ (2 : ℕ) / (x6.totient : ℝ) * (x2 : ℝ) := by
    intro x6 hx6
    obtain ⟨hx6_lo, hx6_hi⟩ := Finset.mem_Icc.mp hx6
    have hphi_pos : (0 : ℝ) < (x6.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hcard : ({x7 ∈ Finset.range x6 | x7.Coprime x6} : Finset ℕ).card = x6.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp [Nat.coprime_comm]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hnorm_eq : ∀ x8 : ℝ,
        ‖(↑(ArithmeticFunction.moebius x6) : ℂ) / ↑x6.totient * V x8‖ ^ (2 : ℕ) =
          ((ArithmeticFunction.moebius x6 : ℝ) ^ (2 : ℕ) / (x6.totient : ℝ) ^ (2 : ℕ)) * ‖V x8‖ ^ (2 : ℕ) := by
      intro x8
      rw [norm_mul, mul_pow, norm_div, Complex.norm_intCast, Complex.norm_natCast]
      have hsq : (|((ArithmeticFunction.moebius x6 : ℝ))| / (x6.totient : ℝ)) ^ (2 : ℕ) =
          (ArithmeticFunction.moebius x6 : ℝ) ^ (2 : ℕ) / (x6.totient : ℝ) ^ (2 : ℕ) := by
        rw [div_pow, sq_abs]
      rw [hsq]
    simp_rw [hnorm_eq, intervalIntegral.integral_const_mul]
    have ha_le : (105 : ℝ) / ((x6 : ℝ) * (x2 : ℝ)) ≤ 1 / 2 := by
      have hx6_r : (1 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hx6_lo
      have hx2_r : (210 : ℝ) ≤ (x2 : ℝ) := by
        have : (210 : ℕ) ≤ x2 := by omega
        exact_mod_cast this
      have hden : (210 : ℝ) ≤ (x6 : ℝ) * (x2 : ℝ) := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hint_le :
        ∫ (x8 : ℝ) in -((105 : ℝ) / (↑x6 * ↑x2))..(105 : ℝ) / (↑x6 * ↑x2), ‖V x8‖ ^ (2 : ℕ)
          ≤ ∫ (x8 : ℝ) in -(1 / 2 : ℝ)..(1 / 2 : ℝ), ‖V x8‖ ^ (2 : ℕ) := by
      apply intervalIntegral.integral_mono_interval
      · linarith
      · have hpos : (0 : ℝ) ≤ (105 : ℝ) / ((x6 : ℝ) * (x2 : ℝ)) := by positivity
        linarith
      · exact ha_le
      · exact Filter.Eventually.of_forall fun _ => by positivity
      · exact hV_int
    rw [hparseval] at hint_le
    have hcoeff_nonneg : 0 ≤ (ArithmeticFunction.moebius x6 : ℝ) ^ (2 : ℕ) / (x6.totient : ℝ) ^ (2 : ℕ) := by
      positivity
    calc
      (x6.totient : ℝ) *
          (((ArithmeticFunction.moebius x6 : ℝ) ^ (2 : ℕ) / (x6.totient : ℝ) ^ (2 : ℕ)) *
            ∫ (x8 : ℝ) in -((105 : ℝ) / (↑x6 * ↑x2))..(105 : ℝ) / (↑x6 * ↑x2), ‖V x8‖ ^ (2 : ℕ))
        ≤ (x6.totient : ℝ) *
            (((ArithmeticFunction.moebius x6 : ℝ) ^ (2 : ℕ) / (x6.totient : ℝ) ^ (2 : ℕ)) * (x2 : ℝ)) := by
          gcongr
      _ = (ArithmeticFunction.moebius x6 : ℝ) ^ (2 : ℕ) / (x6.totient : ℝ) * (x2 : ℝ) := by
          field_simp [hphi_pos.ne']
  calc
    ∑ x6 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
        ∑ x7 ∈ Finset.range x6 with x7.Coprime x6,
          ∫ (x8 : ℝ) in -((105 : ℝ) / (↑x6 * ↑x2))..(105 : ℝ) / (↑x6 * ↑x2),
            ‖↑(ArithmeticFunction.moebius x6) / ↑x6.totient * V x8‖ ^ (2 : ℕ)
      ≤ ∑ x6 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
          (ArithmeticFunction.moebius x6 : ℝ) ^ (2 : ℕ) / (x6.totient : ℝ) * (x2 : ℝ) :=
        Finset.sum_le_sum fun x6 hx6 => hbound_each x6 hx6
    _ = (∑ x6 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
          (ArithmeticFunction.moebius x6 : ℝ) ^ (2 : ℕ) / (x6.totient : ℝ)) * (x2 : ℝ) := by
        rw [← Finset.sum_mul]
    _ ≤ 6 * (x2 : ℝ) := by
        gcongr
        exact moebius_totient_sum_le
