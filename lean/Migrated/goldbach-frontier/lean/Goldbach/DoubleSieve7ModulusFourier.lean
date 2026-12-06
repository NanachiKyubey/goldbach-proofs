import Goldbach.DoubleSieve7PoissonDyadDeriv

namespace Goldbach.DS7

open Finset Function MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap Topology

noncomputable section

/-- Put the period-four coefficient on the unit interval, with a cutoff
that vanishes near both endpoints. -/
def rescaledModulusWeight (F : ℝ → ℂ) (v : ℝ) : ℂ :=
  (coefficientCutoff (4 * v) : ℂ) * F (4 * v)

def modulusFourierCoeff (F : ℝ → ℂ) (l : ℤ) : ℂ := 𝓕 (rescaledModulusWeight F) (l : ℝ)

def modulusModeDecay (l : ℤ) : ℝ := ((1 + |(l : ℝ)|) ^ (10 : ℕ))⁻¹

theorem modulusModeDecay_nonneg (l : ℤ) : 0 ≤ modulusModeDecay l := by
  unfold modulusModeDecay
  positivity

theorem modulusModeDecay_weighted_le (l : ℤ) :
    (1 + |(l : ℝ) / 4|) ^ (7 : ℕ) * modulusModeDecay l ≤ ((1 + |(l : ℝ)|) ^ 2)⁻¹ := by
  let z := |(l : ℝ)|
  have hz : 0 ≤ z := abs_nonneg _
  rw [modulusModeDecay, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  change (1 + z / 4) ^ (7 : ℕ) * ((1 + z) ^ (10 : ℕ))⁻¹ ≤ ((1 + z) ^ 2)⁻¹
  have h₁ : (1 + z / 4) ^ (7 : ℕ) ≤ (1 + z) ^ (7 : ℕ) := by gcongr; linarith only [hz]
  have h₂ : (1 + z) ^ 2 ≤ (1 + z) ^ (3 : ℕ) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right hz) (by norm_num)
  have hD : 0 < (1 + z) ^ (10 : ℕ) := by positivity
  calc
    _ ≤ (1 + z) ^ (7 : ℕ) * ((1 + z) ^ (10 : ℕ))⁻¹ := by gcongr
    _ = ((1 + z) ^ (3 : ℕ))⁻¹ := by
      have h0 : 1 + z ≠ 0 := by positivity
      field_simp
    _ ≤ _ := inv_anti₀ (by positivity) h₂

theorem summable_modulusModeDecay : Summable modulusModeDecay := by
  refine DoubleSieve5Poisson.summable_int_weight.of_nonneg_of_le modulusModeDecay_nonneg (fun l => ?_)
  have h : 1 ≤ (1 + |(l : ℝ) / 4|) ^ (7 : ℕ) := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  exact (le_mul_of_one_le_left (modulusModeDecay_nonneg l) h).trans
    (modulusModeDecay_weighted_le l)

theorem rescaledModulusWeight_support (F : ℝ → ℂ) :
    support (rescaledModulusWeight F) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro v hv
  have hcv : 4 * v ∈ support coefficientCutoff := by
    by_contra hn
    exact hv (by simp [rescaledModulusWeight, notMem_support.mp hn])
  have h := coefficientCutoff_support hcv
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem rescaledModulusWeight_smooth {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (rescaledModulusWeight F) := by
  have hscale : ContDiff ℝ ∞ (fun v : ℝ => 4 * v) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp coefficientCutoff_smooth).comp hscale).mul (hF.comp hscale)

private theorem modulusPhase_norm (v : ℝ) : ‖modulusPhase v‖ = 1 := by
  have h : modulusPhase v = e v := by
    unfold modulusPhase e
    congr 1
    ring
  rw [h, ModelMajor.norm_e]

private theorem smoothUnitInterval_decay {f : ℝ → ℂ} {U : ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : support f ⊆ Set.Icc (0 : ℝ) 1)
    (hb : ∀ j ≤ (10 : ℕ), ∀ v ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ j f v‖ ≤ U) (l : ℤ) :
    ‖𝓕 f (l : ℝ)‖ ≤ U * modulusModeDecay l := by
  let S := Set.Icc (0 : ℝ) 1
  have hts : tsupport f ⊆ S := closure_minimal hs isClosed_Icc
  have hz (j : ℕ) {v : ℝ} (hv : v ∉ S) : iteratedDeriv j f v = 0 := by
    have hN : v ∉ support (iteratedFDeriv ℝ j f) := fun h => hv (hts (support_iteratedFDeriv_subset j h))
    simp [iteratedDeriv, notMem_support.mp hN]
  have hi (j : ℕ) : Integrable (iteratedDeriv j f) := by
    have hOrder : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top)
    exact (hf.continuous_iteratedDeriv j hOrder).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc (fun _ hv => hz j hv))
  have hInt (j : ℕ) (hj : j ≤ 10) : (∫ v, ‖iteratedDeriv j f v‖) ≤ U := by
    have he : S.indicator (fun v => ‖iteratedDeriv j f v‖) = fun v => ‖iteratedDeriv j f v‖ := by
      funext v
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv, hz j hv, norm_zero]
    rw [← he, integral_indicator measurableSet_Icc]
    calc
      _ ≤ ∫ _ in S, U := by
        refine setIntegral_mono_on (hi j).norm.integrableOn continuous_const.integrableOn_Icc measurableSet_Icc ?_
        intro v hv
        rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hb j hj v hv
      _ = U := by simp [S, Measure.real, Real.volume_Icc]
  have hNorm (j : ℕ) (hj : j ≤ 10) : ‖𝓕 (iteratedDeriv j f) (l : ℝ)‖ ≤ U :=
    (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans (hInt j hj)
  by_cases hl : l = 0
  · subst l
    simpa [modulusModeDecay] using hNorm 0 (by norm_num)
  · have hl' : (1 : ℝ) ≤ |(l : ℝ)| := by
      rcases (show l ≤ -1 ∨ 1 ≤ l by omega) with h | h
      · have hr : (l : ℝ) ≤ -1 := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith only [hr])]
        linarith only [hr]
      · have hr : (1 : ℝ) ≤ l := by exact_mod_cast h
        exact hr.trans (le_abs_self _)
    have hπ : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
    have hscale : 1 + |(l : ℝ)| ≤ 2 * Real.pi * |(l : ℝ)| := by
      have h := mul_le_mul_of_nonneg_right hπ (abs_nonneg (l : ℝ))
      linarith only [hl', h]
    have hFour := congrArg (fun F : ℝ → ℂ => F (l : ℝ))
      (Real.fourier_iteratedDeriv (N := ⊤) hf (fun j _ => hi j) (n := 10) (by simp))
    have hNorm' := hNorm 10 le_rfl
    rw [hFour] at hNorm'
    have hphase : ‖2 * (Real.pi : ℂ) * Complex.I * ((l : ℝ) : ℂ)‖ = 2 * Real.pi * |(l : ℝ)| := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_nonneg]
    rw [norm_smul, norm_pow, hphase] at hNorm'
    have hp : 0 < (1 + |(l : ℝ)|) ^ (10 : ℕ) := by positivity
    rw [modulusModeDecay, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale _) (norm_nonneg _)).trans hNorm'

theorem modulusFourierCoeff_le {F : ℝ → ℂ} {U : ℝ}
    (hF : ContDiff ℝ ∞ F)
    (h : ∀ j ≤ (10 : ℕ), ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j (rescaledModulusWeight F) v‖ ≤ U) (l : ℤ) :
    ‖modulusFourierCoeff F l‖ ≤ U * modulusModeDecay l :=
  smoothUnitInterval_decay (rescaledModulusWeight_smooth hF) (rescaledModulusWeight_support F) h l

private theorem periodic_eq_modulusPhase (v : ℝ) (l : ℤ) :
    fourier l (v : UnitAddCircle) = modulusPhase ((l : ℝ) * v) := by
  rw [fourier_coe_apply]
  unfold modulusPhase
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]

/-- Absolute convergence of the period-four expansion throughout the
support of the modulus bump. -/
theorem modulusFourier_hasSum {F : ℝ → ℂ} {u U : ℝ} (hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2))
    (hF : ContDiff ℝ ∞ F)
    (h : ∀ j ≤ (10 : ℕ), ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j (rescaledModulusWeight F) v‖ ≤ U) :
    HasSum (fun l : ℤ => modulusFourierCoeff F l * modulusPhase (((l : ℝ) / 4) * u)) (F u) := by
  let v := u / 4
  let f := rescaledModulusWeight F
  have hv : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [v]; linarith [hu.1], by dsimp [v]; linarith [hu.2]⟩
  have hS : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc
    (fun _ ht => notMem_support.mp (fun hs => ht (rescaledModulusWeight_support F hs)))
  let G : 𝓢(ℝ, ℂ) := hS.toSchwartzMap (rescaledModulusWeight_smooth hF)
  have hval (l : ℤ) (hl : l ≠ 0) : G (v + (l : ℝ)) = 0 := by
    change f (v + (l : ℝ)) = 0
    apply notMem_support.mp
    intro hh
    have hs := rescaledModulusWeight_support F hh
    rcases (show l ≤ -1 ∨ 1 ≤ l by omega) with hl | hl
    · have hlR : (l : ℝ) ≤ -1 := by exact_mod_cast hl
      linarith [hs.1, hv.2]
    · have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith [hs.2, hv.1]
  have hP := G.tsum_eq_tsum_fourier v
  rw [tsum_eq_single 0 hval] at hP
  simp only [Int.cast_zero, add_zero, periodic_eq_modulusPhase] at hP
  have ht : ∀ l : ℤ, (𝓕 G : 𝓢(ℝ, ℂ)) (l : ℝ) = modulusFourierCoeff F l := fun _ => rfl
  simp only [ht, show ∀ l : ℤ, (l : ℝ) * v = ((l : ℝ) / 4) * u from fun l => by dsimp [v]; ring] at hP
  have hval₀ : G v = F u := by
    change (coefficientCutoff (4 * v) : ℂ) * F (4 * v) = _
    rw [show 4 * v = u by dsimp [v]; ring, coefficientCutoff_one hu, Complex.ofReal_one, one_mul]
  rw [hval₀] at hP
  refine ((summable_modulusModeDecay.mul_left U).of_norm_bounded (fun l => ?_)).hasSum_iff.mpr hP.symm
  rw [norm_mul, modulusPhase_norm, mul_one]
  exact modulusFourierCoeff_le hF h l

end

end Goldbach.DS7
