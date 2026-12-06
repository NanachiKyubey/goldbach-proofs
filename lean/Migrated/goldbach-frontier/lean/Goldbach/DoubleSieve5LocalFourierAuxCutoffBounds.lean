import Goldbach.DoubleSieve5LocalFourierAuxCutoff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integrated Fourier estimates for the logarithmic interval cutoff. -/

namespace Goldbach.DoubleSieve5LocalFourier

open MeasureTheory Set
open scoped FourierTransform Interval SchwartzMap

noncomputable section

/-- The Fourier mass above height R is bounded by any inverse power of σR. -/
theorem logIntervalCutoff_integral_tail (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ σ a b R : ℝ, ∀ hσ : 0 < σ, a ≤ b → 0 < R →
      (∫ ξ in (Icc (-R) R)ᶜ, ‖𝓕 (logIntervalCutoff σ a b hσ : ℝ → ℂ) ξ‖) ≤
        C / (σ * R) ^ k := by
  obtain ⟨C, hC, h⟩ := logIntervalCutoff_fourier_tail k
  refine ⟨2 * C, by positivity, fun σ a b R hσ hab hR => ?_⟩
  let F : 𝓢(ℝ, ℂ) := 𝓕 (logIntervalCutoff σ a b hσ)
  let f (ξ : ℝ) := ‖F ξ‖
  have hi : Integrable f := F.integrable.norm
  have hi' : Integrable (fun u => f (-u)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
  have hp : -(k + 1 : ℝ) < -1 := by exact_mod_cast (show -((k : ℤ) + 1) < -1 by omega)
  let g (u : ℝ) := (C / σ ^ k) * u ^ (-(k + 1 : ℝ))
  have hgi : IntegrableOn g (Ioi R) := (integrableOn_Ioi_rpow_of_lt hp hR).const_mul _
  have hpos (u : ℝ) (hu : u ∈ Ioi R) : f u ≤ g u ∧ f (-u) ≤ g u := by
    have hu' : 0 < u := hR.trans hu
    have h₁ := h σ a b u hσ hab hu'.ne'
    have h₂ := h σ a b (-u) hσ hab (neg_ne_zero.mpr hu'.ne')
    have hEq : C / (σ ^ k * u ^ (k + 1)) = g u := by
      dsimp only [g]
      rw [Real.rpow_neg hu'.le, show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast, div_mul_eq_div_div, div_eq_mul_inv (C / σ ^ k)]
    simpa only [f, F, SchwartzMap.fourier_coe, abs_neg, abs_of_pos hu', hEq] using And.intro h₁ h₂
  have hgr : (∫ u in Ioi R, g u) ≤ C / (σ * R) ^ k := by
    dsimp only [g]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hR,
      show -(k + 1 : ℝ) + 1 = -(k : ℝ) by ring, Real.rpow_neg hR.le, Real.rpow_natCast,
      neg_div_neg_eq, mul_pow]
    have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    calc
      _ ≤ C / σ ^ k * (R ^ k)⁻¹ := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hkR) (by positivity)
      _ = _ := by ring
  have hplus : (∫ u in Ioi R, f u) ≤ C / (σ * R) ^ k :=
    (setIntegral_mono_on hi.integrableOn hgi measurableSet_Ioi (fun u hu => (hpos u hu).1)).trans hgr
  have hminus : (∫ u in Iio (-R), f u) ≤ C / (σ * R) ^ k := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    exact (setIntegral_mono_on hi'.integrableOn hgi measurableSet_Ioi
      (fun u hu => (hpos u hu).2)).trans hgr
  change (∫ u in (Icc (-R) R)ᶜ, f u) ≤ _
  have hset : (Icc (-R) R)ᶜ = Iio (-R) ∪ Ioi R := by
    ext u
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  rw [hset, setIntegral_union (by
    apply Set.disjoint_left.mpr
    exact fun x hx hy => (not_lt_of_ge (by linarith [mem_Ioi.mp hy] : -R ≤ x)) (mem_Iio.mp hx))
    measurableSet_Ioi hi.integrableOn hi.integrableOn]
  exact (add_le_add hminus hplus).trans_eq (by ring)

/-- The Fourier L¹ mass has the expected logarithmic growth at small smoothing radius. -/
theorem logIntervalCutoff_integral_norm : ∃ C : ℝ, 0 ≤ C ∧
    ∀ σ a b : ℝ, ∀ hσ : 0 < σ, σ ≤ 1 → a ≤ b →
      (∫ ξ, ‖𝓕 (logIntervalCutoff σ a b hσ : ℝ → ℂ) ξ‖) ≤
        2 * (b - a) + 2 * Real.log σ⁻¹ + C := by
  obtain ⟨C, hC, htail⟩ := logIntervalCutoff_integral_tail 1 (by decide)
  refine ⟨C, hC, fun σ a b hσ hσ₁ hab => ?_⟩
  let R := σ⁻¹
  have hR₁ : 1 ≤ R := by
    exact (one_le_inv₀ hσ).mpr hσ₁
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  let F : 𝓢(ℝ, ℂ) := 𝓕 (logIntervalCutoff σ a b hσ)
  let f (ξ : ℝ) := ‖F ξ‖
  have hi : Integrable f := F.integrable.norm
  have hb (t : ℝ) : f t ≤ b - a ∧ (t ≠ 0 → f t ≤ 1 / |t|) := logIntervalCutoff_fourier_le σ a b t hσ hab
  have h₁ : (∫ u in (-1 : ℝ)..1, f u) ≤ 2 * (b - a) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    calc
      _ ≤ ∫ _u : ℝ in Ioc (-1 : ℝ) 1, b - a := by
        apply setIntegral_mono_on hi.integrableOn _ measurableSet_Ioc fun t _ => (hb t).1
        exact integrableOn_const (hs := (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      _ = _ := by rw [setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ioc,
                      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring
  have h₂ : (∫ u in (1 : ℝ)..R, f u) ≤ Real.log R := by
    have hc : ContinuousOn (fun u : ℝ => u⁻¹) (Icc 1 R) :=
      continuousOn_id.inv₀ (fun u hu => (zero_lt_one.trans_le hu.1).ne')
    calc
      _ ≤ ∫ u in (1 : ℝ)..R, u⁻¹ := by
        rw [intervalIntegral.integral_of_le hR₁, intervalIntegral.integral_of_le hR₁]
        apply setIntegral_mono_on hi.integrableOn
          ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self) measurableSet_Ioc
        intro u hu
        have hup : 0 < u := zero_lt_one.trans hu.1
        simpa only [abs_of_pos hup, one_div] using (hb u).2 hup.ne'
      _ = _ := by rw [integral_inv_of_pos one_pos hR, div_one]
  have h₃ : (∫ u in -R..(-1 : ℝ), f u) ≤ Real.log R := by
    have hR' : -R ≤ -1 := neg_le_neg hR₁
    have hc : ContinuousOn (fun u : ℝ => -u⁻¹) (Icc (-R) (-1)) :=
      (continuousOn_id.inv₀ (fun u hu => (hu.2.trans_lt (by norm_num)).ne)).neg
    calc
      _ ≤ ∫ u in -R..(-1 : ℝ), -u⁻¹ := by
        rw [intervalIntegral.integral_of_le hR', intervalIntegral.integral_of_le hR']
        apply setIntegral_mono_on hi.integrableOn
          ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self) measurableSet_Ioc
        intro u hu
        have hu' : u < 0 := hu.2.trans_lt (by norm_num)
        simpa only [abs_of_neg hu', one_div, inv_neg] using (hb u).2 hu'.ne
      _ = _ := by
        rw [intervalIntegral.integral_neg, integral_inv_of_neg (neg_neg_of_pos hR) (by norm_num),
          neg_div_neg_eq, one_div, Real.log_inv, neg_neg]
  have hmid : (∫ u in Icc (-R) R, f u) ≤ 2 * (b - a) + 2 * Real.log R := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a := -R) (b := 1))
        (hi.intervalIntegrable (a := 1) (b := R)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a := -R) (b := -1))
        (hi.intervalIntegrable (a := -1) (b := 1))]
    linarith
  have htail' : (∫ u in (Icc (-R) R)ᶜ, f u) ≤ C := by
    simpa only [f, F, SchwartzMap.fourier_coe, R, pow_one, mul_inv_cancel₀ hσ.ne', div_one] using
      htail σ a b R hσ hab hR
  change ∫ u, f u ≤ _
  rw [← integral_add_compl measurableSet_Icc hi]
  exact (add_le_add hmid htail').trans_eq (by rfl)

end

end Goldbach.DoubleSieve5LocalFourier
