import Goldbach.DoubleSieve5LocalFourierAuxEnergy
import Goldbach.DoubleSieve5LocalFourierAuxMeasure
import Goldbach.DoubleSieve5LocalFourierAuxMellin
import Goldbach.DoubleSieve5LocalFourierAuxProduct
import Goldbach.SieveRangePiecesAuxBasic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Local additive energy from bounded Mellin frequencies, as in X1B (2.2). -/

namespace Goldbach

open MeasureTheory Set Filter DS5Plan
open scoped ContDiff FourierTransform SchwartzMap Topology

noncomputable section

namespace DoubleSieve5LocalFourier

private theorem norm_additive_integral_le (μ : Measure ℝ) (g : ℝ → ℂ) (β : ℝ) :
    ‖∫ y, g y * e (β * y) ∂μ‖ ≤ ∫ y, ‖g y‖ ∂μ := by
  simpa only [norm_mul, ModelMajor.norm_e, mul_one] using
    (norm_integral_le_integral_norm (μ := μ) fun y => g y * e (β * y))

private theorem continuous_additive_integral {μ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g μ) :
    Continuous (fun β => ∫ y, g y * e (β * y) ∂μ) := by
  refine continuous_of_dominated (bound := fun y => ‖g y‖) ?_ ?_ hg.norm ?_
  · intro β
    exact hg.aestronglyMeasurable.mul (contDiff_e.continuous.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  · intro β
    filter_upwards with y
    simp [ModelMajor.norm_e]
  · filter_upwards with y
    exact continuous_const.mul (contDiff_e.continuous.comp (continuous_id.mul continuous_const))

private theorem int_const_arc {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) :
    (∫ _ : ℝ in Icc (-Δ) Δ, c) = (2 * Δ) * c := by
  rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul]
  ring

private theorem integral_arc_le_const {f : ℝ → ℝ} {Δ c : ℝ} (hΔ : 0 < Δ)
    (hf : IntegrableOn f (Icc (-Δ) Δ)) (h : ∀ β ∈ Icc (-Δ) Δ, f β ≤ c) :
    (∫ β in Icc (-Δ) Δ, f β) ≤ (2 * Δ) * c := by
  let : IsFiniteMeasure (volume.restrict (Icc (-Δ) Δ)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  rw [← int_const_arc hΔ c]
  exact integral_mono_ae hf (integrable_const c) ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall h))

private def tailWeight (t : ℝ) : ℝ :=
  (Ioi (1 : ℝ)).indicator (fun u => (u⁻¹) ^ 2) t +
    (Ioi (1 : ℝ)).indicator (fun u => (u⁻¹) ^ 2) (-t)

private theorem tailWeight_integrable : Integrable tailWeight := by
  have h : IntegrableOn (fun u : ℝ => u ^ (-(2 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have h₁ : Integrable ((Ioi (1 : ℝ)).indicator (fun u : ℝ => (u⁻¹) ^ 2)) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    change t ^ (-(2 : ℝ)) = t⁻¹ ^ 2
    rw [Real.rpow_neg (by linarith [mem_Ioi.mp ht]), Real.rpow_two, inv_pow]
  exact h₁.add ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable h₁)

private theorem tailWeight_nonneg (t : ℝ) : 0 ≤ tailWeight t := by
  unfold tailWeight
  apply add_nonneg <;> exact indicator_nonneg (fun _ _ => sq_nonneg _) _

private theorem tailWeight_eq {t : ℝ} (ht : 1 < |t|) : tailWeight t = (|t|⁻¹) ^ 2 := by
  by_cases h : 0 ≤ t
  · rw [abs_of_nonneg h] at ht ⊢
    simp [tailWeight, show t ∈ Ioi (1 : ℝ) from ht, show -t ∉ Ioi (1 : ℝ) by simp; linarith]
  · rw [abs_of_neg (lt_of_not_ge h)] at ht ⊢
    simp [tailWeight, show -t ∈ Ioi (1 : ℝ) from ht, show t ∉ Ioi (1 : ℝ) by simp; linarith]

theorem integral_schwartz_test {ν : Measure ℝ} [SFinite ν] {G : ℝ → ℂ} (hG : Integrable G ν)
    (f : 𝓢(ℝ, ℂ)) :
    (∫ z, G z * f z ∂ν) = ∫ t, (∫ z, G z * e (t * z) ∂ν) * 𝓕 f t := by
  let K := fun z t => G z * (𝓕 f t) * e (t * z)
  have hc : Continuous (fun p : ℝ × ℝ => e (p.2 * p.1)) :=
    contDiff_e.continuous.comp (by fun_prop)
  have hK : Integrable (Function.uncurry K) (ν.prod volume) :=
    (hG.mul_prod (𝓕 f).integrable).mul_bdd hc.aestronglyMeasurable
      (.of_forall fun _ => (ModelMajor.norm_e _).le)
  have hf (z : ℝ) : f z = ∫ t, 𝓕 f t * e (t * z) := by
    have H := congrArg (fun f : 𝓢(ℝ, ℂ) => f z)
      (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) f)
    simpa only [SchwartzMap.fourierInv_coe, fourierInv_e, mul_comm z] using H.symm
  calc
    _ = ∫ z, (∫ t, K z t) ∂ν := by
      apply integral_congr_ae
      filter_upwards with z
      rw [hf z, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun t => by simp only [K, mul_assoc])
    _ = ∫ t, (∫ z, K z t ∂ν) := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun z => by
        change G z * 𝓕 f t * e (t * z) = G z * e (t * z) * 𝓕 f t
        rw [mul_right_comm])

/-- Multiplication by a smooth logarithmic cutoff uses the available Mellin height plus
the Fourier `L¹` tail of the cutoff. -/
theorem cutoff_mellin_le {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℂ} (hg : Integrable g μ)
    (ψ : 𝓢(ℝ, ℂ)) {t H U V : ℝ} (ht : |t| + U ≤ H)
    (hM : ∀ r : ℝ, |r| ≤ H → ‖∫ z, g z * e (r * z) ∂μ‖ ≤ V) :
    ‖∫ z, (g z * e (t * z)) * ψ z ∂μ‖ ≤
      V * (∫ u in Icc (-U) U, ‖𝓕 ψ u‖) +
        (∫ z, ‖g z‖ ∂μ) * (∫ u in (Icc (-U) U)ᶜ, ‖𝓕 ψ u‖) := by
  have hgc : Continuous (fun z => e (t * z)) := contDiff_e.continuous.comp (continuous_const.mul continuous_id)
  have hgi : Integrable (fun z => g z * e (t * z)) μ := hg.mul_bdd hgc.aestronglyMeasurable
    (.of_forall fun _ => (ModelMajor.norm_e _).le)
  let F (u : ℝ) := ∫ z, g z * e ((t + u) * z) ∂μ
  have hF (u : ℝ) : (∫ z, g z * e (t * z) * e (u * z) ∂μ) = F u := by
    apply integral_congr_ae
    filter_upwards with z
    rw [add_mul, ModelMajor.e_add, mul_assoc]
  have hFm : Continuous F := (continuous_additive_integral hg).comp (continuous_const.add continuous_id)
  have hFv (u : ℝ) : ‖F u‖ ≤ ∫ z, ‖g z‖ ∂μ := norm_additive_integral_le μ g _
  have hi : Integrable (fun u => F u * 𝓕 ψ u) :=
    (𝓕 ψ).integrable.bdd_mul hFm.aestronglyMeasurable (.of_forall hFv)
  rw [integral_schwartz_test hgi ψ]
  simp_rw [hF]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add_compl (s := Icc (-U) U) measurableSet_Icc hi.norm, ← integral_const_mul,
    ← integral_const_mul]
  apply add_le_add
  · apply integral_mono_ae hi.norm.integrableOn ((𝓕 ψ).integrable.norm.const_mul _).integrableOn
    refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun u hu => ?_)
    have hh : |t + u| ≤ H := (abs_add_le t u).trans ((add_le_add_right (abs_le.mpr hu) _).trans ht)
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hM _ hh) (norm_nonneg _))
  · apply integral_mono_ae hi.norm.integrableOn ((𝓕 ψ).integrable.norm.const_mul _).integrableOn
    exact Filter.Eventually.of_forall fun u =>
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hFv u) (norm_nonneg _))

private theorem approximate_log_test {ν : Measure ℝ} [SFinite ν] {G : ℝ → ℂ} (hG : Integrable G ν)
    {M : ℝ → ℂ} (hM : ContDiff ℝ ∞ M) (hfun : ∀ t, M t = ∫ z, G z * e (t * z) ∂ν)
    {D C H : ℝ} (hC : 0 ≤ C) (hH : 0 < H) (hH₁ : 1 ≤ H) (k : ℕ) (w : ℝ)
    (hDw : D * |w| ≤ H)
    (hdecay : ∀ t : ℝ, t ≠ 0 → D * |w| ≤ |t| → ‖𝓕 (logTest w) t‖ ≤ C * (|t|⁻¹) ^ (k + 2)) :
    ‖(∫ z, G z * logTest w z ∂ν) - ∫ z, 𝓕 (lowFrequency hM hH) z * logTest w z‖ ≤
      C * (∫ z, ‖G z‖ ∂ν) * (H⁻¹) ^ k * (∫ t, tailWeight t) := by
  let T := ∫ z, ‖G z‖ ∂ν
  have hT : 0 ≤ T := integral_nonneg fun _ => norm_nonneg _
  have hMbound (t : ℝ) : ‖M t‖ ≤ T := by
    rw [hfun]
    simpa only [norm_mul, ModelMajor.norm_e, mul_one] using
      (norm_integral_le_integral_norm (μ := ν) fun z => G z * e (t * z))
  let F := 𝓕 (logTest w)
  let m := lowFrequency hM hH
  have hMF : Integrable (fun t => M t * F t) :=
    F.integrable.bdd_mul hM.continuous.aestronglyMeasurable (.of_forall hMbound)
  have hLF : Integrable (fun t => m t * F t) :=
    F.integrable.bdd_mul m.continuous.aestronglyMeasurable (.of_forall fun t => by
      rw [show m t = _ from lowFrequency_apply hM hH t, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (frequencyCutoff_nonneg H t)]
      simpa using mul_le_mul (frequencyCutoff_le_one H t) (hMbound t) (norm_nonneg _) zero_le_one)
  rw [integral_schwartz_test hG (logTest w), SchwartzMap.integral_fourier_mul_eq]
  simp_rw [← hfun]
  change ‖(∫ t, M t * F t) - (∫ t, m t * F t)‖ ≤ _
  rw [← integral_sub hMF hLF, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hMF.sub hLF).norm
    (tailWeight_integrable.const_mul _) ?_)
  intro t
  change ‖M t * F t - m t * F t‖ ≤ _
  have hx : M t * F t - m t * F t = ((1 - frequencyCutoff H t : ℝ) : ℂ) * (M t * F t) := by
    simp only [m, lowFrequency_apply, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hx, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (frequencyCutoff_le_one H t))]
  by_cases ht : |t| ≤ H
  · simp [frequencyCutoff_one hH ht]
    exact mul_nonneg (by positivity) (tailWeight_nonneg _)
  · have htH : H < |t| := lt_of_not_ge ht
    have ht₁ : 1 < |t| := hH₁.trans_lt htH
    have htpos : 0 < |t| := zero_lt_one.trans ht₁
    have hinv : (|t|⁻¹) ^ k ≤ (H⁻¹) ^ k :=
      pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ htpos hH).mpr htH.le) _
    have hd := hdecay t (abs_pos.mp htpos) (hDw.trans htH.le)
    calc
      _ ≤ 1 * (‖M t‖ * ‖F t‖) := mul_le_mul_of_nonneg_right
        (sub_le_self _ (frequencyCutoff_nonneg H t)) (by positivity)
      _ ≤ 1 * (T * (C * (|t|⁻¹) ^ (k + 2))) := by
        gcongr
        exact hMbound t
      _ ≤ _ := by
        change _ ≤ (C * T * (H⁻¹) ^ k) * tailWeight t
        rw [tailWeight_eq ht₁, pow_add, one_mul]
        calc
          _ = C * T * (|t|⁻¹) ^ k * (|t|⁻¹) ^ 2 := by ring
          _ ≤ _ := by gcongr

private theorem bounded_low_frequency {M : ℝ → ℂ} (hM : ContDiff ℝ ∞ M) {H V : ℝ}
    (hH : 0 < H) (h : ∀ t, |t| ≤ 2 * H → ‖M t‖ ≤ V) :
    (∫ t, ‖lowFrequency hM hH t‖) ≤ (4 * H) * V ∧
      (∫ t, ‖lowFrequency hM hH t‖ ^ 2) ≤ (4 * H) * V ^ 2 := by
  let m := lowFrequency hM hH
  have hz (t : ℝ) (ht : t ∉ Icc (-(2 * H)) (2 * H)) : m t = 0 := by
    have ht' : 2 * H ≤ |t| := by
      by_contra! hh
      exact ht (abs_le.mp hh.le)
    simp [m, frequencyCutoff_zero hH ht']
  have hb (t : ℝ) (ht : t ∈ Icc (-(2 * H)) (2 * H)) : ‖m t‖ ≤ V := by
    change ‖lowFrequency hM hH t‖ ≤ V
    rw [lowFrequency_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (frequencyCutoff_nonneg H t)]
    simpa using mul_le_mul (frequencyCutoff_le_one H t) (h t (abs_le.mpr ht)) (norm_nonneg _) zero_le_one
  have hlen : 2 * (2 * H) = 4 * H := by ring
  change (∫ t, ‖m t‖) ≤ _ ∧ (∫ t, ‖m t‖ ^ 2) ≤ _
  constructor
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-(2 * H)) (2 * H))
      (fun t ht => by simp [hz t ht]), ← hlen]
    exact integral_arc_le_const (by positivity) m.integrable.norm.integrableOn hb
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-(2 * H)) (2 * H))
      (fun t ht => by simp [hz t ht]), ← hlen]
    exact integral_arc_le_const (by positivity) (square_integrable m).integrableOn
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hb t ht) _)

private theorem local_energy_of_approximation {F J : ℝ → ℂ} {Δ V E : ℝ} (hΔ : 0 < Δ)
    (hF : IntegrableOn (fun β => ‖F β‖ ^ 2) (Icc (-Δ) Δ))
    (hJ : IntegrableOn (fun β => ‖J β‖ ^ 2) (Icc (-Δ) Δ))
    (happrox : ∀ β ∈ Icc (-Δ) Δ, ‖F β - J β‖ ≤ E * V) :
    (∫ β in Icc (-Δ) Δ, ‖F β‖ ^ 2) ≤
      2 * (∫ β in Icc (-Δ) Δ, ‖J β‖ ^ 2) + 4 * Δ * (E * V) ^ 2 := by
  let : IsFiniteMeasure (volume.restrict (Icc (-Δ) Δ)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hc : Integrable (fun _ : ℝ => 2 * (E * V) ^ 2) (volume.restrict (Icc (-Δ) Δ)) :=
    integrable_const _
  have h : (∫ β in Icc (-Δ) Δ, ‖F β‖ ^ 2) ≤
      ∫ β in Icc (-Δ) Δ, (2 * ‖J β‖ ^ 2 + 2 * (E * V) ^ 2) := by
    apply integral_mono_ae hF ((hJ.const_mul 2).add hc)
    refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun β hβ => ?_)
    have hh : ‖F β‖ ≤ ‖J β‖ + E * V := calc
      ‖F β‖ = ‖J β + (F β - J β)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖J β‖ + ‖F β - J β‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (happrox β hβ) _
    have hp := pow_le_pow_left₀ (norm_nonneg _) hh 2
    change ‖F β‖ ^ 2 ≤ 2 * ‖J β‖ ^ 2 + 2 * (E * V) ^ 2
    nlinarith [sq_nonneg (‖J β‖ - E * V)]
  rw [integral_add (hJ.const_mul 2) hc, integral_const_mul, int_const_arc hΔ] at h
  convert h using 1
  ring

end DoubleSieve5LocalFourier

open DoubleSieve5LocalFourier

set_option maxHeartbeats 1800000 in
/-- The local Fourier lemma for complex densities, with no non-atomicity assumption. -/
theorem ds5_local_fourier : DS5Plan.localFourier := by
  intro A ε hA hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ ≤ 1 / 2 := min_le_right ..
  have hδε : 2 * δ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
  obtain ⟨k, hk₀⟩ := exists_nat_gt (2 * A / δ)
  have hk : 2 * A ≤ δ * k := by
    rw [mul_comm δ]
    exact ((div_lt_iff₀ hδ).mp hk₀).le
  obtain ⟨D, hD, hdecay⟩ := test_fourier_decay logCutoff_smooth logCutoff_support
  obtain ⟨C₀, hC₀, hdecay⟩ := hdecay (k + 2)
  let Lψ : ℝ := ∫ z, ‖logCutoff z‖
  have hLψ : 0 ≤ Lψ := integral_nonneg fun _ => norm_nonneg _
  let E₀ : ℝ := C₀ * ∫ t, tailWeight t
  have hE₀ : 0 ≤ E₀ := mul_nonneg hC₀ (integral_nonneg tailWeight_nonneg)
  let Z : ℝ := max 3 ((4 * Real.pi * D) ^ 2)
  have hZ : 0 < Z := (by norm_num : (0 : ℝ) < 3).trans_le (le_max_left ..)
  let Csmall := 32 * D ^ 2 * Lψ ^ 2
  let Cbig := 256 * D
  let Cearly := 2 * (Z ^ (2 * A)) ^ 2
  let C := 1 + Cearly + 2 * (Csmall + Cbig) + 4 * E₀ ^ 2
  have hCsmall : 0 ≤ Csmall := by dsimp [Csmall]; positivity
  have hCbig : 0 ≤ Cbig := by dsimp [Cbig]; positivity
  have hCearly : 0 ≤ Cearly := by dsimp [Cearly]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro X μ g V₀ Δ hX hg hs hvar hV hΔ hΔ₁ hmellin
  let N := x X
  have hN : 1 ≤ N := by change 1 ≤ (X : ℝ); exact_mod_cast (show 1 ≤ X by omega)
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hV₀ : 0 ≤ V₀ := (Real.rpow_nonneg hNp.le _).trans hV
  have hNε : 1 ≤ N ^ ε := Real.one_le_rpow hN hε.le
  let F (β : ℝ) : ℂ := ∫ y, g y * e (β * y) ∂μ
  have hF : IntegrableOn (fun β => ‖F β‖ ^ 2) (Icc (-Δ) Δ) :=
    ((continuous_additive_integral hg).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  change (∫ β in Icc (-Δ) Δ, ‖F β‖ ^ 2) ≤ C * V₀ ^ 2 * N ^ ε * Δ
  by_cases hNZ : N < Z
  · have hNV : N ^ A ≤ Z ^ (2 * A) * V₀ := calc
      _ = N ^ (2 * A) * N ^ (-A) := by rw [← Real.rpow_add hNp]; congr 1; ring
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hNp.le hNZ.le (by positivity)) hV
        (Real.rpow_nonneg hNp.le _) (Real.rpow_nonneg hZ.le _)
    calc
      _ ≤ (2 * Δ) * (Z ^ (2 * A) * V₀) ^ 2 := integral_arc_le_const hΔ hF fun β _ =>
        pow_le_pow_left₀ (norm_nonneg _) (((norm_additive_integral_le μ g β).trans hvar).trans hNV) _
      _ = Cearly * V₀ ^ 2 * Δ := by dsimp [Cearly]; ring
      _ ≤ _ := by
        have hC : Cearly ≤ C := by dsimp [C]; linarith [sq_nonneg E₀]
        calc
          _ = Cearly * V₀ ^ 2 * 1 * Δ := by rw [mul_one]
          _ ≤ _ := by gcongr
  have hZN : Z ≤ N := le_of_not_gt hNZ
  let H := D * max 1 (N * Δ) * N ^ δ
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hmax : 1 ≤ max 1 (N * Δ) := le_max_left ..
  have hNpδ : 1 ≤ N ^ δ := Real.one_le_rpow hN hδ.le
  have hHlo : N ^ δ ≤ H := by
    dsimp [H]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hD hmax)
  have hH₁ : 1 ≤ H := hNpδ.trans hHlo
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  have hheight : 4 * Real.pi * H ≤ N ^ (2 : ℕ) := by
    have hmaxN : max 1 (N * Δ) ≤ N := max_le hN (mul_le_of_le_one_right hNp.le hΔ₁)
    have hNsqrt : N ^ δ ≤ Real.sqrt N := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN hδ₁
    have hDsq : (4 * Real.pi * D) ^ 2 ≤ N := (le_max_right _ _).trans hZN
    have hDP : 4 * Real.pi * D ≤ Real.sqrt N := by
      simpa [Real.sqrt_sq (by positivity : 0 ≤ 4 * Real.pi * D)] using Real.sqrt_le_sqrt hDsq
    calc
      _ ≤ 4 * Real.pi * (D * N * Real.sqrt N) := by dsimp [H]; gcongr
      _ = N * ((4 * Real.pi * D) * Real.sqrt N) := by ring
      _ ≤ N * (Real.sqrt N * Real.sqrt N) := by gcongr
      _ = N ^ (2 : ℕ) := by rw [Real.mul_self_sqrt hNp.le, pow_two]
  obtain ⟨ν, G, hν, hGm, hG, hgs, hGvar, htransfer⟩ := finite_log_measure hNp hg hs
  let : IsFiniteMeasure ν := hν
  let M (t : ℝ) : ℂ := ∫ z, G z * e (t * z) ∂ν
  have hM : ContDiff ℝ ∞ M := measure_fourier_smooth hG hgs
  have hMl (t : ℝ) : M t = ∫ y, g y * mellin (y / N) (2 * Real.pi * t) ∂μ := by
    rw [show M t = _ from htransfer (fun z => e (t * z))
      (contDiff_e.continuous.comp (continuous_const.mul continuous_id)).measurable]
    apply integral_congr_ae
    filter_upwards with y
    unfold DS5Plan.mellin
    congr 2
    field_simp [Real.pi_ne_zero]
  have hMb (t : ℝ) (ht : |t| ≤ 2 * H) : ‖M t‖ ≤ V₀ := by
    rw [hMl]
    apply hmellin
    rw [abs_mul (2 * Real.pi), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith [hheight]
  let m := lowFrequency hM hH
  let R : 𝓢(ℝ, ℂ) := 𝓕 m
  let J (β : ℝ) : ℂ := ∫ z, R z * logTest (N * β) z
  have hRfft := bounded_low_frequency hM hH hMb
  obtain ⟨hJint, hJfull⟩ := log_test_energy R hNp
  have hFs (β : ℝ) : F β = ∫ z, G z * logTest (N * β) z ∂ν := by
    have h₁ : (∫ z, G z * logTest (N * β) z ∂ν) = ∫ z, G z * e (N * β * Real.exp z) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hgs] with z hz
      rw [logTest_apply, logCutoff_one hz, one_mul]
    have hc : Continuous (fun z => e (N * β * Real.exp z)) :=
      contDiff_e.continuous.comp (continuous_const.mul Real.continuous_exp)
    rw [h₁, htransfer (fun z => e (N * β * Real.exp z)) hc.measurable]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ y ∂μ, y ∈ Icc (N / 16) (4 * N) from ae_iff.mpr hs] with y hy
    rw [Real.exp_log (div_pos ((by positivity : 0 < N / 16).trans_le hy.1) hNp)]
    congr 2
    field_simp
  have hHE : N ^ A * (H⁻¹) ^ k ≤ N ^ (-A) := by
    have hkH : N ^ (2 * A) ≤ H ^ k := calc
      _ ≤ N ^ (δ * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN hk
      _ = (N ^ δ) ^ k := Real.rpow_mul_natCast hNp.le δ k
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hHlo _
    calc
      _ = N ^ A * (H ^ k)⁻¹ := by rw [inv_pow]
      _ ≤ N ^ A * (N ^ (2 * A))⁻¹ := mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (by positivity) (by positivity)).mpr hkH) (by positivity)
      _ = _ := by rw [← Real.rpow_neg hNp.le, ← Real.rpow_add hNp]; congr 1; ring
  have happrox (β : ℝ) (hβ : β ∈ Icc (-Δ) Δ) : ‖F β - J β‖ ≤ E₀ * V₀ := by
    have hDw : D * |N * β| ≤ H := calc
      _ = D * (N * |β|) := by rw [abs_mul, abs_of_pos hNp]
      _ ≤ D * (N * Δ) := by gcongr; exact abs_le.mpr hβ
      _ ≤ D * max 1 (N * Δ) := by gcongr; exact le_max_right ..
      _ ≤ H := le_mul_of_one_le_right (by positivity) hNpδ
    rw [hFs]
    have htest (t : ℝ) (ht : t ≠ 0) (hdt : D * |N * β| ≤ |t|) :
        ‖𝓕 (logTest (N * β)) t‖ ≤ C₀ * (|t|⁻¹) ^ (k + 2) := by
      rw [SchwartzMap.fourier_coe]
      exact hdecay (N * β) t ht hdt
    calc
      _ ≤ C₀ * (∫ z, ‖G z‖ ∂ν) * (H⁻¹) ^ k * (∫ t, tailWeight t) :=
        approximate_log_test hG hM (fun _ => rfl) hC₀ hH hH₁ k (N * β) hDw htest
      _ = E₀ * ((∫ z, ‖G z‖ ∂ν) * (H⁻¹) ^ k) := by dsimp [E₀]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hE₀
        exact ((mul_le_mul_of_nonneg_right (hGvar.trans hvar) (by positivity)).trans hHE).trans hV
  have hJarc : (∫ β in Icc (-Δ) Δ, ‖J β‖ ^ 2) ≤ (Csmall + Cbig) * V₀ ^ 2 * N ^ ε * Δ := by
    by_cases ha : N * Δ ≤ 1
    · have hRb (z : ℝ) : ‖R z‖ ≤ (4 * H) * V₀ := by
        have h := m.norm_fourier_apply_le_toLp_one z
        rw [SchwartzMap.norm_toLp_one] at h
        exact h.trans hRfft.1
      have hJb (β : ℝ) : ‖J β‖ ≤ ((4 * H) * V₀) * Lψ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        change (∫ z, ‖R z * logTest (N * β) z‖) ≤ _
        simp only [logTest_apply, norm_mul, ModelMajor.norm_e, mul_one]
        rw [← integral_const_mul]
        have hc : Continuous (fun z => ‖R z‖ * ‖logCutoff z‖) :=
          R.continuous.norm.mul logCutoff_smooth.continuous.norm
        exact integral_mono (hc.integrable_of_hasCompactSupport logCutoff_support.norm.mul_left)
          ((logCutoff_smooth.continuous.integrable_of_hasCompactSupport logCutoff_support).norm.const_mul _)
          (fun z => mul_le_mul_of_nonneg_right (hRb z) (norm_nonneg _))
      have hHsmall : H = D * N ^ δ := by simp [H, max_eq_left ha]
      have hpow : (N ^ δ) ^ 2 ≤ N ^ ε := by
        rw [← Real.rpow_mul_natCast hNp.le δ 2]
        apply Real.rpow_le_rpow_of_exponent_le hN
        norm_num
        linarith
      calc
        _ ≤ (2 * Δ) * ((4 * H) * V₀ * Lψ) ^ 2 := integral_arc_le_const hΔ hJint.integrableOn
          fun β _ => pow_le_pow_left₀ (norm_nonneg _) (hJb β) _
        _ = Csmall * V₀ ^ 2 * (N ^ δ) ^ 2 * Δ := by rw [hHsmall]; dsimp [Csmall]; ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hCbig
    · have hHbig : H = D * (N * Δ) * N ^ δ := by simp [H, max_eq_right (le_of_not_ge ha)]
      have hpow : N ^ δ ≤ N ^ ε := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      have hRid : (∫ z, ‖R z‖ ^ 2) = ∫ z, ‖m z‖ ^ 2 := m.integral_norm_sq_fourier
      calc
        _ ≤ (∫ β, ‖J β‖ ^ 2) := setIntegral_le_integral hJint (.of_forall fun _ => sq_nonneg _)
        _ ≤ (64 / N) * ∫ z, ‖R z‖ ^ 2 := hJfull
        _ ≤ (64 / N) * ((4 * H) * V₀ ^ 2) := by rw [hRid]; gcongr; exact hRfft.2
        _ = Cbig * V₀ ^ 2 * N ^ δ * Δ := by rw [hHbig]; dsimp [Cbig]; field_simp; ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hCsmall
  calc
    _ ≤ 2 * (∫ β in Icc (-Δ) Δ, ‖J β‖ ^ 2) + 4 * Δ * (E₀ * V₀) ^ 2 :=
      local_energy_of_approximation hΔ hF hJint.integrableOn happrox
    _ ≤ 2 * ((Csmall + Cbig) * V₀ ^ 2 * N ^ ε * Δ) + (4 * E₀ ^ 2) * V₀ ^ 2 * N ^ ε * Δ := by
      apply add_le_add (mul_le_mul_of_nonneg_left hJarc (by norm_num))
      calc
        _ = (4 * E₀ ^ 2) * V₀ ^ 2 * 1 * Δ := by ring
        _ ≤ _ := by gcongr
    _ = (2 * (Csmall + Cbig) + 4 * E₀ ^ 2) * V₀ ^ 2 * N ^ ε * Δ := by ring
    _ ≤ _ := by
      have hC : 2 * (Csmall + Cbig) + 4 * E₀ ^ 2 ≤ C := by dsimp [C]; linarith
      gcongr

/-- The generic local estimate at the narrow Farey radius `1 / (q √X)`. -/
theorem ds5_local_fourier_arc (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q] (μ : Measure ℝ) (g : ℝ → ℂ) (V₀ : ℝ),
      3 ≤ X → Integrable g μ → μ (Icc (x X / 16) (4 * x X))ᶜ = 0 →
      (∫ y, ‖g y‖ ∂μ) ≤ x X ^ A → x X ^ (-A) ≤ V₀ →
      (∀ t : ℝ, |t| ≤ x X ^ (2 : ℕ) → ‖∫ y, g y * mellin (y / x X) t ∂μ‖ ≤ V₀) →
      let r := 1 / ((q : ℝ) * Real.sqrt (x X))
      (∫ β in Icc (-r) r, ‖∫ y, g y * e (β * y) ∂μ‖ ^ 2) ≤ C * V₀ ^ 2 * x X ^ ε * r := by
  obtain ⟨C, hC, h⟩ := ds5_local_fourier A ε hA hε
  refine ⟨C, hC, fun X q _ μ g V₀ hX hg hs hvar hV hM => ?_⟩
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have hN : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hR := one_le_mul_of_one_le_of_one_le hq (Real.one_le_sqrt.mpr hN)
  exact h X μ g V₀ _ hX hg hs hvar hV (by positivity)
    (by simpa using one_div_le_one_div_of_le zero_lt_one hR) hM

/-- The centered principal square on a chart, from the variation and joint Mellin estimates
for the product with both smooth densities subtracted. -/
theorem ds5_principal_centered_energy (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X q : ℕ) [NeZero q] (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ)
        (μ : Measure ℝ) (g : ℝ → ℂ) (Δ : ℝ),
        3 ≤ X → 0 < Δ → Δ ≤ 1 → 0 ≤ b.short →
        RepresentsCenteredPrincipal X q b d μ g → Integrable g μ →
        μ (Icc (x X / 16) (4 * x X))ᶜ = 0 → (∫ y, ‖g y‖ ∂μ) ≤ x X ^ A →
        let D := d.1 * d.2.1 * d.2.2
        let h := q / q.gcd D
        let W := (x X / D) * (b.short / d.1)
        let V := Real.sqrt W * x X ^ (ε / 4)
        x X ^ (-A) ≤ V →
        (∀ t : ℝ, |t| ≤ x X ^ (2 : ℕ) →
          ‖centeredPrincipal X q b d (fun y => mellin (y / x X) t)‖ ≤ V) →
        (q : ℝ) * (∫ β in Icc (-Δ) Δ, ‖principalError X q b d β‖ ^ 2) ≤
          C * q * Δ * W / (Nat.totient h : ℝ) ^ 2 * x X ^ ε := by
  obtain ⟨C, hC, hloc⟩ := ds5_local_fourier A (ε / 2) hA (by linarith)
  refine ⟨C, hC, ?_⟩
  intro X q _ b d μ g Δ hX hΔ hΔ₁ hshort hrep hg hs hvar
  dsimp only
  let D := d.1 * d.2.1 * d.2.2
  let h := q / q.gcd D
  let W := (x X / D) * (b.short / d.1)
  let V := Real.sqrt W * x X ^ (ε / 4)
  change x X ^ (-A) ≤ V → _
  intro hV hM
  have hM' (t : ℝ) (ht : |t| ≤ x X ^ (2 : ℕ)) : ‖∫ y, g y * mellin (y / x X) t ∂μ‖ ≤ V := by
    rw [← hrep _]
    · exact hM t ht
    · unfold DS5Plan.mellin
      exact contDiff_e.continuous.measurable.comp
        ((Real.measurable_log.comp (measurable_id.div_const _)).const_mul _ |>.div_const _)
    · intro y
      exact (ModelMajor.norm_e _).le
  have hA' := hloc X μ g V Δ hX hg hs hvar hV hΔ hΔ₁ hM'
  have hφ : 0 ≤ (Nat.totient h : ℝ) := Nat.cast_nonneg _
  have hμ : |srMu h| ≤ 1 := SieveRangePieces.abs_mu_le_one h
  have hcoeff : ‖((srMu h / (Nat.totient h : ℝ) : ℝ) : ℂ)‖ ≤ (Nat.totient h : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg hφ, ← one_div]
    exact div_le_div_of_nonneg_right hμ hφ
  have hfun (β : ℝ) : principalError X q b d β =
      ((srMu h / (Nat.totient h : ℝ) : ℝ) : ℂ) * ∫ y, g y * e (β * y) ∂μ := by
    have hc : Continuous (fun y => e (β * y)) := contDiff_e.continuous.comp (continuous_const.mul continuous_id)
    rw [principalError_test, hrep (fun y => e (β * y)) hc.measurable (fun _ => (ModelMajor.norm_e _).le)]
  have hNp : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hVpow : V ^ 2 * x X ^ (ε / 2) = W * x X ^ ε := by
    dsimp [V]
    rw [mul_pow, Real.sq_sqrt hW, ← Real.rpow_mul_natCast hNp.le, mul_assoc, ← Real.rpow_add hNp]
    congr 1
    norm_num
    ring
  change (q : ℝ) * (∫ β in Icc (-Δ) Δ, ‖principalError X q b d β‖ ^ 2) ≤
    C * q * Δ * W / (Nat.totient h : ℝ) ^ 2 * x X ^ ε
  simp_rw [hfun, norm_mul, mul_pow, integral_const_mul]
  calc
    _ ≤ (q : ℝ) * (((Nat.totient h : ℝ)⁻¹) ^ 2 * (C * V ^ 2 * x X ^ (ε / 2) * Δ)) := by
      gcongr
    _ = _ := by
      rw [show C * V ^ 2 * x X ^ (ε / 2) * Δ = C * (V ^ 2 * x X ^ (ε / 2)) * Δ by ring, hVpow]
      ring

set_option maxHeartbeats 1200000 in
/-- The centered principal square in a fixed box, given the joint-cutoff Mellin bound. -/
theorem ds5_principal_centered_box (K ε : ℝ) (family : ℕ → Set TwoSmoothBox)
    (hK : 1 ≤ K) (hε : 0 < ε) (hfamily : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q : ℕ) [NeZero q] (d : ℕ × ℕ × ℕ),
        b ∈ family X → FixedBox X b K →
        (d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q) →
        (d.1 : ℝ) ≤ 2 * b.short → (d.2.1 : ℝ) ≤ 2 * b.left → (d.2.2 : ℝ) ≤ 2 * b.right →
        let D := d.1 * d.2.1 * d.2.2
        let h := q / q.gcd D
        let W := (x X / D) * (b.short / d.1)
        (∀ t : ℝ, |t| ≤ x X ^ (2 : ℕ) →
          ‖centeredPrincipal X q b d (fun y => mellin (y / x X) t)‖ ≤ Real.sqrt W * x X ^ (ε / 4)) →
        (q : ℝ) * (∫ β in Icc (-deltaQ X q) (deltaQ X q), ‖principalError X q b d β‖ ^ 2) ≤
          C * q * deltaQ X q * W / (Nat.totient h : ℝ) ^ 2 * x X ^ ε := by
  classical
  obtain ⟨C, hC, hEnergy⟩ := ds5_principal_centered_energy 7 ε (by norm_num) hε
  obtain ⟨C₀, hC₀, hcoeff⟩ := hfamily 1 zero_lt_one
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (max 4 (max (128 * C₀) (16 * K)))
  have hX₀₄ : 4 ≤ X₀ := by exact_mod_cast (le_max_left _ _).trans hX₀.le
  refine ⟨C, hC, X₀, by omega, fun X hX b q _ d hb hbox hd hd₀ hd₁ hd₂ => ?_⟩
  have hXN : (X₀ : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hX₄ : 4 ≤ X := hX₀₄.trans hX
  have hX₃ : 3 ≤ X := by omega
  have hN : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hNp : 0 < x X := zero_lt_one.trans_le hN
  have hKp : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨hshort, hleft, hright, _, hScale, _, hvCut, hwCut, hprod⟩ := hbox
  obtain ⟨vl, vh, hv⟩ := hvCut
  obtain ⟨wl, wh, hw⟩ := hwCut
  obtain ⟨l, u, hl, hu, hprod⟩ := hprod
  have hsup : b.productCut ⊆ Icc (x X / 16) (4 * x X) := by
    rw [hprod]
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨μ, g, _, hg, hs, hrep, hvar⟩ := centeredPrincipal_measure X q b d
    (zero_lt_one.trans_le hleft) (zero_lt_one.trans_le hright)
    (by rw [hv]; exact measurableSet_Ioc)
    (by rw [hw]; exact measurableSet_Ioc)
    (by rw [hprod]; exact measurableSet_Ioc) hsup
  have hV₁ := smoothSideVariation_le X d.2.1 (q / d.2.1) hX₃ b.left hleft b.vCut
    (by rw [hv]; exact measurableSet_Ioc) b.leftLog
  have hV₂ := smoothSideVariation_le X d.2.2 (q / d.2.2) hX₃ b.right hright b.wCut
    (by rw [hw]; exact measurableSet_Ioc) b.rightLog
  let A := (dyad X b.short).filter fun n : ℕ =>
    (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1)
  have hA_dyad : A ⊆ dyad X b.short := Finset.filter_subset _ _
  have hA : A ⊆ Finset.Icc 1 (Y X) := hA_dyad.trans (Finset.filter_subset _ _)
  have hAcard : (A.card : ℝ) ≤ 2 * x X := by
    have ha : A.card ≤ Y X := (Finset.card_le_card hA).trans (by simp)
    simpa [x, Y] using (show (A.card : ℝ) ≤ (Y X : ℝ) by exact_mod_cast ha)
  have hsum : (∑ n ∈ A, ‖b.c n‖) ≤ (2 * x X) * (C₀ * x X) := calc
    _ ≤ ∑ _n ∈ A, C₀ * x X := Finset.sum_le_sum fun n hn => by
      simpa only [Real.rpow_one] using (hcoeff X b hX₃ hb).1 n (hA_dyad hn)
    _ = (A.card : ℝ) * (C₀ * x X) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hAcard (by positivity)
  have hL : L X ≤ 2 * x X := by
    unfold L
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * x X)]
  have hLpos : 0 ≤ L X := by unfold L; linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * x X)]
  have hvar' : (∫ y, ‖g y‖ ∂μ) ≤ x X ^ (7 : ℝ) := by
    have hs₁ : 0 ≤ smoothSideVariation X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog := by
      unfold smoothSideVariation
      exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
    have hs₂ : 0 ≤ smoothSideVariation X d.2.2 (q / d.2.2) b.right b.wCut b.rightLog := by
      unfold smoothSideVariation
      exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
    change (∫ y, ‖g y‖ ∂μ) ≤ _
    calc
      _ ≤ (∑ n ∈ A, ‖b.c n‖) * smoothSideVariation X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog *
          smoothSideVariation X d.2.2 (q / d.2.2) b.right b.wCut b.rightLog := hvar
      _ ≤ ((2 * x X) * (C₀ * x X)) * (4 * x X * L X) * (4 * x X * L X) := by gcongr
      _ ≤ ((2 * x X) * (C₀ * x X)) * (4 * x X * (2 * x X)) * (4 * x X * (2 * x X)) := by gcongr
      _ = (128 * C₀) * x X ^ (6 : ℕ) := by ring
      _ ≤ x X * x X ^ (6 : ℕ) := mul_le_mul_of_nonneg_right
        (((le_max_left _ _).trans (le_max_right _ _)).trans (hX₀.le.trans hXN)) (by positivity)
      _ = x X ^ (7 : ℝ) := by norm_num [Real.rpow_ofNat]; ring
  let D := d.1 * d.2.1 * d.2.2
  let W := (x X / D) * (b.short / d.1)
  have hq : 0 < q := NeZero.pos q
  have hd₀p : 0 < (d.1 : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd.1 hq
  have hd₁p : 0 < (d.2.1 : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd.2.1 hq
  have hd₂p : 0 < (d.2.2 : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd.2.2 hq
  have hDp : 0 < (D : ℝ) := by dsimp [D]; push_cast; positivity
  have hD : (D : ℝ) ≤ (8 * K) * x X := calc
    _ = (d.1 : ℝ) * (d.2.1 : ℝ) * (d.2.2 : ℝ) := by simp [D]
    _ ≤ (2 * b.short) * (2 * b.left) * (2 * b.right) := by gcongr
    _ = 8 * (b.short * b.left * b.right) := by ring
    _ ≤ 8 * (K * x X) := mul_le_mul_of_nonneg_left hScale (by norm_num)
    _ = (8 * K) * x X := by ring
  have hxD : 1 / (8 * K) ≤ x X / D := by
    apply (le_div_iff₀ hDp).mpr
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hD)
  have hW : 1 / (16 * K) ≤ W := calc
    _ = (1 / (8 * K)) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul hxD ((le_div_iff₀ hd₀p).mpr (by linarith)) (by positivity) (by positivity)
  have hW₀ : 1 / (x X) ^ (2 : ℕ) ≤ W := calc
    _ ≤ 1 / x X := one_div_le_one_div_of_le hNp (by nlinarith [sq_nonneg (x X - 1)])
    _ ≤ 1 / (16 * K) := one_div_le_one_div_of_le (by positivity)
      (((le_max_right _ _).trans (le_max_right _ _)).trans (hX₀.le.trans hXN))
    _ ≤ _ := hW
  have hV : x X ^ (-(7 : ℝ)) ≤ Real.sqrt W * x X ^ (ε / 4) := calc
    _ ≤ x X ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ = Real.sqrt (1 / (x X) ^ (2 : ℕ)) := by
      rw [Real.rpow_neg_one, one_div, ← inv_pow, Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt W := Real.sqrt_le_sqrt hW₀
    _ ≤ _ := le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_rpow hN (by positivity))
  have hΔpos : 0 < deltaQ X q := by unfold deltaQ; positivity
  have hΔ : deltaQ X q ≤ 1 := by
    have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    have hsqrt : 2 ≤ Real.sqrt (x X) := by
      have hz : 2 ^ (2 : ℕ) ≤ x X := by unfold x; norm_num; exact_mod_cast hX₄
      simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt hz
    unfold deltaQ
    exact (div_le_one (by positivity)).mpr (hsqrt.trans (le_mul_of_one_le_left (by positivity) hq₁))
  exact hEnergy X q b d μ g (deltaQ X q) hX₃ hΔpos hΔ (zero_le_one.trans hshort) hrep hg hs hvar' hV

end

end Goldbach
