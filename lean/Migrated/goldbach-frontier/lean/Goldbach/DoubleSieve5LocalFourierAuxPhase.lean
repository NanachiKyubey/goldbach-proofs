import Goldbach.DoubleSieve5Defs
import Goldbach.ModelMajorAux2
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Nonstationary integration by parts for a compactly supported logarithmic test. -/

namespace Goldbach.DoubleSieve5LocalFourier

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform Topology

noncomputable section

theorem contDiff_e : ContDiff ℝ ∞ e := by
  unfold e
  exact Complex.contDiff_exp.comp
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const) :
      ContDiff ℝ ∞ (fun x : ℝ => (2 * (Real.pi : ℂ)) * (x : ℂ) * Complex.I))

private theorem hasDerivAt_e (z : ℝ) :
    HasDerivAt e ((2 * (Real.pi : ℂ) * Complex.I) * e z) z := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 z := by
    simpa using (hasDerivAt_id z).ofReal_comp
  unfold e
  convert ((h.const_mul (2 * (Real.pi : ℂ))).mul_const Complex.I).cexp using 1
  ring

theorem fourier_e (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f s = ∫ x, f x * e (-(s * x)) := by
  rw [Real.fourier_eq']
  congr 1
  funext x
  simp only [Real.inner_apply, smul_eq_mul, e]
  rw [mul_comm (Complex.exp _) (f x)]
  congr 2
  push_cast
  ring

theorem fourierInv_e (f : ℝ → ℂ) (s : ℝ) :
    𝓕⁻ f s = ∫ x, f x * e (s * x) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_e]
  simp only [neg_mul, neg_neg]

private def inverseBump : ContDiffBump (1 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- A smooth function that agrees with the reciprocal on `[1/2, 3/2]`. -/
private def reciprocal (x : ℝ) : ℝ := inverseBump x / x

private theorem reciprocal_smooth : ContDiff ℝ ∞ reciprocal := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : 0 < (1 / 8 : ℝ))] with x hx
    have hx' : |x| < 1 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hzero : inverseBump x = 0 := by
      apply ContDiffBump.zero_of_le_dist
      change (3 / 4 : ℝ) ≤ dist x 1
      rw [Real.dist_eq, abs_of_neg (by linarith [(abs_lt.mp hx').2] : x - 1 < 0)]
      linarith [(abs_lt.mp hx').2]
    simp [reciprocal, hzero]
  · exact inverseBump.contDiff.contDiffAt.div contDiffAt_id hz

private theorem reciprocal_eq {x : ℝ} (hx : |x - 1| ≤ 1 / 2) : reciprocal x = x⁻¹ := by
  rw [reciprocal, inverseBump.one_of_mem_closedBall, one_div]
  simpa only [Metric.mem_closedBall, Real.dist_eq, inverseBump] using hx

private def denominator (p : ℝ × ℝ) : ℝ := 1 - p.1 * Real.exp p.2

private theorem denominator_smooth : ContDiff ℝ ∞ denominator := by
  unfold denominator
  fun_prop

/-- Amplitudes arising after successive integrations by parts, parametrized by `λ / t`. -/
private def amplitude (ψ : ℝ → ℂ) : ℕ → ℝ × ℝ → ℂ
  | 0 => fun p => ψ p.2
  | n + 1 => fun p => fderiv ℝ (fun v => amplitude ψ n v * (reciprocal (denominator v) : ℂ)) p (0, 1)

private theorem amplitude_smooth {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ContDiff ℝ ∞ (amplitude ψ n) := by
  induction n with
  | zero => exact hψ.comp contDiff_snd
  | succ n ih =>
    have hd := Complex.ofRealCLM.contDiff.comp (reciprocal_smooth.comp denominator_smooth)
    exact ((ih.mul hd).fderiv_right (by simp)).clm_apply contDiff_const

private theorem amplitude_deriv {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (n : ℕ) (c z : ℝ) :
    HasDerivAt (fun w => amplitude ψ n (c, w) * (reciprocal (denominator (c, w)) : ℂ))
      (amplitude ψ (n + 1) (c, z)) z := by
  have hd := Complex.ofRealCLM.contDiff.comp (reciprocal_smooth.comp denominator_smooth)
  have h := ((amplitude_smooth hψ n).mul hd).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hpair : HasDerivAt (fun w : ℝ => (c, w)) (0, 1) z :=
    (hasDerivAt_const z c).prodMk (hasDerivAt_id z)
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt z hpair

private theorem amplitude_zero {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (n : ℕ) (c : ℝ) :
    ∀ z ∉ tsupport ψ, amplitude ψ n (c, z) = 0 := by
  induction n with
  | zero => exact fun z hz => image_eq_zero_of_notMem_tsupport (f := ψ) hz
  | succ n ih =>
    intro z hz
    have hev : (fun w => amplitude ψ n (c, w) * (reciprocal (denominator (c, w)) : ℂ)) =ᶠ[𝓝 z]
        (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
      rw [ih w hw, zero_mul]
    rw [← (amplitude_deriv hψ n c z).deriv, hev.deriv_eq, deriv_const]

private def phase (c t : ℝ) (z : ℝ) : ℂ := e (t * (c * Real.exp z - z))

private def rate (t : ℝ) : ℂ := -(2 * (Real.pi : ℂ) * Complex.I) * t

private theorem phase_deriv (c t z : ℝ) :
    HasDerivAt (phase c t) (rate t * (denominator (c, z) : ℂ) * phase c t z) z := by
  have hg : HasDerivAt (fun x => t * (c * Real.exp x - x)) (t * (c * Real.exp z - 1)) z :=
    (((Real.hasDerivAt_exp z).const_mul c).sub (hasDerivAt_id z)).const_mul t
  have h : HasDerivAt (phase c t)
      ((t * (c * Real.exp z - 1)) • ((2 * (Real.pi : ℂ) * Complex.I) * phase c t z)) z :=
    (hasDerivAt_e (t * (c * Real.exp z - z))).scomp z hg
  have hcoef : (t * (c * Real.exp z - 1)) • ((2 * (Real.pi : ℂ) * Complex.I) * phase c t z) =
      rate t * (denominator (c, z) : ℂ) * phase c t z := by
    rw [Complex.real_smul]
    unfold rate denominator
    push_cast
    ring
  rwa [hcoef] at h

private theorem phase_step {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (n : ℕ) {c t : ℝ} (hc : ∀ z ∈ tsupport ψ, |c * Real.exp z| ≤ 1 / 2) :
    rate t * (∫ z, amplitude ψ n (c, z) * phase c t z) =
      -(∫ z, amplitude ψ (n + 1) (c, z) * phase c t z) := by
  let u := fun z => amplitude ψ n (c, z) * (reciprocal (denominator (c, z)) : ℂ)
  let u' := fun z => amplitude ψ (n + 1) (c, z)
  let v := phase c t
  let v' := fun z => rate t * (denominator (c, z) : ℂ) * v z
  have hu : Continuous u := by
    exact ((amplitude_smooth hψ n).mul (Complex.ofRealCLM.contDiff.comp
      (reciprocal_smooth.comp denominator_smooth))).continuous.comp (by fun_prop)
  have hu' : Continuous u' := (amplitude_smooth hψ (n + 1)).continuous.comp (by fun_prop)
  have hv : Continuous v := contDiff_e.continuous.comp (by fun_prop)
  have hv' : Continuous v' := (continuous_const.mul (Complex.ofRealCLM.continuous.comp
    (denominator_smooth.continuous.comp (by fun_prop)))).mul hv
  have hsu : HasCompactSupport u := HasCompactSupport.intro hs.isCompact fun z hz => by
    simp [u, amplitude_zero hψ n c z hz]
  have hsu' : HasCompactSupport u' := HasCompactSupport.intro hs.isCompact (amplitude_zero hψ _ c)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := u') (v := v) (v' := v')
    (fun z _ => amplitude_deriv hψ n c z) (fun z _ => phase_deriv c t z)
    ((hu.mul hv').integrable_of_hasCompactSupport hsu.mul_right)
    ((hu'.mul hv).integrable_of_hasCompactSupport hsu'.mul_right)
    ((hu.mul hv).integrable_of_hasCompactSupport hsu.mul_right)
  rw [← integral_const_mul, ← h]
  apply integral_congr_ae
  filter_upwards with z
  change rate t * (amplitude ψ n (c, z) * v z) = u z * v' z
  by_cases hz : z ∈ tsupport ψ
  · have habs : |denominator (c, z) - 1| ≤ 1 / 2 := by
      rw [show denominator (c, z) - 1 = -(c * Real.exp z) by simp [denominator]]
      simpa only [abs_neg] using hc z hz
    have hnz : denominator (c, z) ≠ 0 := by
      intro h
      rw [h] at habs
      norm_num at habs
    dsimp [u, v']
    rw [reciprocal_eq habs, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hnz]
  · simp [u, amplitude_zero hψ n c z hz]

/-- Uniform rapid decay outside the stationary frequency range. -/
theorem test_fourier_decay {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w t : ℝ,
      t ≠ 0 → D * |w| ≤ |t| →
      ‖𝓕 (fun z => ψ z * e (w * Real.exp z)) t‖ ≤ C * (|t|⁻¹) ^ n := by
  obtain ⟨R₀, hR₀⟩ := hs.isCompact.isBounded.exists_norm_le
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left ..
  have hsR : tsupport ψ ⊆ Icc (-R) R := fun z hz =>
    abs_le.mp ((Real.norm_eq_abs z ▸ hR₀ z hz).trans (le_max_right _ _))
  let D := 2 * Real.exp R
  have hD : 1 ≤ D := by
    have h := Real.one_le_exp (by linarith [hR] : 0 ≤ R)
    dsimp [D]
    linarith
  refine ⟨D, hD, fun n => ?_⟩
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
      (amplitude_smooth hψ n).continuous.continuousOn
  let M := max 0 M₀
  refine ⟨(2 * R) * M, by positivity, fun w t ht hw => ?_⟩
  let c := w / t
  have hct : t * c = w := by dsimp [c]; field_simp
  have hc : |c| ≤ 1 / D := by
    dsimp [c]
    rw [abs_div, one_div, div_le_iff₀ (abs_pos.mpr ht)]
    exact (le_inv_mul_iff₀ (by linarith : 0 < D)).mpr hw
  have hc₁ : |c| ≤ 1 := hc.trans (div_le_one (by linarith : 0 < D) |>.mpr hD)
  have hphase : ∀ z ∈ tsupport ψ, |c * Real.exp z| ≤ 1 / 2 := by
    intro z hz
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (1 / D) * Real.exp R := mul_le_mul hc (Real.exp_le_exp.mpr (hsR hz).2)
        (Real.exp_pos _).le (by positivity)
      _ = 1 / 2 := by dsimp [D]; field_simp [Real.exp_ne_zero]
  have hfreq : 𝓕 (fun z => ψ z * e (w * Real.exp z)) t =
      ∫ z, amplitude ψ 0 (c, z) * phase c t z := by
    rw [fourier_e]
    congr 1
    funext z
    rw [mul_assoc, ← ModelMajor.e_add]
    simp only [phase, amplitude]
    congr 2
    rw [mul_sub, ← mul_assoc, hct]
    ring
  have hpower (k : ℕ) : ‖rate t‖ ^ k * ‖𝓕 (fun z => ψ z * e (w * Real.exp z)) t‖ =
      ‖∫ z, amplitude ψ k (c, z) * phase c t z‖ := by
    induction k with
    | zero => rw [hfreq, pow_zero, one_mul]
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← norm_mul, phase_step hψ hs k hphase, norm_neg]
  have hrate : |t| ≤ ‖rate t‖ := by
    unfold rate
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith [Real.pi_gt_three, abs_nonneg t]
  have hinteg : ‖∫ z, amplitude ψ n (c, z) * phase c t z‖ ≤ (2 * R) * M := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R) R)
      (fun z hz => by simp [amplitude_zero hψ n c z (fun h => hz (hsR h))])]
    let : IsFiniteMeasure (volume.restrict (Icc (-R) R)) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    refine (norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (-R) R)) (C := M)
      ?_).trans_eq ?_
    · exact (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun z hz => by
        rw [norm_mul, phase, ModelMajor.norm_e, mul_one]
        exact (hM₀ (c, z) ⟨abs_le.mp hc₁, hz⟩).trans (le_max_right _ _))
    · rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
  have hbound : |t| ^ n * ‖𝓕 (fun z => ψ z * e (w * Real.exp z)) t‖ ≤ (2 * R) * M :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hrate _) (norm_nonneg _)).trans
      ((hpower n).le.trans hinteg)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (abs_pos.mpr ht) _)]
  simpa only [mul_comm] using hbound

end

end Goldbach.DoubleSieve5LocalFourier
