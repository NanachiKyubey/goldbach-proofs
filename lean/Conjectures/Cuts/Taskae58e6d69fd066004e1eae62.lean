import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.FrontierType2B1B1WidearcsMeasurable

-- === Inlined minimal ShortAP Fourier/Hybrid helpers (from ShortProgressionsMeanTheta) ===
namespace ShortAP
open Filter
open scoped Topology
noncomputable section
theorem log_window_diameter {N T m n : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hn : 0 < n) (hN : n ≤ N) (hw : Real.log n - Real.log m ≤ 1/T) :
    n-m ≤ N/T := by
  have h := Real.log_le_sub_one_of_pos (div_pos hm hn)
  rw [Real.log_div hm.ne' hn.ne'] at h
  have hd : 1 - m/n ≤ 1/T := by linarith
  have hmul := mul_le_mul_of_nonneg_right hd hn.le
  calc n-m = (1-m/n)*n := by field_simp
       _ ≤ (1/T)*n := hmul
       _ ≤ N/T := by simpa [div_eq_mul_inv, mul_comm] using
                         (div_le_div_of_nonneg_right hN hT.le)

open MeasureTheory

/-- The real part of the box multiplier stays bounded away from zero on
the entire band |t| ≤ T; this is the pointwise step in the Fourier cutoff. -/
theorem box_multiplier {T t : ℝ} (hT : 0 < T) (ht : |t| ≤ T) :
    1/(2*T) ≤ ∫ y : ℝ in 0..1/T, Real.cos (t*y) := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1/T) (one_div_nonneg.mpr hT.le)
    (f := fun _ : ℝ => (1/2 : ℝ)) (g := fun y => Real.cos (t*y))
    intervalIntegrable_const ((by fun_prop : Continuous (fun y : ℝ => Real.cos (t*y))).intervalIntegrable ..)
    (by
      intro y hy
      have hp : |t*y| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hy.1]
        calc |t| * y ≤ T*(1/T) := mul_le_mul ht hy.2 hy.1 hT.le
             _ = _ := by field_simp
      obtain ⟨hl, hu⟩ := abs_le.mp hp
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := t*y),
        mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + t*y by linarith)])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  convert h using 1
  ring

/-- For a Gallagher cutoff in log-coordinates each coefficient occurs in
windows of total measure exactly 1/T. -/
theorem log_window_mass (s : Finset ℕ) (w : ℕ → ℝ) {T : ℝ} (hT : 0 < T) :
    (∫ y : ℝ, ∑ n ∈ s, (Set.Ioc (Real.log n-1/T) (Real.log n)).indicator
      (fun _ : ℝ => w n) y) = (1/T) * ∑ n ∈ s, w n := by
  have hi (n : ℕ) : Integrable ((Set.Ioc (Real.log n-1/T) (Real.log n)).indicator
      (fun _ : ℝ => w n)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact continuous_const.integrableOn_Ioc
  rw [integral_finsetSum _ fun n _ => hi n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by
    linarith [one_div_pos.mpr hT]), smul_eq_mul]
  ring

open FourierTransform
open scoped SchwartzMap FourierTransform ContDiff

private theorem test_fourier_swap {f : ℝ → ℂ} (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 f) x • g x) = ∫ x, f x • (𝓕 g) x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf g.integrable

private theorem ae_eq_of_schwartz_test {u v : ℝ → ℂ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x * u x) = ∫ x, φ x * v x) :
    u =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro g hg hgc
  let φ := (hgc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  simp only [RCLike.real_smul_eq_coe_mul]
  exact h φ

private theorem lp_test (v : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 φ) x • v x) = ∫ x, φ x • (𝓕 v) x := calc
  _ = Lp.toTemperedDistribution v (𝓕 φ) := (Lp.toTemperedDistribution_apply ..).symm
  _ = (𝓕 (Lp.toTemperedDistribution v)) φ := rfl
  _ = Lp.toTemperedDistribution (𝓕 v) φ := by rw [Lp.fourier_toTemperedDistribution_eq]
  _ = _ := Lp.toTemperedDistribution_apply ..

/-- Identify the ordinary Fourier integral with the L² transform by testing
against compactly supported smooth functions. Box functions need not be smooth. -/
private theorem fourier_agrees {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let v := h₂.toLp f
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_schwartz_test hc.locallyIntegrable
    ((Lp.memLp (𝓕 v)).locallyIntegrable (by norm_num))
  intro φ
  have A := test_fourier_swap (f := f) h₁ φ
  have B := lp_test v φ
  simp only [smul_eq_mul] at A B
  have C : (∫ x : ℝ, f x * (𝓕 φ) x) = ∫ x : ℝ, (𝓕 φ) x * v x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    change f x * (𝓕 φ) x = (𝓕 φ) x * (h₂.toLp f) x
    rw [hx, mul_comm]
  have D : (∫ x : ℝ, φ x * (𝓕 f) x) = ∫ x : ℝ, (𝓕 f) x * φ x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm ..)
  exact D.trans (A.trans (C.trans B))

private theorem lp_energy (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x, ‖f x‖^2 = ‖f‖^2 := by
  conv_rhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (f x))

private theorem box_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) ∧ (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  let v := h₂.toLp f
  have he := fourier_agrees h₁ h₂
  have hae : (fun ξ => ‖𝓕 f ξ‖^2) =ᵐ[volume] (fun ξ => ‖(𝓕 v) ξ‖^2) := by
    filter_upwards [he] with ξ h using congrArg (fun z : ℂ => ‖z‖^2) h
  refine ⟨((Lp.memLp (𝓕 v)).norm.integrable_sq).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, lp_energy, Lp.norm_fourier_eq, ← lp_energy]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with x h using congrArg (fun z : ℂ => ‖z‖^2) h

private def phase (t y : ℝ) : ℂ := Complex.exp (((-t*y : ℝ) : ℂ)*Complex.I)

private def boxKernel (T t : ℝ) : ℂ := ∫ u : ℝ in 0..1/T, phase t (-u)

private theorem kernel_norm {T t : ℝ} (hT : 0 < T) (ht : |t| ≤ T) :
    1/(2*T) ≤ ‖boxKernel T t‖ := by
  have hb := box_multiplier hT ht
  have hc : Continuous (fun u : ℝ => phase t (-u)) := by unfold phase; fun_prop
  have hm : (boxKernel T t).re = ∫ u : ℝ in 0..1/T, Real.cos (t*u) := by
    rw [boxKernel, intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
    change RCLike.re (∫ u in Set.Ioc 0 (1/T), phase t (-u)) = _
    rw [← integral_re (hc.integrableOn_Ioc)]
    simp [phase, Complex.exp_re]
  exact hb.trans (hm ▸ Complex.re_le_norm _)

private def boxes (s : Finset ℕ) (a : ℕ → ℝ) (c : ℕ → ℂ) (T y : ℝ) : ℂ :=
  ∑ n ∈ s, (Set.Ioc (a n-1/T) (a n)).indicator (fun _ : ℝ => c n) y

private theorem boxes_transform (s : Finset ℕ) (a : ℕ → ℝ) (c : ℕ → ℂ)
    {T : ℝ} (hT : 0 < T) (t : ℝ) :
    𝓕 (boxes s a c T) (t/(2*Real.pi)) =
      boxKernel T t * (∑ n ∈ s, phase t (a n) * c n) := by
  have hfreq (y : ℝ) : -2 * Real.pi * y * (t/(2*Real.pi)) = -t*y := by
    field_simp
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [hfreq, smul_eq_mul]
  change (∫ y, phase t y * boxes s a c T y) = _
  let W (n : ℕ) := Set.Ioc (a n-1/T) (a n)
  have hfun (y : ℝ) : phase t y * boxes s a c T y =
      ∑ n ∈ s, (W n).indicator (fun v => phase t v * c n) y := by
    unfold boxes
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : y ∈ W n <;> simp [W] at h ⊢ <;> simp_all [Set.indicator]
  have hc (n : ℕ) : Continuous (fun v => phase t v * c n) := by unfold phase; fun_prop
  simp_rw [hfun]
  rw [integral_finsetSum _ (fun n _ => (integrable_indicator_iff measurableSet_Ioc).2
    (hc n).integrableOn_Ioc), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_indicator measurableSet_Ioc]
  change (∫ y in Set.Ioc (a n-1/T) (a n), phase t y * c n) = _
  rw [← intervalIntegral.integral_of_le (by linarith [one_div_pos.mpr hT])]
  have sh := intervalIntegral.integral_comp_sub_left (fun v => phase t v * c n)
    (a := 0) (b := 1/T) (a n)
  rw [sub_zero] at sh
  rw [← sh, boxKernel, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro u _
  have hs : phase t (a n-u) = phase t (-u) * phase t (a n) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  dsimp only
  rw [hs, mul_assoc]

/-- Sharp-window Fourier cutoff for arbitrary real centers and complex
coefficients, with angular frequency t (Mathlib Fourier frequency t/(2π)). -/
theorem finite_fourier_cutoff (s : Finset ℕ) (a : ℕ → ℝ) (c : ℕ → ℂ)
    {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ in -T..T, ‖∑ n ∈ s, phase t (a n) * c n‖^2) ≤
      (8*Real.pi)*T^2 * ∫ y, ‖boxes s a c T y‖^2 := by
  let f := boxes s a c T
  let P (t : ℝ) := ∑ n ∈ s, phase t (a n) * c n
  have hi : Integrable f := integrable_finsetSum s fun n _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 continuous_const.integrableOn_Ioc
  have hm : MemLp f 2 := memLp_finsetSum s fun n _ =>
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (c n) (.inr measure_Ioc_lt_top.ne)
  obtain ⟨hfi,henergy⟩ := box_plancherel hi hm
  have h2π : 0 < 2*Real.pi := by positivity
  have hsc := (integrable_comp_div_iff (fun ξ => ‖𝓕 f ξ‖^2) h2π.ne').2 hfi
  have hpt (t : ℝ) (ht : |t| ≤ T) : ‖P t‖^2 ≤ (2*T)^2 * ‖𝓕 f (t/(2*Real.pi))‖^2 := by
    have hk := (div_le_iff₀ (by positivity : 0 < 2*T)).mp (kernel_norm hT ht)
    have h := mul_le_mul_of_nonneg_right hk (norm_nonneg (P t))
    rw [one_mul] at h
    rw [show 𝓕 f (t/(2*Real.pi)) = boxKernel T t * P t from boxes_transform s a c hT t,
      norm_mul, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    convert h using 1
    ring
  have hp : Continuous (fun t => ‖P t‖^2) := by unfold P phase; fun_prop
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  calc
    _ ≤ ∫ t in Set.Ioc (-T) T, (2*T)^2 * ‖𝓕 f (t/(2*Real.pi))‖^2 := by
      apply setIntegral_mono_on hp.integrableOn_Ioc (hsc.const_mul _).integrableOn measurableSet_Ioc
      intro t ht
      exact hpt t (abs_le.mpr ⟨ht.1.le, ht.2⟩)
    _ ≤ ∫ t : ℝ, (2*T)^2 * ‖𝓕 f (t/(2*Real.pi))‖^2 :=
      setIntegral_le_integral (hsc.const_mul _) (ae_of_all _ fun _ => by positivity)
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_div (fun ξ => ‖𝓕 f ξ‖^2), abs_of_pos h2π,
        smul_eq_mul, henergy]
      ring

/-- Exact log-window Plancherel identity, in the direction from physical
short sums to frequency estimates. The half-open interval is (v,v+1/T]. -/
theorem window_plancherel (s : Finset ℕ) (a : ℕ → ℝ) (c : ℕ → ℂ)
    {T : ℝ} (hT : 0 < T) :
    (2*Real.pi) * (∫ v : ℝ, ‖∑ n ∈ s.filter (fun n => v < a n ∧ a n ≤ v+1/T), c n‖^2) =
      ∫ t : ℝ, ‖boxKernel T t * ∑ n ∈ s, phase t (a n) * c n‖^2 := by
  classical
  let f := boxes s a c T
  have hi : Integrable f := integrable_finsetSum s fun n _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 continuous_const.integrableOn_Ioc
  have hm : MemLp f 2 := memLp_finsetSum s fun n _ =>
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (c n) (.inr measure_Ioc_lt_top.ne)
  have hwin : (∫ v : ℝ, ‖∑ n ∈ s.filter (fun n => v < a n ∧ a n ≤ v+1/T), c n‖^2) =
      ∫ v, ‖f v‖^2 := by
    apply integral_congr_ae
    have hsets : ∀ᵐ v : ℝ, ∀ n ∈ s, v ∈ Set.Ico (a n-1/T) (a n) ↔ v ∈ Set.Ioc (a n-1/T) (a n) :=
      (Filter.eventually_all_finset s).2 fun n _ => Ico_ae_eq_Ioc
    filter_upwards [hsets] with v hv
    congr 2
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    have he : (v < a n ∧ a n ≤ v+1/T) ↔ v ∈ Set.Ioc (a n-1/T) (a n) := by
      rw [← hv n hn, Set.mem_Ico]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp only [Set.indicator_apply, he]
  have h2π : 0 < 2*Real.pi := by positivity
  rw [hwin, ← (box_plancherel hi hm).2]
  calc
    _ = ∫ t : ℝ, ‖𝓕 f (t/(2*Real.pi))‖^2 := by
      rw [Measure.integral_comp_div (fun ξ => ‖𝓕 f ξ‖^2), abs_of_pos h2π, smul_eq_mul]
    _ = _ := integral_congr_ae (ae_of_all _ fun t => congrArg (fun z : ℂ => ‖z‖^2)
      (boxes_transform s a c hT t))

/-- The sharp log-window multiplier supplies the high-frequency 1/|t| gain. -/
theorem boxKernel_upper {T t : ℝ} (hT : 0 < T) (ht : t ≠ 0) :
    ‖boxKernel T t‖ ≤ min (1/T) (2/|t|) := by
  let z : ℂ := (t : ℂ)*Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have he (u : ℝ) : phase t (-u) = Complex.exp (z*u) := by
    unfold phase z
    congr 1
    push_cast
    ring
  have hu (u : ℝ) : ‖Complex.exp (z*u)‖ = 1 := by
    simp [z, Complex.norm_exp]
  unfold boxKernel
  simp_rw [he]
  apply le_min
  · have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := 1/T) (C := 1) (f := fun u : ℝ => Complex.exp (z*u))
        (fun u _ => (hu u).le)
    simpa [abs_of_pos hT] using hb
  · rw [integral_exp_mul_complex hz, norm_div]
    have hden : ‖z‖ = |t| := by simp [z]
    rw [hden]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact (norm_sub_le _ _).trans (by rw [hu,hu]; norm_num)

theorem boxKernel_decay {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖boxKernel T t‖ ≤ 3/(T+|t|) := by
  by_cases ht : t = 0
  · subst t
    have h0 : boxKernel T 0 = ((1/T : ℝ) : ℂ) := by simp [boxKernel,phase]
    rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hT), abs_zero, add_zero]
    gcongr; norm_num
  · have hk := boxKernel_upper hT ht
    have h₁ := (le_div_iff₀ hT).1 (hk.trans (min_le_left ..))
    have h₂ := (le_div_iff₀ (abs_pos.mpr ht)).1 (hk.trans (min_le_right ..))
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg hT (abs_nonneg t))).2
    linarith [mul_add ‖boxKernel T t‖ T |t|]

/-- Multiplicative-window Parseval in the original physical variable, with the
true sharp endpoints and measure dy/y. The character or convolution weights are arbitrary. -/
theorem multiplicative_window_plancherel (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (c : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (2*Real.pi) * (∫ y in Set.Ioi (0:ℝ), y⁻¹ *
      ‖∑ n ∈ s.filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) ≤ y*Real.exp (1/T)), c n‖^2) =
      ∫ t : ℝ, ‖boxKernel T t * ∑ n ∈ s, phase t (Real.log n) * c n‖^2 := by
  rw [← window_plancherel s (fun n => Real.log n) c hT]
  congr 1
  rw [← integral_comp_log_Ioi_zero (fun v : ℝ =>
    ‖∑ n ∈ s.filter (fun n : ℕ => v < Real.log n ∧ Real.log n ≤ v + 1/T), c n‖^2)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy' : 0 < y := hy
  simp only [smul_eq_mul]
  congr 3
  apply congrArg (fun u : Finset ℕ => ∑ n ∈ u, c n)
  apply Finset.filter_congr
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hs n hn
  have he : Real.log (y*Real.exp (1/T)) = Real.log y+1/T := by
    rw [Real.log_mul hy'.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [Real.log_lt_log_iff hy' hn', ← he, Real.log_le_log_iff hn' (by positivity)]

/-- A sharp physical multiplicative window is controlled by a nonsingular
frequency kernel. Both integrals here are over the full range; no Perron tail
or implicit truncation is assumed. -/
theorem multiplicative_window_frequency_bound (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (c : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    (2*Real.pi) * (∫ y in Set.Ioi (0:ℝ), y⁻¹ *
      ‖∑ n ∈ s.filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) ≤ y*Real.exp (1/T)), c n‖^2) ≤
      9 * ∫ t : ℝ, (‖∑ n ∈ s, phase t (Real.log n) * c n‖ / (T+|t|))^2 := by
  have hT0 : 0 < T := by linarith
  let P (t : ℝ) := ∑ n ∈ s, phase t (Real.log n) * c n
  let K := ∑ n ∈ s, ‖c n‖
  have hP (t : ℝ) : ‖P t‖ ≤ K := by
    apply (norm_sum_le _ _).trans_eq
    apply Finset.sum_congr rfl
    intro n _
    have e (u : ℝ) : ‖phase t u‖ = 1 := by simp [phase,Complex.norm_exp]
    rw [norm_mul, e, one_mul]
  have hp : Continuous P := by unfold P phase; fun_prop
  have hp' : Continuous (fun t : ℝ => (‖P t‖ / (T+|t|))^2) :=
    (hp.norm.div (continuous_const.add continuous_abs)
      (fun t => (add_pos_of_pos_of_nonneg hT0 (abs_nonneg t)).ne')).pow _
  have hi : Integrable (fun t : ℝ => (‖P t‖ / (T+|t|))^2) := by
    apply (integrable_inv_one_add_sq.const_mul (K^2)).mono' hp'.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, ← div_eq_mul_inv]
    have hden : 1+t^2 ≤ (T+|t|)^2 := by
      calc
        _ ≤ (1+|t|)^2 := by nlinarith [sq_abs t,abs_nonneg t]
        _ ≤ _ := by gcongr
    apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden).trans'
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hP _) 2) (sq_nonneg _)
  rw [multiplicative_window_plancherel s hs c hT0, ← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _) (hi.const_mul 9)
  filter_upwards with t
  rw [norm_mul]
  change (‖boxKernel T t‖ * ‖P t‖)^2 ≤ 9*(‖P t‖/(T+|t|))^2
  calc _ ≤ (3/(T+|t|)*‖P t‖)^2 := by
         gcongr
         exact boxKernel_decay hT0 t
       _ = _ := by ring

/-- Gallagher cutoff for a finite family of Dirichlet polynomials. In
particular the coefficients may be twisted by primitive Dirichlet characters.
Neither a Fourier estimate nor an integrability assumption is supplied by the caller. -/
theorem dirichlet_family_cutoff {ι : Type*} (I : Finset ι) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n) (b : ι → ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∑ j ∈ I, ∫ t : ℝ in -T..T,
      ‖∑ n ∈ s, b j n / (n : ℂ)^((t : ℂ)*Complex.I)‖^2) ≤
      (8*Real.pi)*T^2 * ∫ y : ℝ, ∑ j ∈ I,
        ‖∑ n ∈ s, (Set.Ioc (Real.log n-1/T) (Real.log n)).indicator
          (fun _ : ℝ => b j n) y‖^2 := by
  classical
  have hpol (j : ι) (t : ℝ) : (∑ n ∈ s, b j n / (n : ℂ)^((t : ℂ)*Complex.I)) =
      ∑ n ∈ s, phase t (Real.log n) * b j n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hs n hn).ne'), div_eq_mul_inv,
      ← Complex.exp_neg, mul_comm, phase]
    congr 2
    push_cast
    ring
  have hint (j : ι) : Integrable (fun y => ‖boxes s (fun n => Real.log n) (b j) T y‖^2) := by
    apply MemLp.integrable_sq
    apply MemLp.norm
    exact memLp_finsetSum s fun n _ =>
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (b j n) (.inr measure_Ioc_lt_top.ne)
  simp_rw [hpol]
  change _ ≤ (8*Real.pi)*T^2 * ∫ y : ℝ, ∑ j ∈ I, ‖boxes s (fun n => Real.log n) (b j) T y‖^2
  rw [integral_finsetSum I fun j _ => hint j, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => finite_fourier_cutoff s _ (b j) hT

/-- Conditional localization step for Lemma 3.1. The Fourier cutoff
inequality and the short-window character large sieve are separate inputs;
integrating the latter costs exactly one factor 1/T. -/
theorem hybrid_from_windows (s : Finset ℕ) (w : ℕ → ℝ) (F : ℝ → ℝ)
    {S Q N T C D : ℝ} (hT : 0 < T) (hD : 0 ≤ D) (hi : Integrable F)
    (hFourier : S ≤ D*T^2 * ∫ y, F y)
    (hSieve : ∀ y, F y ≤ C*(Q^2+N/T) * ∑ n ∈ s,
      (Set.Ioc (Real.log n-1/T) (Real.log n)).indicator (fun _ : ℝ => w n) y) :
    S ≤ D*C*(Q^2*T+N) * ∑ n ∈ s, w n := by
  have hw (n : ℕ) : Integrable ((Set.Ioc (Real.log n-1/T) (Real.log n)).indicator
      (fun _ : ℝ => w n)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 continuous_const.integrableOn_Ioc
  have H := integral_mono hi ((integrable_finsetSum s fun n _ => hw n).const_mul
    (C*(Q^2+N/T))) hSieve
  rw [integral_const_mul, log_window_mass s w hT] at H
  refine (hFourier.trans (mul_le_mul_of_nonneg_left H (by positivity))).trans_eq ?_
  field_simp

/-- Localized form of the hybrid mean-square bound: just the character
large sieve on each ordinary short window remains as input. -/
theorem hybrid_of_local_sieve {ι : Type*} (I : Finset ι) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n) (b : ι → ℕ → ℂ) (w : ℕ → ℝ)
    {T Q N C : ℝ} (hT : 0 < T)
    (hlocal : ∀ y : ℝ, (∑ j ∈ I, ‖∑ n ∈ s,
        (Set.Ioc (Real.log n-1/T) (Real.log n)).indicator (fun _ : ℝ => b j n) y‖^2) ≤
        C*(Q^2+N/T) * ∑ n ∈ s,
          (Set.Ioc (Real.log n-1/T) (Real.log n)).indicator (fun _ : ℝ => w n) y) :
    (∑ j ∈ I, ∫ t : ℝ in -T..T, ‖∑ n ∈ s, b j n / (n : ℂ)^((t : ℂ)*Complex.I)‖^2) ≤
      (8*Real.pi)*C*(Q^2*T+N) * ∑ n ∈ s, w n := by
  apply hybrid_from_windows s w _ hT (by positivity : 0 ≤ 8*Real.pi) _
    (dirichlet_family_cutoff I s hs b hT) hlocal
  apply integrable_finsetSum
  intro j _
  apply MemLp.integrable_sq
  apply MemLp.norm
  exact memLp_finsetSum s fun n _ =>
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (b j n) (.inr measure_Ioc_lt_top.ne)

end
end ShortAP

section

open scoped BigOperators Classical

namespace ShortAPPrimitive

/- The next three lemmas adapt the unit reindexing and character orthogonality
   proofs in goldbach-short-progressions/lean/Conjectures/Goldbach/
   CharacterWindowFiberEnergy.lean (Apache-2.0). -/

private theorem units_sum (q : ℕ) [NeZero q] {M : Type*} [AddCommMonoid M]
    (g : ZMod q → M) :
    (∑ a : (ZMod q)ˣ, g (a : ZMod q)) =
      ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, g r := by
  refine Finset.sum_bij (fun (a : (ZMod q)ˣ) _ => (a : ZMod q)) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isUnit⟩
  · intro a₁ _ a₂ _ h
    exact Units.val_injective h
  · intro r hr
    have hu : IsUnit r := (Finset.mem_filter.mp hr).2
    exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
  · intro a _
    rfl

private theorem orthogonality (q : ℕ) [NeZero q] (a b : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * star (χ (b : ZMod q))) =
      if a = b then (q.totient : ℂ) else 0 := by
  have hcb (χ : DirichletCharacter ℂ q) :
      star (χ (b : ZMod q)) = χ ((b : ZMod q)⁻¹) := by
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  have h1 : (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * star (χ (b : ZMod q))) =
      ∑ χ : DirichletCharacter ℂ q, χ ((b : ZMod q)⁻¹) * χ (a : ZMod q) := by
    apply Finset.sum_congr rfl
    intro χ _
    rw [hcb χ, mul_comm]
  rw [h1, DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit (a : ZMod q)]
  by_cases h : (b : ZMod q) = (a : ZMod q)
  · rw [ite_eq_left h, ite_eq_left (Units.val_inj.mp h).symm]
  · rw [ite_eq_right h, ite_eq_right (fun hab => h (by rw [hab]))]

private theorem parseval_star (q : ℕ) [NeZero q] (G : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))‖ ^ 2) =
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖G a‖ ^ 2 := by
  have hv (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hex (χ : DirichletCharacter ℂ q) :
      star (∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))) *
          (∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))) =
        ∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ,
          (star (G a) * G b) * (χ (a : ZMod q) * star (χ (b : ZMod q))) := by
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [star_mul, star_star]
    ring
  have hswap (F : (ZMod q)ˣ → (ZMod q)ˣ → DirichletCharacter ℂ q → ℂ) :
      (∑ χ : DirichletCharacter ℂ q, ∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ, F a b χ) =
        ∑ a : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q, F a b χ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  have hmain : (∑ χ : DirichletCharacter ℂ q,
        star (∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))) *
          (∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q)))) =
      (q.totient : ℂ) * ∑ a : (ZMod q)ˣ, ((‖G a‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hex]
    rw [hswap]
    simp_rw [← Finset.mul_sum, orthogonality q]
    have hcol (a b : (ZMod q)ˣ) :
        (star (G a) * G b) * (if a = b then (q.totient : ℂ) else 0) =
          if a = b then ((‖G a‖ ^ 2 : ℝ) : ℂ) * (q.totient : ℂ) else 0 := by
      by_cases h : a = b
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, hv]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    simp_rw [hcol]
    simp
    rw [← Finset.sum_mul, mul_comm]
  simp_rw [hv, ← Complex.ofReal_sum] at hmain
  exact_mod_cast hmain

private theorem sum_units_eq (q : ℕ) [NeZero q] (g : ZMod q → ℂ)
    (h0 : ∀ r, ¬ IsUnit r → g r = 0) :
    (∑ a : (ZMod q)ˣ, g (a : ZMod q)) = ∑ r : ZMod q, g r := by
  rw [units_sum q g, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : IsUnit r
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, h0 r h]

private theorem gauss_transform (q : ℕ) [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (∑ a : (ZMod q)ˣ, (∑ n ∈ s, c n * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))) *
      star (χ (a : ZMod q))) =
      (∑ n ∈ s, c n * χ (n : ZMod q)) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  calc
    _ = ∑ a : (ZMod q)ˣ, ∑ n ∈ s,
          c n * (χ⁻¹ (a : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      rw [MulChar.star_apply']
      ring
    _ = ∑ n ∈ s, c n * gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.mul_sum, gaussSum, ← sum_units_eq q _]
      · rfl
      · intro a ha
        rw [MulChar.map_nonunit _ ha, zero_mul]
    _ = _ := by
      simp_rw [gaussSum_mulShift_of_isPrimitive _ hχ.inv, inv_inv,
        ← mul_assoc, Finset.sum_mul]

private theorem sum_units_eq_sum_coprime (q : ℕ) [NeZero q]
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ a : (ZMod q)ˣ, f ((a : ZMod q).val)) =
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f a := by
  refine Finset.sum_bij (fun (a : (ZMod q)ˣ) _ => (a : ZMod q).val) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime a⟩
  · intro a _ b _ hab
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (a : ZMod q), ← ZMod.natCast_zmod_val (b : ZMod q), hab]
  · intro a ha
    obtain ⟨haq, hac⟩ := Finset.mem_filter.mp ha
    have hu := (ZMod.isUnit_iff_coprime a q).mpr hac
    exact ⟨hu.unit, Finset.mem_univ _, by
      rw [hu.unit_spec, ZMod.val_natCast_of_lt (Finset.mem_range.mp haq)]⟩
  · intro a _
    rfl

private theorem stdAddChar_natCast_mul (q : ℕ) [NeZero q] (n a : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) =
      Complex.exp (((2 * Real.pi * ((n : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) : ℂ) *
        Complex.I) := by
  rw [← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe, Int.cast_natCast]
  push_cast
  congr 1
  ring

/-- The single-modulus primitive character sum is bounded by the reduced
additive frequency sum, with the usual large-sieve weight `q / φ(q)`. -/
theorem primitive_sieve_weighted (q : ℕ) [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ) :
    ((q : ℝ) / (q.totient : ℝ)) *
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        DirichletCharacter.IsPrimitive, ‖∑ n ∈ s, c n * χ (n : ZMod q)‖ ^ 2) ≤
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ n ∈ s, c n *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) : ℂ) *
            Complex.I)‖ ^ 2 := by
  let t := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive
  let G (a : (ZMod q)ˣ) := ∑ n ∈ s, c n * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))
  have htot : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hterm (χ : DirichletCharacter ℂ q) (hχ : χ ∈ t) :
      ‖∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))‖ ^ 2 =
        (q : ℝ) * ‖∑ n ∈ s, c n * χ (n : ZMod q)‖ ^ 2 := by
    have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    rw [show (∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))) = _ from
      gauss_transform q s c hp, norm_mul, mul_pow,
      DirichletCharacter.norm_gaussSum_stdAddChar hp.inv,
      Real.sq_sqrt (Nat.cast_nonneg q), mul_comm]
  have hbound : (q : ℝ) * (∑ χ ∈ t, ‖∑ n ∈ s, c n * χ (n : ZMod q)‖ ^ 2) ≤
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖G a‖ ^ 2 := by
    rw [Finset.mul_sum, ← parseval_star q G]
    calc
      _ = ∑ χ ∈ t, ‖∑ a : (ZMod q)ˣ, G a * star (χ (a : ZMod q))‖ ^ 2 :=
        Finset.sum_congr rfl (fun χ hχ => (hterm χ hχ).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ t) (fun _ _ _ => sq_nonneg _)
  have hadd :
      (∑ a : (ZMod q)ˣ, ‖G a‖ ^ 2) = ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ n ∈ s, c n *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) : ℂ) *
            Complex.I)‖ ^ 2 := by
    rw [← sum_units_eq_sum_coprime q]
    apply Finset.sum_congr rfl
    intro a _
    simp only [← stdAddChar_natCast_mul, ZMod.natCast_zmod_val, G]
  rw [← hadd, div_mul_eq_mul_div]
  exact (div_le_iff₀ htot).mpr (by simpa only [mul_comm] using hbound)

/-- The unweighted single-modulus primitive character bound. -/
theorem primitive_sieve (q : ℕ) [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive, ‖∑ n ∈ s, c n * χ (n : ZMod q)‖ ^ 2) ≤
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ n ∈ s, c n *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) : ℂ) *
            Complex.I)‖ ^ 2 := by
  have htot : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hweight : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) :=
    (le_div_iff₀' htot).mpr (by simpa using (show (q.totient : ℝ) ≤ (q : ℝ) by
      exact_mod_cast Nat.totient_le q))
  exact (le_mul_of_one_le_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hweight).trans
    (primitive_sieve_weighted q s c)

end ShortAPPrimitive

end

section

open scoped BigOperators

namespace ShortAPWindowSieve

noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The usual additive large sieve on a translated interval. -/
def AdditiveLargeSieve : Prop :=
  ∀ (M L Q : ℕ) (c : ℕ → ℂ),
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖∑ n ∈ Finset.Ico M (M + L), c n * phase ((n : ℝ) * ((a : ℝ) / q))‖ ^ 2)
      ≤ (Real.pi * (L : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ico M (M + L), ‖c n‖ ^ 2

/-- A sliding logarithmic window on the positive integers up to `N` is an ordinary
translated interval. The strict lower endpoint of the log window stays strict. -/
theorem exists_log_window_Ico (N : ℕ) {T : ℝ} (hT : 0 < T) (y : ℝ) :
    ∃ M L : ℕ,
      (Finset.Icc 1 N).filter (fun n : ℕ => y ∈ Set.Ioc (Real.log n - 1 / T) (Real.log n)) =
        Finset.Ico M (M + L) ∧ (L : ℝ) ≤ (N : ℝ) / T + 1 := by
  classical
  let s := (Finset.Icc 1 N).filter (fun n : ℕ => y ∈ Set.Ioc (Real.log n - 1 / T) (Real.log n))
  change ∃ M L : ℕ, s = Finset.Ico M (M + L) ∧ (L : ℝ) ≤ (N : ℝ) / T + 1
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    let n := s.max' hs
    have hm : m ∈ s := Finset.min'_mem _ _
    have hn : n ∈ s := Finset.max'_mem _ _
    have hmn : m ≤ n := Finset.min'_le _ _ hn
    have hm' := Finset.mem_filter.mp hm
    have hn' := Finset.mem_filter.mp hn
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm'.1).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn'.1).2
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hy_m : y ≤ Real.log m := hm'.2.2
    have hy_n : Real.log n - 1 / T < y := hn'.2.1
    refine ⟨m, n - m + 1, ?_, ?_⟩
    · ext k
      rw [Finset.mem_Ico]
      constructor
      · intro hk
        have h₁ : m ≤ k := Finset.min'_le _ _ hk
        have h₂ : k ≤ n := Finset.le_max' _ _ hk
        omega
      · intro hk
        have hmk : m ≤ k := hk.1
        have hkn : k ≤ n := by omega
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hlog_mk := Real.log_le_log hmpos (by exact_mod_cast hmk : (m : ℝ) ≤ k)
        have hlog_kn := Real.log_le_log hkpos (by exact_mod_cast hkn : (k : ℝ) ≤ n)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        exact ⟨by linarith, hy_m.trans hlog_mk⟩
    · rw [Nat.cast_add, Nat.cast_sub hmn, Nat.cast_one]
      have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
      have hd := ShortAP.log_window_diameter hT hmpos hnpos hnN' (by linarith)
      linarith
  · refine ⟨0, 0, ?_, ?_⟩
    · simpa using Finset.not_nonempty_iff_eq_empty.mp hs
    · have hNT : 0 ≤ (N : ℝ) / T := div_nonneg (Nat.cast_nonneg N) hT.le
      simpa using (show 0 ≤ (N : ℝ) / T + 1 by linarith)

private theorem sum_window_eq_sum_filter {α : Type*} [AddCommMonoid α]
    (N : ℕ) (T y : ℝ) (f : ℕ → α) :
    (∑ n ∈ Finset.Icc 1 N,
      (Set.Ioc (Real.log n - 1 / T) (Real.log n)).indicator (fun _ : ℝ => f n) y) =
      ∑ n ∈ (Finset.Icc 1 N).filter
        (fun n : ℕ => y ∈ Set.Ioc (Real.log n - 1 / T) (Real.log n)), f n := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : y ∈ Set.Ioc (Real.log n - 1 / T) (Real.log n)
  · rw [Set.indicator_of_mem hn, ite_eq_left hn]
  · rw [Set.indicator_of_notMem hn, ite_eq_right hn]

/-- Pointwise sliding-window large sieve, using only the ordinary additive large sieve. -/
theorem log_window_large_sieve (hAdd : AdditiveLargeSieve) (N Q : ℕ) (c : ℕ → ℂ)
    {T : ℝ} (hT : 1 ≤ T) (hQ : 1 ≤ Q) (y : ℝ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖∑ n ∈ Finset.Icc 1 N, (Set.Ioc (Real.log n - 1 / T) (Real.log n)).indicator
        (fun _ : ℝ => c n * phase ((n : ℝ) * ((a : ℝ) / q))) y‖ ^ 2)
      ≤ (Real.pi + 1) * ((Q : ℝ) ^ 2 + (N : ℝ) / T) * ∑ n ∈ Finset.Icc 1 N,
        (Set.Ioc (Real.log n - 1 / T) (Real.log n)).indicator (fun _ : ℝ => ‖c n‖ ^ 2) y := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  obtain ⟨M, L, hwindow, hlength⟩ := exists_log_window_Ico N hTpos y
  simp_rw [sum_window_eq_sum_filter, hwindow]
  refine (hAdd M L Q c).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hQreal : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQsq : 1 ≤ (Q : ℝ) ^ 2 := by nlinarith
  have hNT : 0 ≤ (N : ℝ) / T := div_nonneg (Nat.cast_nonneg N) hTpos.le
  have hL : (L : ℝ) ≤ (N : ℝ) / T + (Q : ℝ) ^ 2 := by linarith
  calc Real.pi * (L : ℝ) + (Q : ℝ) ^ 2
    _ ≤ Real.pi * ((N : ℝ) / T + (Q : ℝ) ^ 2) + (Q : ℝ) ^ 2 :=
      show _ from add_le_add_left (mul_le_mul_of_nonneg_left hL Real.pi_pos.le) _
    _ ≤ (Real.pi + 1) * ((Q : ℝ) ^ 2 + (N : ℝ) / T) := by nlinarith

end ShortAPWindowSieve

end

section

open scoped Classical
namespace ShortAP
noncomputable section

/-- The zero modulus is not summed; this definition keeps the family
finite without imposing a bogus Fintype instance at modulus zero. -/
def primitiveChars (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  if h : q = 0 then ∅ else
    letI : NeZero q := ⟨h⟩
    Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

private def addPhase (z : ℝ) : ℂ := Complex.exp (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)

private theorem hybrid_assembly (N Q : ℕ) (T : ℝ) (hT : 1 ≤ T) (c : ℕ → ℂ)
    (hprim : ∀ (q : ℕ) [NeZero q] (d : ℕ → ℂ),
      (∑ χ ∈ primitiveChars q, ‖∑ n ∈ Finset.Icc 1 N, d n * χ (n : ZMod q)‖^2) ≤
       ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖∑ n ∈ Finset.Icc 1 N,
         d n * addPhase ((n:ℝ)*((a:ℝ)/q))‖^2)
    (hwin : ∀ y : ℝ, (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖∑ n ∈ Finset.Icc 1 N, (Set.Ioc (Real.log n-1/T) (Real.log n)).indicator
        (fun _ : ℝ => c n * addPhase ((n:ℝ)*((a:ℝ)/q))) y‖^2) ≤
      (Real.pi+1)*((Q:ℝ)^2+(N:ℝ)/T) * ∑ n ∈ Finset.Icc 1 N,
        (Set.Ioc (Real.log n-1/T) (Real.log n)).indicator (fun _ : ℝ => ‖c n‖^2) y) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ primitiveChars q, ∫ t : ℝ in -T..T,
      ‖∑ n ∈ Finset.Icc 1 N, c n * χ (n : ZMod q) / (n : ℂ)^((t : ℂ)*Complex.I)‖^2) ≤
      (8*Real.pi)*(Real.pi+1)*((Q:ℝ)^2*T+N) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖^2 := by
  let J := (Finset.Icc 1 Q).sigma primitiveChars
  let b (j : Σ q, DirichletCharacter ℂ q) (n : ℕ) := c n * j.2 (n : ZMod j.1)
  have hp (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : 0 < n := (Finset.mem_Icc.mp hn).1
  have L := hybrid_of_local_sieve J (Finset.Icc 1 N) hp b (fun n => ‖c n‖^2)
    (Q := (Q:ℝ)) (N := (N:ℝ)) (C := Real.pi+1) (lt_of_lt_of_le zero_lt_one hT)
  rw [Finset.sum_sigma']
  apply L
  intro y
  unfold J
  rw [Finset.sum_sigma]
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (hwin y)
  have : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
  have H := hprim q (fun n => (Set.Ioc (Real.log n-1/T) (Real.log n)).indicator
    (fun _ : ℝ => c n) y)
  simpa only [b, Set.indicator_mul_const] using H

/-- Koukoulopoulos, Lemma 3.1. The family consists of all primitive characters
of every positive modulus up to Q; the constant does not depend on T, Q, N or c. -/
theorem hybrid_character_mean_square (N Q : ℕ) (T : ℝ) (hQ : 1 ≤ Q) (hT : 1 ≤ T) (c : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ primitiveChars q, ∫ t : ℝ in -T..T,
      ‖∑ n ∈ Finset.Icc 1 N, c n * χ (n : ZMod q) / (n : ℂ)^((t : ℂ)*Complex.I)‖^2) ≤
      (8*Real.pi)*(Real.pi+1)*((Q:ℝ)^2*T+N) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖^2 := by
  apply hybrid_assembly N Q T hT c
  · intro q hq d
    simpa only [primitiveChars, dite_eq_right (NeZero.ne q), addPhase] using
      ShortAPPrimitive.primitive_sieve q (Finset.Icc 1 N) d
  · exact ShortAPWindowSieve.log_window_large_sieve Conjectures.Goldbach.AnalyticLargeSieve_aux.large_sieve N Q c hT hQ

end
end ShortAP

end

namespace ShortAP
open Finset
open scoped Classical
noncomputable section

private theorem sum_at_primitive_conductor {A : Type*} [AddCommMonoid A] {q d : ℕ}
    [NeZero q] (hd : d ∣ q) (F : DirichletCharacter ℂ q → A) :
    (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.conductor = d), F χ) =
      ∑ ψ ∈ primitiveChars d, F (DirichletCharacter.changeLevel hd ψ) := by
  classical
  have hd0 : d ≠ 0 := by intro h; exact NeZero.ne q (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  have : NeZero d := ⟨hd0⟩
  simp only [primitiveChars, dite_eq_right hd0]
  symm
  apply sum_bij (fun ψ _ => DirichletCharacter.changeLevel hd ψ)
  · intro ψ hp
    exact mem_filter.mpr ⟨mem_univ _, (DirichletCharacter.conductor_changeLevel ψ hd).trans
      (show ψ.IsPrimitive from (mem_filter.mp hp).2)⟩
  · intro χ _ ψ _ h
    exact DirichletCharacter.changeLevel_injective hd h
  · intro χ hp
    have he := (mem_filter.mp hp).2
    subst d
    exact ⟨χ.primitiveCharacter, mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩,
      χ.changeLevel_primitiveCharacter⟩
  · intro _ _; rfl

theorem sum_primitive_conductors {A : Type*} [AddCommMonoid A] {q : ℕ} [NeZero q]
    (F : DirichletCharacter ℂ q → A) : (∑ χ, F χ) =
      ∑ d ∈ q.divisors.attach, ∑ ψ ∈ primitiveChars d.1,
        F (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ) := by
  classical
  have hm (χ : DirichletCharacter ℂ q) (_ : χ ∈ (univ : Finset (DirichletCharacter ℂ q))) :
      χ.conductor ∈ q.divisors := Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩
  calc
    _ = ∑ d ∈ q.divisors, ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.conductor = d),
        F χ := (sum_fiberwise_of_maps_to hm F).symm
    _ = ∑ d ∈ q.divisors.attach, ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.conductor = d.1), F χ := (sum_attach _ _).symm
    _ = _ := sum_congr rfl fun d _ => sum_at_primitive_conductor (Nat.mem_divisors.mp d.2).1 F

end
end ShortAP
-- === End inlined ShortAP helpers ===

namespace F2Ae58Common

open scoped BigOperators ArithmeticFunction.Moebius Classical
open Finset MeasureTheory Complex

noncomputable section

lemma continuous_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hsum : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

abbrev Ex := Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex
abbrev addPhase := Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex

lemma addPhase_add (x y : ℝ) : addPhase (x + y) = addPhase x * addPhase y :=
  Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex_add x y

lemma norm_addPhase (x : ℝ) : ‖addPhase x‖ = 1 :=
  Conjectures.Goldbach.AnalyticLargeSieve_aux.norm_Ex x

lemma Ex_add (x y : ℝ) : Ex (x + y) = Ex x * Ex y :=
  Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex_add x y

lemma Ex_int (k : ℤ) : Ex (k : ℝ) = 1 :=
  Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex_int k

lemma continuous_double_sum_Ex (SD SP : Finset ℕ) (c b : ℕ → ℂ) (shift : ℝ) :
    Continuous (fun β : ℝ =>
      ‖∑ d ∈ SD, c d * ∑ p ∈ SP, b p * Ex (((d * p : ℕ) : ℝ) * (shift + β))‖ ^ 2) := by
  have h1 : Continuous (fun β : ℝ =>
      ∑ d ∈ SD, c d * ∑ p ∈ SP, b p * Ex (((d * p : ℕ) : ℝ) * (shift + β))) :=
    continuous_finset_sum _ fun d _ => continuous_const.mul <|
      continuous_finset_sum _ fun p _ => continuous_const.mul <| by
        unfold Ex Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex; fun_prop
  exact (continuous_pow 2).comp h1.norm

def mPhase (t : ℝ) (m : ℕ) : ℂ :=
  Complex.exp (((-t * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I)

lemma mPhase_mul (t : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    mPhase t (a * b) = mPhase t a * mPhase t b := by
  dsimp [mPhase]
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne'), ← Complex.exp_add]
  congr 1; push_cast; ring

lemma norm_mPhase (t : ℝ) (m : ℕ) : ‖mPhase t m‖ = 1 := by
  dsimp [mPhase]; exact Complex.norm_exp_ofReal_mul_I _

lemma mPhase_eq_div_cpow (t : ℝ) {m : ℕ} (hm : 0 < m) (z : ℂ) :
    z * mPhase t m = z / (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
  dsimp [mPhase]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne'), div_eq_mul_inv, ← Complex.exp_neg]
  congr 2
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  push_cast; ring

def addSeg (s : Finset ℕ) (c : ℕ → ℂ) (y w : ℝ) : ℂ :=
  ∑ n ∈ s.filter (fun n : ℕ => y < (n : ℝ) ∧ (n : ℝ) ≤ w), c n

def logWin (s : Finset ℕ) (c : ℕ → ℂ) (T u : ℝ) : ℂ :=
  ∑ n ∈ s.filter (fun n : ℕ => u < Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ u + 1 / T), c n

def ae_x1 : ℤ → ℝ → ℂ := fun k t =>
  Complex.exp ((↑k : ℂ) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I) * (↑t : ℂ))

def ae_x2 : ℕ → ℕ := fun n => ⌊(↑n : ℝ) ^ (1 / 16 : ℝ)⌋₊
def ae_x3 : ℕ → ℕ := fun n => ⌊(↑n : ℝ) ^ (1 / 4 : ℝ)⌋₊
def ae_x4 : ℕ → Finset ℕ := fun n => {p ∈ Finset.range (n + 1) | n.sqrt < p ∧ Nat.Prime p}
def ae_x5 : ℕ → ℕ := fun n => ⌊(↑n : ℝ) ^ (5 / 8 : ℝ)⌋₊

def ae_x6 : ℕ → ℕ → ℕ → ℂ := fun n p d =>
  if (p, d) ∈ {x ∈ (ae_x4 n).product (Finset.range (ae_x3 n + 1)) | ae_x2 n < x.2 ∧ ae_x2 n < x.1 ∧ x.2 * x.1 ≤ n} then
    (↑((∑ k ∈ d.divisors with ae_x2 n < k, (↑((ArithmeticFunction.moebius : ℕ → ℤ) k) : ℝ)) * Real.log (↑p : ℝ)) : ℂ)
  else (0 : ℂ)

def ae_x7 : ℕ → ℕ → ℝ → ℂ := fun n p α =>
  ∑ d ∈ Finset.range (ae_x3 n + 1), ae_x6 n p d * ae_x1 (↑d : ℤ) ((↑p : ℝ) * α)

def ae_x8 : ℕ → Finset (ℕ × ℕ) := fun n => (ae_x4 n).product (ae_x4 n)

def ae_x9 : ℕ → Finset (ℕ × ℕ) := fun n =>
  {z ∈ ae_x8 n | |(↑z.1 : ℤ) - (↑z.2 : ℤ)| ≤ (↑(ae_x5 n) : ℤ)}

def ae_x10 : ℕ → Finset (ℕ × ℕ) → ℝ → ℂ := fun n S α =>
  (∑ z ∈ S, ae_x7 n z.1 α * ae_x7 n z.2 α) * ae_x1 (-(↑n : ℤ)) α

def ae_x11 : ℕ → Set ℝ := fun n =>
  let Q₁ : ℕ := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let H₁ : ℕ := 256 * Q₁ * Nat.log 2 (n + 2) ^ 2
  {α : ℝ | ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q₁ ∧ a ≤ q ∧ a.Coprime q ∧
    |α - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑H₁ : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}

def blockI (n j : ℕ) : Finset ℕ :=
  (ae_x4 n).filter (fun p => j * ae_x5 n < p ∧ p ≤ (j + 1) * ae_x5 n)

end
end F2Ae58Common

-- === part1_arith.lean ===
open scoped BigOperators ArithmeticFunction.Moebius Classical
open Finset MeasureTheory Complex

namespace F2Ae58Part1
open F2Ae58Common

noncomputable section

/-- Elementary divisor bound: for every `ε > 0`, there is `C > 0` such that `τ(m) ≤ C * m^ε`
for all `m ≥ 1`. -/
theorem divisor_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B : ℝ := 1 + 1 / (ε * Real.log 2)
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [show 0 < 1 / (ε * Real.log 2) by positivity]
  set P : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  refine ⟨B ^ P, by positivity, fun m hm => ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hcard : (m.divisors.card : ℝ) =
      ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hm0]
    simp [Finsupp.prod, Nat.support_factorization]
  have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) := by
    have := Nat.prod_factorization_pow_eq_self hm0
    conv_lhs => rw [← this]
    simp [Finsupp.prod, Nat.support_factorization]
  have hrpow : (m : ℝ) ^ ε = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ ε := by
    rw [hm_prod]
    exact finset_prod_rpow m.primeFactors (fun p => (p : ℝ) ^ (m.factorization p))
      (fun p _ => by positivity) ε
  have hpos_rpow : 0 < (m : ℝ) ^ ε :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) ε
  rw [← div_le_iff₀ hpos_rpow, hcard, hrpow, ← Finset.prod_div_distrib]
  have hterm : ∀ p ∈ m.primeFactors,
      ((m.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (m.factorization p)) ^ ε ≤
        if p ≤ P then B else 1 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    set a : ℕ := m.factorization p
    have ha1 : 1 ≤ a :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
    have hpow_eq : ((p : ℝ) ^ a) ^ ε = ((p : ℝ) ^ ε) ^ a := by
      rw [← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hppos.le,
        mul_comm (a : ℝ) ε, Real.rpow_mul hppos.le, Real.rpow_natCast]
    rw [hpow_eq]
    split_ifs with hleP
    · have h2le : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hε.le
      have h2pow : ((2 : ℝ) ^ ε) ^ a ≤ ((p : ℝ) ^ ε) ^ a :=
        pow_le_pow_left₀ (by positivity) h2le a
      have hexp : 1 + (a : ℝ) * (ε * Real.log 2) ≤ ((2 : ℝ) ^ ε) ^ a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
        have := Real.add_one_le_exp (Real.log 2 * (ε * (a : ℝ)))
        linarith
      have hden_pos : 0 < ((p : ℝ) ^ ε) ^ a := by positivity
      rw [div_le_iff₀ hden_pos]
      push_cast
      have hBmul : (a : ℝ) + 1 ≤ B * (1 + (a : ℝ) * (ε * Real.log 2)) := by
        dsimp [B]
        have h1 : (1 + 1 / (ε * Real.log 2)) * (1 + (a : ℝ) * (ε * Real.log 2)) =
            1 + (a : ℝ) + (a : ℝ) * (ε * Real.log 2) + 1 / (ε * Real.log 2) := by
          field_simp [hε.ne', hlog2.ne']; ring
        have h2 : 0 ≤ (a : ℝ) * (ε * Real.log 2) := by positivity
        have h3 : 0 ≤ 1 / (ε * Real.log 2) := by positivity
        linarith
      exact hBmul.trans (mul_le_mul_of_nonneg_left (hexp.trans h2pow) (by linarith))
    · have hpgt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) := by
        have h1 : P < p := Nat.lt_of_not_le hleP
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have := Real.rpow_le_rpow (by positivity) hpgt.le hε.le
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at this
        exact this
      have hden_pos : 0 < ((p : ℝ) ^ ε) ^ a := by positivity
      rw [div_le_one hden_pos]
      have ha2 : (a + 1 : ℕ) ≤ 2 ^ a := by
        induction a with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => norm_num
          | succ k' =>
            have hih := ih
            have : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
            omega
      calc ((a + 1 : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast ha2
        _ = (2 : ℝ) ^ a := by push_cast; rfl
        _ ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) h2le a
  calc ∏ p ∈ m.primeFactors,
          ((m.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (m.factorization p)) ^ ε
      ≤ ∏ p ∈ m.primeFactors, (if p ≤ P then B else 1) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hterm
    _ = ∏ p ∈ m.primeFactors.filter (· ≤ P), B := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = B ^ (m.primeFactors.filter (· ≤ P)).card := by rw [Finset.prod_const]
    _ ≤ B ^ P := by
        apply pow_le_pow_right₀ hB1
        have hsub : m.primeFactors.filter (· ≤ P) ⊆ Finset.Icc 1 P := by
          intro p hp
          obtain ⟨hpf, hleP⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le, hleP⟩
        exact (Finset.card_le_card hsub).trans (by simp)

/-- `m / φ(m) = ∏_{p | m} p / (p - 1)`. -/
lemma div_totient_eq_prod (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) / (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hm0 : m ≠ 0 := by omega
  have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) := by
    have := Nat.prod_factorization_pow_eq_self hm0
    conv_lhs => rw [← this]
    simp [Finsupp.prod, Nat.support_factorization]
  have hphi_prod : (m.totient : ℝ) =
      ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p - 1) * ((p : ℝ) - 1)) := by
    have h1 : m.totient = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p - 1) * (p - 1)) := by
      rw [Nat.totient_eq_prod_factorization hm0]
      simp [Finsupp.prod, Nat.support_factorization]
    rw [h1]
    push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [hm_prod, hphi_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have ha1 : 1 ≤ m.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
  have hpow : (p : ℝ) ^ (m.factorization p) = (p : ℝ) ^ (m.factorization p - 1) * (p : ℝ) := by
    conv_lhs => rw [show m.factorization p = (m.factorization p - 1) + 1 by omega, pow_succ]
  rw [hpow]
  have hpos1 : (0 : ℝ) < (p : ℝ) ^ (m.factorization p - 1) := by positivity
  rw [mul_div_mul_left _ _ hpos1.ne']

/-- `m / φ(m) ≤ τ(m)` for all `m ≥ 1`. -/
theorem div_totient_le_divisor_card (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) / (m.totient : ℝ) ≤ (m.divisors.card : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hcard : (m.divisors.card : ℝ) =
      ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hm0]
    simp [Finsupp.prod, Nat.support_factorization]
  rw [div_totient_eq_prod m hm, hcard]
  refine Finset.prod_le_prod₀ (fun p hp => by
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity) fun p hp => ?_
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have ha1 : 1 ≤ m.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
  have ha2 : (2 : ℝ) ≤ ((m.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ m.factorization p + 1 by omega)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Telescoping bound: `m / φ(m) ≤ Nat.log 2 m + 1` for all `m ≥ 1`. -/
theorem div_totient_le_log2_add_one (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) / (m.totient : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by
  rw [div_totient_eq_prod m hm]
  set k := m.primeFactors.card
  -- Sort primeFactors into an increasing order-iso `e : Fin k ≃o m.primeFactors`
  let e := m.primeFactors.orderIsoOfFin rfl
  have hprod_eq : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1)) := by
    rw [← Finset.prod_attach m.primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    exact Fintype.prod_equiv e.symm _ _ (fun x => by simp)
  have he_ge : ∀ i : Fin k, i.1 + 2 ≤ (e i : ℕ) := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      have hp := (e ⟨0, hi⟩).2
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    | succ i ih =>
      have hlt : (e ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) < (e ⟨i + 1, hi⟩ : ℕ) :=
        e.strictMono (by show i < i + 1; omega)
      have hih : i + 2 ≤ (e ⟨i, Nat.lt_of_succ_lt hi⟩ : ℕ) := ih (Nat.lt_of_succ_lt hi)
      change (i + 1) + 2 ≤ (e ⟨i + 1, hi⟩ : ℕ)
      omega
  have hprod_le : ∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1)) ≤
      ∏ i : Fin k, (((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · have h2 : (2 : ℝ) ≤ ((e i : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ (e i : ℕ) by linarith [he_ge i])
      have : (0 : ℝ) < ((e i : ℕ) : ℝ) - 1 := by linarith
      positivity
    · have hge : ((i.1 + 2 : ℕ) : ℝ) ≤ ((e i : ℕ) : ℝ) := by exact_mod_cast he_ge i
      have hpos1 : (0 : ℝ) < ((e i : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((i.1 + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ i.1 + 2 by omega)
        linarith
      have hpos2 : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hpos1 hpos2]
      push_cast at hge ⊢
      nlinarith
  have htele : ∏ i : Fin k, (((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by
    rw [Fin.prod_univ_eq_prod_range (fun i => ((i + 2 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) k]
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hpos]
      ring
  have hk_le : k ≤ Nat.log 2 m := by
    have hpow : 2 ^ k ≤ m := by
      have h1 : 2 ^ k = ∏ _p ∈ m.primeFactors, 2 := by rw [Finset.prod_const]
      have h2 : ∏ _p ∈ m.primeFactors, 2 ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      have h3 : ∏ p ∈ m.primeFactors, p ≤ m :=
        Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
      exact h1 ▸ h2.trans h3
    exact Nat.le_log_of_pow_le (by norm_num) hpow
  rw [hprod_eq]
  exact hprod_le.trans (htele ▸ by linarith [show (k : ℝ) ≤ (Nat.log 2 m : ℝ) by exact_mod_cast hk_le])

/-- `φ(a * b) ≤ a * φ(b)` for all `a, b : ℕ`. -/
theorem totient_mul_le (a b : ℕ) : (a * b).totient ≤ a * b.totient := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  -- Use `div_totient_eq_prod` on ℝ
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero ha hb)
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
  suffices hR : ((a * b).totient : ℝ) ≤ (a : ℝ) * (b.totient : ℝ) by exact_mod_cast hR
  have hpos_ab : (0 : ℝ) < ((a * b).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hpos_b : (0 : ℝ) < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsub : b.primeFactors ⊆ (a * b).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left b a) (mul_ne_zero ha hb)
  have hprod : (b : ℝ) / (b.totient : ℝ) ≤ ((a * b : ℕ) : ℝ) / ((a * b).totient : ℝ) := by
    rw [div_totient_eq_prod b hb1, div_totient_eq_prod (a * b) hab]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp => by
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity) fun p hp _ => by
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      rw [one_le_div (by linarith)]; linarith
  rw [div_le_div_iff₀ hpos_b hpos_ab] at hprod
  push_cast at hprod
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  nlinarith

/-- `φ(a) * φ(b) ≤ φ(a * b)` for all `a, b : ℕ`. -/
theorem totient_mul_ge (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero ha hb)
  suffices hR : (a.totient : ℝ) * (b.totient : ℝ) ≤ ((a * b).totient : ℝ) by exact_mod_cast hR
  have hpos_a : (0 : ℝ) < (a.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hpos_b : (0 : ℝ) < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hpos_ab : (0 : ℝ) < ((a * b).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hunion : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha hb
  have hprod : ((a * b : ℕ) : ℝ) / ((a * b).totient : ℝ) ≤
      ((a : ℝ) / (a.totient : ℝ)) * ((b : ℝ) / (b.totient : ℝ)) := by
    rw [div_totient_eq_prod (a * b) hab, div_totient_eq_prod a ha1, div_totient_eq_prod b hb1, hunion]
    rw [← Finset.prod_union_inter]
    have hone : (1 : ℝ) ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      have h1eq : (1 : ℝ) = ∏ _p ∈ a.primeFactors ∩ b.primeFactors, (1 : ℝ) := by simp
      rw [h1eq]
      refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      rw [one_le_div (by linarith)]; linarith
    refine le_mul_of_one_le_right (Finset.prod_nonneg fun p hp => ?_) hone
    have hpab : p ∈ (a * b).primeFactors := hunion.symm ▸ hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpab).two_le
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  rw [div_mul_div_comm, div_le_div_iff₀ hpos_ab (mul_pos hpos_a hpos_b)] at hprod
  push_cast at hprod
  have habpos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := by positivity
  nlinarith

/-- Submultiplicativity of the divisor count: `τ(a * b) ≤ τ(a) * τ(b)`. -/
theorem divisor_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hdvd
    exact Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩, Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Harmonic sum upper bound: `∑_{a ∈ Icc 1 N} 1 / a ≤ Real.log N + 1` for `1 ≤ N`. -/
theorem sum_inv_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1
      rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm2pos.ne' hmpos.ne']
        have h1 : 1 - (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) = 1 / ((m + 2 : ℕ) : ℝ) := by
          push_cast; field_simp [hm2pos.ne']; ring
        have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hm2pos hmpos)
        rw [inv_div, h1] at h2
        exact h2
      linarith

/-- Harmonic-divisor sum bound: `∑_{g ∈ Icc 1 N} τ(g) / g ≤ (∑_{a ∈ Icc 1 N} 1/a)²`. -/
theorem sum_divisor_card_div_le (N : ℕ) :
    ∑ g ∈ Finset.Icc 1 N, (g.divisors.card : ℝ) / (g : ℝ) ≤
      (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) ^ 2 := by
  have h1 : ∀ g ∈ Finset.Icc 1 N,
      (g.divisors.card : ℝ) / (g : ℝ) = ∑ d ∈ g.divisors, (1 : ℝ) / ((d : ℝ) * ((g / d : ℕ) : ℝ)) := by
    intro g hg
    have hsum : ∑ d ∈ g.divisors, (1 : ℝ) / ((d : ℝ) * ((g / d : ℕ) : ℝ)) =
        ∑ _d ∈ g.divisors, (1 : ℝ) / (g : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hmul : d * (g / d) = g := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      congr 1; exact_mod_cast hmul
    rw [hsum, Finset.sum_const, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl h1, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := Finset.Icc 1 N) (t := Nat.divisors) (f := fun p => (1 : ℝ) / ((p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ))), ← Finset.sum_product']
  let f : (Σ g : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hinj : Set.InjOn f ((Finset.Icc 1 N).sigma Nat.divisors) := by
    intro p1 hp1 p2 hp2 hEq
    have h1 := Finset.mem_sigma.mp hp1
    have h2 := Finset.mem_sigma.mp hp2
    have hfst : p1.2 = p2.2 := congrArg Prod.fst hEq
    have hsnd : p1.1 / p1.2 = p2.1 / p2.2 := congrArg Prod.snd hEq
    have hg1 : p1.2 * (p1.1 / p1.2) = p1.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h1.2)
    have hg2 : p2.2 * (p2.1 / p2.2) = p2.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h2.2)
    have hfst1 : p1.1 = p2.1 := by rw [← hg1, ← hg2, hsnd, hfst]
    cases p1; cases p2; simp_all
  have hsub : ((Finset.Icc 1 N).sigma Nat.divisors).image f ⊆
      (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hg, hd⟩ := Finset.mem_sigma.mp hp
    have hg1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hg).1
    have hgN : p.1 ≤ N := (Finset.mem_Icc.mp hg).2
    have hdpos : 0 < p.2 := Nat.pos_of_mem_divisors hd
    have hdle : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
    have hqpos : 0 < p.1 / p.2 := Nat.div_pos hdle hdpos
    have hqle : p.1 / p.2 ≤ p.1 := Nat.div_le_self p.1 p.2
    dsimp [f]
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle.trans hgN⟩,
      Finset.mem_Icc.mpr ⟨hqpos, hqle.trans hgN⟩⟩
  have heq : ∑ x ∈ ((Finset.Icc 1 N).sigma Nat.divisors).image f,
        (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 N).sigma Nat.divisors,
        (1 : ℝ) / ((p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ)) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [f]; ring
  rw [← heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Harmonic squared-divisor sum bound: `∑_{g ∈ Icc 1 N} τ(g)^2 / g ≤ (∑_{a ∈ Icc 1 N} 1/a)^4`. -/
theorem sum_divisor_card_sq_div_le (N : ℕ) :
    ∑ g ∈ Finset.Icc 1 N, ((g.divisors.card : ℝ) ^ 2) / (g : ℝ) ≤
      (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) ^ 4 := by
  -- Map (g, (a, b)) with a | g, b | g to (u, v, w, z) = (gcd a b, a / gcd a b, b / gcd a b, g / lcm a b)
  -- Check: u * v * w * z = (gcd a b * (a / gcd a b)) * (b / gcd a b) * (g / lcm a b) = lcm a b * (g / lcm a b) = g!
  let S := (Finset.Icc 1 N).sigma (fun g => g.divisors ×ˢ g.divisors)
  let I := Finset.Icc 1 N
  let T := (I ×ˢ I) ×ˢ (I ×ˢ I)
  let φ : (Σ g : ℕ, ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun p =>
    let g := p.1; let a := p.2.1; let b := p.2.2; let d := Nat.gcd a b
    ((d, a / d), (b / d, g / Nat.lcm a b))
  have hprod_eq : ∀ p ∈ S,
      (φ p).1.1 * (φ p).1.2 * (φ p).2.1 * (φ p).2.2 = p.1 := by
    intro p hp
    obtain ⟨hg, hab⟩ := Finset.mem_sigma.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hda : Nat.gcd p.2.1 p.2.2 ∣ p.2.1 := Nat.gcd_dvd_left _ _
    have hdb : Nat.gcd p.2.1 p.2.2 ∣ p.2.2 := Nat.gcd_dvd_right _ _
    have hlcm_dvd : Nat.lcm p.2.1 p.2.2 ∣ p.1 :=
      Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    have hlcm_eq : Nat.gcd p.2.1 p.2.2 * (p.2.1 / Nat.gcd p.2.1 p.2.2) * (p.2.2 / Nat.gcd p.2.1 p.2.2) =
        Nat.lcm p.2.1 p.2.2 := by
      have h1 : Nat.gcd p.2.1 p.2.2 * (p.2.1 / Nat.gcd p.2.1 p.2.2) = p.2.1 := Nat.mul_div_cancel' hda
      have h2 := Nat.gcd_mul_lcm p.2.1 p.2.2
      have hgd_pos : 0 < Nat.gcd p.2.1 p.2.2 := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors ha)
      rw [h1]
      apply Nat.eq_of_mul_eq_mul_left hgd_pos
      calc Nat.gcd p.2.1 p.2.2 * (p.2.1 * (p.2.2 / Nat.gcd p.2.1 p.2.2))
          = p.2.1 * (Nat.gcd p.2.1 p.2.2 * (p.2.2 / Nat.gcd p.2.1 p.2.2)) := by ring
        _ = p.2.1 * p.2.2 := by rw [Nat.mul_div_cancel' hdb]
        _ = Nat.gcd p.2.1 p.2.2 * Nat.lcm p.2.1 p.2.2 := h2.symm
    dsimp [φ]
    rw [hlcm_eq, Nat.mul_div_cancel' hlcm_dvd]
  have hinj : Set.InjOn φ (S : Set _) := by
    intro p1 hp1 p2 hp2 hEq
    have h1 := hprod_eq p1 hp1
    have h2 := hprod_eq p2 hp2
    have hg_eq : p1.1 = p2.1 := by rw [← h1, ← h2, hEq]
    have hd_eq : Nat.gcd p1.2.1 p1.2.2 = Nat.gcd p2.2.1 p2.2.2 := congrArg (fun x => x.1.1) hEq
    have hv_eq : p1.2.1 / Nat.gcd p1.2.1 p1.2.2 = p2.2.1 / Nat.gcd p2.2.1 p2.2.2 := congrArg (fun x => x.1.2) hEq
    have hw_eq : p1.2.2 / Nat.gcd p1.2.1 p1.2.2 = p2.2.2 / Nat.gcd p2.2.1 p2.2.2 := congrArg (fun x => x.2.1) hEq
    have ha_eq : p1.2.1 = p2.2.1 := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p1.2.1 p1.2.2),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left p2.2.1 p2.2.2), hv_eq, hd_eq]
    have hb_eq : p1.2.2 = p2.2.2 := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p1.2.1 p1.2.2),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_right p2.2.1 p2.2.2), hw_eq, hd_eq]
    cases p1 with | mk g1 ab1 =>
    cases p2 with | mk g2 ab2 =>
    cases ab1; cases ab2; simp_all
  have hsub : S.image φ ⊆ T := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hg, hab⟩ := Finset.mem_sigma.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hg1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hg).1
    have hgN : p.1 ≤ N := (Finset.mem_Icc.mp hg).2
    have hapos : 0 < p.2.1 := Nat.pos_of_mem_divisors ha
    have hbpos : 0 < p.2.2 := Nat.pos_of_mem_divisors hb
    have hdpos : 0 < Nat.gcd p.2.1 p.2.2 := Nat.gcd_pos_of_pos_left _ hapos
    have hprod := hprod_eq p hp
    have hvpos : 0 < p.2.1 / Nat.gcd p.2.1 p.2.2 :=
      Nat.div_pos (Nat.le_of_dvd hapos (Nat.gcd_dvd_left _ _)) hdpos
    have hwpos : 0 < p.2.2 / Nat.gcd p.2.1 p.2.2 :=
      Nat.div_pos (Nat.le_of_dvd hbpos (Nat.gcd_dvd_right _ _)) hdpos
    have hlcm_pos : 0 < Nat.lcm p.2.1 p.2.2 := Nat.lcm_pos hapos hbpos
    have hlcm_le : Nat.lcm p.2.1 p.2.2 ≤ p.1 :=
      Nat.le_of_dvd (by omega) (Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb))
    have hzpos : 0 < p.1 / Nat.lcm p.2.1 p.2.2 := Nat.div_pos hlcm_le hlcm_pos
    have hdle : Nat.gcd p.2.1 p.2.2 ≤ N :=
      ((Nat.le_of_dvd hapos (Nat.gcd_dvd_left _ _)).trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ha))).trans hgN
    have hvle : p.2.1 / Nat.gcd p.2.1 p.2.2 ≤ N :=
      ((Nat.div_le_self _ _).trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ha))).trans hgN
    have hwle : p.2.2 / Nat.gcd p.2.1 p.2.2 ≤ N :=
      ((Nat.div_le_self _ _).trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hb))).trans hgN
    have hzle : p.1 / Nat.lcm p.2.1 p.2.2 ≤ N := (Nat.div_le_self _ _).trans hgN
    dsimp [φ]
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩,
      Finset.mem_Icc.mpr ⟨hvpos, hvle⟩⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hwpos, hwle⟩,
      Finset.mem_Icc.mpr ⟨hzpos, hzle⟩⟩⟩
  have hLHS : ∑ g ∈ I, ((g.divisors.card : ℝ) ^ 2) / (g : ℝ) =
      ∑ p ∈ S, (1 : ℝ) / ((φ p).1.1 : ℝ) * ((1 : ℝ) / ((φ p).1.2 : ℝ)) *
        ((1 : ℝ) / ((φ p).2.1 : ℝ) * ((1 : ℝ) / ((φ p).2.2 : ℝ))) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hconst : ∑ ab ∈ g.divisors ×ˢ g.divisors,
        (1 : ℝ) / ((φ ⟨g, ab⟩).1.1 : ℝ) * ((1 : ℝ) / ((φ ⟨g, ab⟩).1.2 : ℝ)) *
          ((1 : ℝ) / ((φ ⟨g, ab⟩).2.1 : ℝ) * ((1 : ℝ) / ((φ ⟨g, ab⟩).2.2 : ℝ))) =
        ∑ _ab ∈ g.divisors ×ˢ g.divisors, (1 : ℝ) / (g : ℝ) := by
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hp : (⟨g, ab⟩ : Σ g : ℕ, ℕ × ℕ) ∈ S := Finset.mem_sigma.mpr ⟨hg, hab⟩
      have hpr : (((φ ⟨g, ab⟩).1.1 : ℝ) * ((φ ⟨g, ab⟩).1.2 : ℝ) *
          ((φ ⟨g, ab⟩).2.1 : ℝ) * ((φ ⟨g, ab⟩).2.2 : ℝ)) = (g : ℝ) := by
        exact_mod_cast hprod_eq ⟨g, ab⟩ hp
      rw [← hpr]; ring
    rw [hconst, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    push_cast; ring
  have hRHS : (∑ a ∈ I, (1 : ℝ) / (a : ℝ)) ^ 4 =
      ∑ x ∈ T, (1 : ℝ) / (x.1.1 : ℝ) * ((1 : ℝ) / (x.1.2 : ℝ)) *
        ((1 : ℝ) / (x.2.1 : ℝ) * ((1 : ℝ) / (x.2.2 : ℝ))) := by
    have hsq : (∑ a ∈ I, (1 : ℝ) / (a : ℝ)) ^ 2 =
        ∑ y ∈ I ×ˢ I, (1 : ℝ) / (y.1 : ℝ) * ((1 : ℝ) / (y.2 : ℝ)) := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
  have hsum_img : ∑ x ∈ S.image φ, (1 : ℝ) / (x.1.1 : ℝ) * ((1 : ℝ) / (x.1.2 : ℝ)) *
        ((1 : ℝ) / (x.2.1 : ℝ) * ((1 : ℝ) / (x.2.2 : ℝ))) =
      ∑ p ∈ S, (1 : ℝ) / ((φ p).1.1 : ℝ) * ((1 : ℝ) / ((φ p).1.2 : ℝ)) *
        ((1 : ℝ) / ((φ p).2.1 : ℝ) * ((1 : ℝ) / ((φ p).2.2 : ℝ))) :=
    Finset.sum_image (fun a ha b hb h => hinj ha hb h)
  rw [hLHS, hRHS, ← hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Number of `k`-tuples in `(Icc 1 m)^k` with product `m` is at most `τ(m)^(k - 1)`. -/
theorem card_prod_eq_le_divisor_pow :
    ∀ (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m),
      ((Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 m)).filter
        (fun f : Fin k → ℕ => ∏ i : Fin k, f i = m)).card ≤ m.divisors.card ^ (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro m hm
    cases k with
    | zero =>
      -- k = 1: unique tuple fun _ => m
      simp only [Nat.add_sub_cancel, pow_zero]
      refine Finset.card_le_one.mpr fun f hf g hg => ?_
      have hf' := (Finset.mem_filter.mp hf).2
      have hg' := (Finset.mem_filter.mp hg).2
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simpa using hf'.trans hg'.symm
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      -- Split off the last coordinate f (Fin.last (k'+1)) = d | m
      let S := (Fintype.piFinset (fun _ : Fin (k' + 2) => Finset.Icc 1 m)).filter
        (fun f => ∏ i : Fin (k' + 2), f i = m)
      have hpart : S.card = ∑ d ∈ m.divisors, (S.filter (fun f => f (Fin.last (k' + 1)) = d)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext f
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hf
            have hprod := (Finset.mem_filter.mp hf).2
            have hdvd : f (Fin.last (k' + 1)) ∣ m := by
              rw [← hprod, Fin.prod_univ_castSucc]
              exact dvd_mul_left _ _
            exact ⟨f (Fin.last (k' + 1)), Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hf, rfl⟩
          · rintro ⟨_, _, hf, _⟩; exact hf
        · intro d1 _ d2 _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_filter]
          intro f _ h1 h2; exact hne (h1.symm.trans h2)
      rw [hpart]
      have hterm : ∀ d ∈ m.divisors,
          (S.filter (fun f => f (Fin.last (k' + 1)) = d)).card ≤ m.divisors.card ^ k' := by
        intro d hd
        have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        have hqpos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
        let Tq := (Fintype.piFinset (fun _ : Fin (k' + 1) => Finset.Icc 1 (m / d))).filter
          (fun g : Fin (k' + 1) → ℕ => ∏ i, g i = m / d)
        let proj : (Fin (k' + 2) → ℕ) → (Fin (k' + 1) → ℕ) := fun f i => f i.castSucc
        have hsub : (S.filter (fun f => f (Fin.last (k' + 1)) = d)).image proj ⊆ Tq := by
          intro g hg
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
          obtain ⟨hfS, hflast⟩ := Finset.mem_filter.mp hf
          obtain ⟨hfpi, hfprod⟩ := Finset.mem_filter.mp hfS
          rw [Fin.prod_univ_castSucc, hflast] at hfprod
          have hgprod : ∏ i : Fin (k' + 1), proj f i = m / d := by
            have := congrArg (· / d) hfprod
            simpa [proj, Nat.mul_div_cancel _ hdpos] using this
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hgprod⟩
          have hfi1 : 1 ≤ proj f i := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hfpi i.castSucc)).1
          have hfidvd : proj f i ∣ m / d := by
            rw [← hgprod]
            exact Finset.dvd_prod_of_mem (fun j => proj f j) (Finset.mem_univ i)
          exact Finset.mem_Icc.mpr ⟨hfi1, Nat.le_of_dvd hqpos hfidvd⟩
        have hinj : Set.InjOn proj ((S.filter (fun f => f (Fin.last (k' + 1)) = d)) : Set _) := by
          intro f1 hf1 f2 hf2 hEq
          have hlast1 := (Finset.mem_filter.mp hf1).2
          have hlast2 := (Finset.mem_filter.mp hf2).2
          ext i
          refine Fin.lastCases ?_ ?_ i
          · exact hlast1.trans hlast2.symm
          · intro j; exact congrFun hEq j
        have hcard_le : (S.filter (fun f => f (Fin.last (k' + 1)) = d)).card ≤ Tq.card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub
        have hih := ih hk1 (m / d) hqpos
        have hdiv_mono : (m / d).divisors.card ≤ m.divisors.card := by
          refine Finset.card_le_card fun x hx => ?_
          have hxdvd : x ∣ m / d := Nat.dvd_of_mem_divisors hx
          exact Nat.mem_divisors.mpr ⟨hxdvd.trans (Nat.div_dvd_of_dvd hdvd), by omega⟩
        calc (S.filter (fun f => f (Fin.last (k' + 1)) = d)).card
            ≤ Tq.card := hcard_le
          _ ≤ (m / d).divisors.card ^ (k' + 1 - 1) := hih
          _ ≤ m.divisors.card ^ k' := by
              rw [Nat.add_sub_cancel]
              exact Nat.pow_le_pow_left hdiv_mono k'
      calc ∑ d ∈ m.divisors, (S.filter (fun f => f (Fin.last (k' + 1)) = d)).card
          ≤ ∑ _d ∈ m.divisors, m.divisors.card ^ k' := Finset.sum_le_sum hterm
        _ = m.divisors.card * m.divisors.card ^ k' := by rw [Finset.sum_const, smul_eq_mul]
        _ = m.divisors.card ^ (k' + 2 - 1) := by rw [show k' + 2 - 1 = k' + 1 by omega, pow_succ']

/-- Elementary `L¹` bound for the one-sided Dirichlet kernel `D_H(θ) = ∑_{h=0}^H e(-h θ)`. -/
theorem dirichlet_kernel_L1 (H : ℕ) :
    ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ‖∑ h ∈ Finset.range (H + 1),
        Complex.exp (-((2 * Real.pi * (h : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      1 + Real.log ((H : ℝ) + 1) := by
  let D : ℝ → ℂ := fun θ =>
    ∑ h ∈ Finset.range (H + 1),
      Complex.exp (-((2 * Real.pi * (h : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hDcont : Continuous D := by dsimp [D]; fun_prop
  have hDncont : Continuous (fun θ => ‖D θ‖) := hDcont.norm
  have heven : ∀ θ : ℝ, ‖D (-θ)‖ = ‖D θ‖ := by
    intro θ
    have hconj : D (-θ) = starRingEnd ℂ (D θ) := by
      dsimp [D]
      rw [map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Complex.exp_conj]
      congr 1; simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [hconj, Complex.norm_conj]
  have hsym : ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖D θ‖ =
      2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), ‖D θ‖ := by
    have h1 : ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖D θ‖ =
        (∫ θ in (-1 / 2 : ℝ)..(0 : ℝ), ‖D θ‖) + ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), ‖D θ‖ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hDncont.intervalIntegrable _ _) (hDncont.intervalIntegrable _ _)).symm
    have h2 : ∫ θ in (-1 / 2 : ℝ)..(0 : ℝ), ‖D θ‖ = ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), ‖D θ‖ := by
      have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
      rw [hneg]
      calc ∫ θ in -(1 / 2 : ℝ)..(0 : ℝ), ‖D θ‖
          = ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), ‖D (-θ)‖ := by
              have hcomp := intervalIntegral.integral_comp_neg (f := fun θ => ‖D θ‖) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
              simpa using hcomp.symm
        _ = ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), ‖D θ‖ :=
              intervalIntegral.integral_congr fun θ _ => heven θ
    linarith
  rw [hsym]
  set c : ℝ := 1 / (2 * ((H : ℝ) + 1))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le : c ≤ 1 / 2 := by
    dsimp [c]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) H]
  have hsplit : ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), ‖D θ‖ =
      (∫ θ in (0 : ℝ)..c, ‖D θ‖) + ∫ θ in c..(1 / 2 : ℝ), ‖D θ‖ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hDncont.intervalIntegrable 0 c) (hDncont.intervalIntegrable c (1 / 2))).symm
  rw [hsplit]
  have hpart1 : ∫ θ in (0 : ℝ)..c, ‖D θ‖ ≤ 1 / 2 := by
    have hbd : ∀ θ ∈ Set.Icc (0 : ℝ) c, ‖D θ‖ ≤ (H : ℝ) + 1 := by
      intro θ _
      dsimp [D]
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ h ∈ Finset.range (H + 1),
          ‖Complex.exp (-((2 * Real.pi * (h : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        intro h _
        rw [show -((2 * Real.pi * (h : ℝ) * θ : ℝ) : ℂ) * Complex.I =
            ((-(2 * Real.pi * (h : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; rfl
    calc ∫ θ in (0 : ℝ)..c, ‖D θ‖
        ≤ ∫ _θ in (0 : ℝ)..c, ((H : ℝ) + 1) :=
          intervalIntegral.integral_mono_on hc_pos.le (hDncont.intervalIntegrable _ _)
            intervalIntegrable_const hbd
      _ = c * ((H : ℝ) + 1) := by simp [intervalIntegral.integral_const]; ring
      _ = 1 / 2 := by dsimp [c]; field_simp [show (H : ℝ) + 1 ≠ 0 by positivity]
  have hpart2 : ∫ θ in c..(1 / 2 : ℝ), ‖D θ‖ ≤ (1 / 2 : ℝ) * Real.log ((H : ℝ) + 1) := by
    have hbd : ∀ θ ∈ Set.Icc c (1 / 2 : ℝ), ‖D θ‖ ≤ 1 / (2 * θ) := by
      intro θ hθ
      have hθ0 : 0 < θ := hc_pos.trans_le hθ.1
      have hθhalf : θ ≤ 1 / 2 := hθ.2
      let z : ℂ := Complex.exp (-((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = 1 := by
        dsimp [z]
        rw [show -((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I =
            ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hz_sub : ‖z - 1‖ = 2 * Real.sin (Real.pi * θ) := by
        have hsin_nn : 0 ≤ Real.sin (Real.pi * θ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        have hsq : ‖z - 1‖ ^ 2 = (2 * Real.sin (Real.pi * θ)) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have hre : (z - 1).re = Real.cos (2 * Real.pi * θ) - 1 := by
            rw [Complex.sub_re, Complex.one_re]
            dsimp [z]
            rw [show -((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I =
                ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_ofReal_mul_I_re, Real.cos_neg]
          have him : (z - 1).im = -Real.sin (2 * Real.pi * θ) := by
            rw [Complex.sub_im, Complex.one_im, sub_zero]
            dsimp [z]
            rw [show -((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I =
                ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_ofReal_mul_I_im, Real.sin_neg]
          rw [hre, him]
          have hcos2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
            rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul']
            linarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
          have hsin2 : Real.sin (2 * Real.pi * θ) = 2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) := by
            rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.sin_two_mul]
          rw [hcos2, hsin2]
          nlinarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
        nlinarith [norm_nonneg (z - 1), hsin_nn]
      have hsin_lb : 2 * θ ≤ Real.sin (Real.pi * θ) := by
        have h1 := Real.mul_le_sin (x := Real.pi * θ) (by positivity) (by nlinarith [Real.pi_pos])
        have : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp [Real.pi_pos.ne']
        linarith
      have hzne : z ≠ 1 := by
        intro h
        have h0 : ‖z - 1‖ = 0 := by rw [h, sub_self, norm_zero]
        linarith [hz_sub, hsin_lb, hθ0]
      have hD_geom : D θ = (z ^ (H + 1) - 1) / (z - 1) := by
        have hpow : ∀ h : ℕ,
            Complex.exp (-((2 * Real.pi * (h : ℝ) * θ : ℝ) : ℂ) * Complex.I) = z ^ h := by
          intro h
          dsimp [z]
          rw [← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        dsimp [D]
        simp_rw [hpow]
        exact geom_sum_eq hzne (H + 1)
      rw [hD_geom, norm_div, hz_sub]
      have hnum : ‖z ^ (H + 1) - 1‖ ≤ 2 := by
        calc ‖z ^ (H + 1) - 1‖ ≤ ‖z ^ (H + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖z‖ ^ (H + 1) + 1 := by rw [norm_pow, norm_one]
          _ = 2 := by rw [hz_norm, one_pow]; norm_num
      have hden : 4 * θ ≤ 2 * Real.sin (Real.pi * θ) := by linarith
      calc ‖z ^ (H + 1) - 1‖ / (2 * Real.sin (Real.pi * θ))
          ≤ 2 / (4 * θ) := div_le_div₀ (by norm_num) hnum (by positivity) hden
        _ = 1 / (2 * θ) := by ring
    have hcont_rhs : ContinuousOn (fun θ : ℝ => 1 / (2 * θ)) (Set.Icc c (1 / 2)) := by
      intro θ hθ
      refine ContinuousAt.continuousWithinAt ?_
      have hθ0 : 2 * θ ≠ 0 := by linarith [hc_pos.trans_le hθ.1]
      exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) hθ0
    have hint_inv : ∫ θ in c..(1 / 2 : ℝ), 1 / (2 * θ) = (1 / 2 : ℝ) * Real.log ((H : ℝ) + 1) := by
      have hrew : ∀ θ : ℝ, 1 / (2 * θ) = (1 / 2 : ℝ) * θ⁻¹ := fun θ => by ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos hc_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      congr 1
      dsimp [c]
      congr 1; field_simp [show (H : ℝ) + 1 ≠ 0 by positivity]
    calc ∫ θ in c..(1 / 2 : ℝ), ‖D θ‖
        ≤ ∫ θ in c..(1 / 2 : ℝ), 1 / (2 * θ) :=
          intervalIntegral.integral_mono_on hc_le (hDncont.intervalIntegrable _ _)
            (hcont_rhs.intervalIntegrable_of_Icc hc_le) hbd
      _ = (1 / 2 : ℝ) * Real.log ((H : ℝ) + 1) := hint_inv
  linarith

end
end F2Ae58Part1

-- === part2_chars.lean ===
open scoped BigOperators ArithmeticFunction.Moebius Classical
open Finset Complex

namespace F2Ae58Part2
open F2Ae58Common

noncomputable section

lemma sum_natCast_range_eq_zmod {R : Type*} [AddCommMonoid R] {q : ℕ} [NeZero q]
    (f : ZMod q → R) :
    ∑ a ∈ Finset.range q, f (a : ZMod q) = ∑ z : ZMod q, f z := by
  refine Finset.sum_bij (fun a _ => (a : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hEq
    have h := congrArg ZMod.val hEq
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using h
  · intro z _
    exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩

lemma sum_range_blocks {R : Type*} [AddCommMonoid R] (d f : ℕ) (F : ℕ → R) :
    ∑ x ∈ Finset.range (d * f), F x = ∑ j ∈ Finset.range f, ∑ a ∈ Finset.range d, F (d * j + a) := by
  induction f with
  | zero => simp
  | succ f ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma stdAddChar_nat_fraction {q : ℕ} [NeZero q] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod q) = addPhase ((k : ℝ) / q) := by
  rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
  dsimp [addPhase, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex]
  congr 1; push_cast; ring

lemma stdAddChar_mul_nat_fraction {q : ℕ} [NeZero q] (k a : ℕ) :
    ZMod.stdAddChar ((k : ZMod q) * (a : ZMod q)) = addPhase ((k : ℝ) * a / q) := by
  rw [← Nat.cast_mul, stdAddChar_nat_fraction, Nat.cast_mul]

lemma sum_phase_fraction_eq_if_dvd {q : ℕ} [NeZero q] (k : ℕ) :
    (∑ a ∈ Finset.range q, addPhase ((k : ℝ) * a / q)) = if q ∣ k then (q : ℂ) else 0 := by
  simp_rw [← stdAddChar_mul_nat_fraction]
  rw [sum_natCast_range_eq_zmod (fun z => ZMod.stdAddChar ((k : ZMod q) * z))]
  simp_rw [mul_comm (k : ZMod q)]
  rw [AddChar.sum_mulShift (k : ZMod q) (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  have zeroIff : (k : ZMod q) = 0 ↔ q ∣ k := by rw [ZMod.natCast_eq_zero_iff]
  by_cases divides : q ∣ k
  · simp [divides, zeroIff.mpr divides]
  · have nonzero : (k : ZMod q) ≠ 0 := fun zero => divides (zeroIff.mp zero)
    simp [divides, nonzero]

lemma gaussSum_as_fraction_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod d)) =
      ∑ a ∈ Finset.range d, χ (a : ZMod d) * addPhase ((k : ℝ) * a / d) := by
  unfold gaussSum
  rw [← sum_natCast_range_eq_zmod]
  simp_rw [AddChar.mulShift_apply, stdAddChar_mul_nat_fraction]

lemma lift_gaussSum {d f : ℕ} [NeZero d] [NeZero f]
    (χ : DirichletCharacter ℂ d) (k : ℕ) :
    (∑ u ∈ Finset.range (d * f), χ (u : ZMod d) * addPhase ((k : ℝ) * u / ((d : ℝ) * f))) =
      if f ∣ k then (f : ℂ) * gaussSum χ (ZMod.stdAddChar.mulShift ((k / f : ℕ) : ZMod d)) else 0 := by
  have dNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have fNonzero : (f : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne f
  rw [sum_range_blocks, Finset.sum_comm]
  have liftEntry (a j : ℕ) :
      χ ((d * j + a : ℕ) : ZMod d) * addPhase ((k : ℝ) * (d * j + a : ℕ) / ((d : ℝ) * f)) =
        (χ (a : ZMod d) * addPhase ((k : ℝ) * a / ((d : ℝ) * f))) *
          addPhase ((k : ℝ) * j / f) := by
    have angle : (k : ℝ) * (d * j + a : ℕ) / ((d : ℝ) * f) =
        (k : ℝ) * a / ((d : ℝ) * f) + (k : ℝ) * j / f := by
      push_cast; field_simp; ring
    rw [angle, addPhase_add, ← mul_assoc]
    have same : ((d * j + a : ℕ) : ZMod d) = (a : ZMod d) := by push_cast; simp
    rw [same]
  simp_rw [liftEntry, ← Finset.mul_sum, sum_phase_fraction_eq_if_dvd]
  by_cases divisible : f ∣ k
  · simp only [if_pos divisible, ← Finset.sum_mul, gaussSum_as_fraction_sum]
    rw [mul_comm _ (f : ℂ)]
    apply congrArg (fun z : ℂ => (f : ℂ) * z)
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : (k : ℝ) = ((k / f : ℕ) : ℝ) * f := by
      exact_mod_cast (Nat.div_mul_cancel divisible).symm
    have sameAngle : (k : ℝ) * a / ((d : ℝ) * f) = (((k / f : ℕ) : ℝ)) * a / d := by
      conv_lhs => rw [h]
      field_simp
    rw [sameAngle]
  · simp [divisible]

lemma moebius_coprime_indicator {M : ℕ} (MPositive : 0 < M) (u : ℕ) :
    (∑ e ∈ M.divisors.filter (fun e => e ∣ u), (μ e : ℂ)) =
      if u.Coprime M then (1 : ℂ) else 0 := by
  let g := u.gcd M
  have gPositive : 0 < g := Nat.gcd_pos_of_pos_right u MPositive
  have divisorsEquality : M.divisors.filter (fun e => e ∣ u) = g.divisors := by
    ext e
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨eDividesM, _⟩, eDividesU⟩
      exact ⟨Nat.dvd_gcd eDividesU eDividesM, gPositive.ne'⟩
    · rintro ⟨eDividesG, _⟩
      exact ⟨⟨eDividesG.trans (Nat.gcd_dvd_right u M), MPositive.ne'⟩,
        eDividesG.trans (Nat.gcd_dvd_left u M)⟩
  have convolution : (∑ e ∈ g.divisors, μ e) = (1 : ArithmeticFunction ℤ) g := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply (f := μ), ArithmeticFunction.moebius_mul_coe_zeta]
  rw [divisorsEquality, ← Int.cast_sum, convolution]
  change (((1 : ArithmeticFunction ℤ) g : ℤ) : ℂ) = if g = 1 then (1 : ℂ) else 0
  by_cases one : g = 1
  · simp [one, ArithmeticFunction.one_apply]
  · simp [one, ArithmeticFunction.one_apply]

lemma changeLevel_nat_indicator {d M : ℕ} (dDivides : d ∣ M) (χ : DirichletCharacter ℂ d)
    (u : ℕ) : DirichletCharacter.changeLevel dDivides χ (u : ZMod M) =
      (if u.Coprime M then (1 : ℂ) else 0) * χ (u : ZMod d) := by
  by_cases coprime : u.Coprime M
  · rw [if_pos coprime, one_mul]
    have same := DirichletCharacter.changeLevel_eq_cast_of_dvd χ dDivides (ZMod.unitOfCoprime u coprime)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast dDivides] at same
    exact same
  · rw [if_neg coprime, zero_mul]
    exact MulChar.map_nonunit _ (fun unit => coprime ((ZMod.isUnit_iff_coprime u M).mp unit))

lemma sum_filter_dvd_range {R : Type*} [AddCommMonoid R] {e M : ℕ}
    (ePositive : 0 < e) (eDivides : e ∣ M) (F : ℕ → R) :
    (∑ u ∈ (Finset.range M).filter (fun u => e ∣ u), F u) = ∑ v ∈ Finset.range (M / e), F (e * v) := by
  have quotient : e * (M / e) = M := Nat.mul_div_cancel' eDivides
  symm
  apply Finset.sum_bij (s := Finset.range (M / e)) (t := (Finset.range M).filter (fun u => e ∣ u))
    (fun v _ => e * v)
  · intro v vMember
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right e v⟩
    rw [← quotient]
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp vMember) ePositive
  · intro v _ w _ eq
    exact Nat.eq_of_mul_eq_mul_left ePositive eq
  · intro u uMember
    obtain ⟨uRange, v, h⟩ := Finset.mem_filter.mp uMember
    refine ⟨v, Finset.mem_range.mpr ?_, h.symm⟩
    have prodLt : e * v < e * (M / e) := h ▸ quotient.symm ▸ Finset.mem_range.mp uRange
    exact Nat.lt_of_mul_lt_mul_left prodLt
  · intro _ _; rfl

/-- Standard norm bound for an induced Gauss sum: `‖τ(changeLevel hr χ)‖ ≤ √r` when `χ` is primitive mod `r`. -/
theorem norm_induced_gaussSum_le {r q : ℕ} [NeZero r] [NeZero q] (hr : r ∣ q)
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    ‖gaussSum (DirichletCharacter.changeLevel hr χ) ZMod.stdAddChar‖ ≤ Real.sqrt (r : ℝ) := by
  have hsum : gaussSum (DirichletCharacter.changeLevel hr χ) ZMod.stdAddChar =
      ∑ e ∈ q.divisors, (μ e : ℂ) * χ (e : ZMod r) *
        (∑ v ∈ Finset.range (q / e), χ (v : ZMod r) * addPhase ((1 : ℝ) * v / ((q / e : ℕ) : ℝ))) := by
    have h1 := gaussSum_as_fraction_sum (DirichletCharacter.changeLevel hr χ) 1
    simp only [Nat.cast_one, AddChar.mulShift_one] at h1
    rw [h1]
    calc ∑ u ∈ Finset.range q, DirichletCharacter.changeLevel hr χ (u : ZMod q) *
            addPhase ((1 : ℝ) * u / q)
        = ∑ u ∈ Finset.range q, ∑ e ∈ q.divisors.filter (fun e => e ∣ u),
            (μ e : ℂ) * (χ (u : ZMod r) * addPhase ((1 : ℝ) * u / q)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [changeLevel_nat_indicator, ← moebius_coprime_indicator (NeZero.pos q), mul_assoc, Finset.sum_mul]
      _ = ∑ e ∈ q.divisors, ∑ u ∈ (Finset.range q).filter (fun u => e ∣ u),
            (μ e : ℂ) * (χ (u : ZMod r) * addPhase ((1 : ℝ) * u / q)) := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun e he => ?_
          have eDivides := (Nat.mem_divisors.mp he).1
          have ePositive := Nat.pos_of_mem_divisors he
          have eNonzero : (e : ℝ) ≠ 0 := by exact_mod_cast ePositive.ne'
          have qNonzero : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
          have qPos : 0 < q / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) eDivides) ePositive
          have quotEq : (q : ℝ) = e * ((q / e : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' eDivides).symm
          rw [sum_filter_dvd_range ePositive eDivides, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          have scales : (1 : ℝ) * (e * v : ℕ) / q = (1 : ℝ) * v / ((q / e : ℕ) : ℝ) := by
            push_cast; rw [quotEq]; field_simp
          rw [scales, Nat.cast_mul, map_mul]; ring
  rw [hsum]
  -- Only e = q / r can be nonzero in the sum
  have hsingle : ∀ e ∈ q.divisors, e ≠ q / r →
      (μ e : ℂ) * χ (e : ZMod r) *
        (∑ v ∈ Finset.range (q / e), χ (v : ZMod r) * addPhase ((1 : ℝ) * v / ((q / e : ℕ) : ℝ))) = 0 := by
    intro e he hne
    by_cases hcop : e.Coprime r
    · have eDivides := (Nat.mem_divisors.mp he).1
      have ePos := Nat.pos_of_mem_divisors he
      have qPos : 0 < q / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) eDivides) ePos
      have joint : e * r ∣ q := hcop.mul_dvd_of_dvd_of_dvd eDivides hr
      have rDiv : r ∣ q / e := (Nat.dvd_div_iff_mul_dvd eDivides).mpr (by simpa [mul_comm] using joint)
      set f := q / e / r
      have hfPos : 0 < f := Nat.div_pos (Nat.le_of_dvd qPos rDiv) (NeZero.pos r)
      have hfFac : r * f = q / e := Nat.mul_div_cancel' rDiv
      letI : NeZero f := ⟨hfPos.ne'⟩
      have hnot1 : ¬ (f ∣ 1) := by
        intro hf1
        have hf_eq : f = 1 := Nat.eq_one_of_dvd_one hf1
        have heq : e * r = q := by
          calc e * r = e * (r * f) := by rw [hf_eq, mul_one]
            _ = e * (q / e) := by rw [hfFac]
            _ = q := Nat.mul_div_cancel' eDivides
        exact hne (by rw [← heq, Nat.mul_div_cancel _ (NeZero.pos r)])
      have hlift := lift_gaussSum (d := r) (f := f) χ 1
      rw [if_neg hnot1] at hlift
      have hinner : ∑ v ∈ Finset.range (q / e), χ (v : ZMod r) * addPhase ((1 : ℝ) * v / ((q / e : ℕ) : ℝ)) = 0 := by
        rw [← hfFac]
        simpa only [Nat.cast_one, Nat.cast_mul] using hlift
      rw [hinner, mul_zero]
    · have hzero : χ (e : ZMod r) = 0 :=
        MulChar.map_nonunit _ (fun hu => hcop ((ZMod.isUnit_iff_coprime e r).mp hu))
      rw [hzero, mul_zero, zero_mul]
  rw [Finset.sum_eq_single_of_mem (q / r) (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hr, NeZero.ne q⟩) hsingle]
  rw [Nat.div_div_self hr (NeZero.ne q)]
  have hgs := gaussSum_as_fraction_sum χ 1
  simp only [Nat.cast_one, AddChar.mulShift_one] at hgs
  rw [← hgs, norm_mul, norm_mul, DirichletCharacter.norm_gaussSum_stdAddChar hχ]
  have hmu : ‖(μ (q / r) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q / r)
  have hchi : ‖χ ((q / r : ℕ) : ZMod r)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have h1 : ‖(μ (q / r) : ℂ)‖ * ‖χ ((q / r : ℕ) : ZMod r)‖ ≤ 1 := by
    calc ‖(μ (q / r) : ℂ)‖ * ‖χ ((q / r : ℕ) : ZMod r)‖
        ≤ 1 * 1 := mul_le_mul hmu hchi (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) h1

/-- Parseval on `(ZMod q)ˣ` via `MultiplicativeLargeSieve_aux.charParseval_normSq`. -/
lemma units_parseval_sq (q : ℕ) [NeZero q] (F : (ZMod q)ˣ → ℂ) :
    ∑ a : (ZMod q)ˣ, ‖F a‖ ^ 2 =
      ((q.totient : ℝ)⁻¹) *
        ∑ χ : DirichletCharacter ℂ q, ‖∑ a : (ZMod q)ˣ, F a * star (χ (a : ZMod q))‖ ^ 2 := by
  have h := Conjectures.Goldbach.MultiplicativeLargeSieve_aux.charParseval_normSq
    (fun a : (ZMod q)ˣ => star (F a))
  have hphi : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : (Fintype.card (ZMod q)ˣ : ℝ) = (q.totient : ℝ) := by
    exact_mod_cast ZMod.card_units_eq_totient q
  have hL : ∑ χ : DirichletCharacter ℂ q, ‖∑ a : (ZMod q)ˣ, F a * star (χ (a : ZMod q))‖ ^ 2 =
      ∑ χ : DirichletCharacter ℂ q, ‖∑ a : (ZMod q)ˣ, star (F a) * χ (a : ZMod q)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hconj : star (∑ a : (ZMod q)ˣ, F a * star (χ (a : ZMod q))) =
        ∑ a : (ZMod q)ˣ, star (F a) * χ (a : ZMod q) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul', star_star]
    rw [← norm_star, hconj]
  have hR : ∑ a : (ZMod q)ˣ, ‖star (F a)‖ ^ 2 = ∑ a : (ZMod q)ˣ, ‖F a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => by rw [norm_star]
  have h' : ∑ χ : DirichletCharacter ℂ q, ‖∑ a : (ZMod q)ˣ, star (F a) * χ (a : ZMod q)‖ ^ 2 =
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖star (F a)‖ ^ 2 := by
    have h0 := h
    dsimp only [Conjectures.Goldbach.MultiplicativeLargeSieve_aux.unitCharSum] at h0
    have hU : (@Finset.univ (ZMod q)ˣ _) =
        (@Finset.univ (ZMod q)ˣ (Conjectures.Goldbach.MultiplicativeLargeSieve_aux.unitFintype q)) := by
      ext x; simp
    simpa only [hU] using h0
  rw [hL, h', hR, inv_mul_cancel_left₀ hphi.ne']

/-- Reindex coprime residues in `Finset.range q` to `(ZMod q)ˣ`. -/
lemma sum_coprime_eq_sum_units {M : Type*} [AddCommMonoid M] (q : ℕ) [NeZero q] (f : ℕ → M)
    (hf : ∀ a b : ℕ, (a : ZMod q) = (b : ZMod q) → f a = f b) :
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f a =
      ∑ u : (ZMod q)ˣ, f (u : ZMod q).val := by
  refine Finset.sum_bij (fun a ha => ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hEq
    have hval := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q).val) hEq
    simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] using hval
  · intro u _
    have hcop : (u : ZMod q).val.Coprime q := by
      have hu : IsUnit (((u : ZMod q).val : ℕ) : ZMod q) := by
        rw [ZMod.natCast_zmod_val]; exact u.isUnit
      exact (ZMod.isUnit_iff_coprime _ _).mp hu
    refine ⟨(u : ZMod q).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hcop⟩, ?_⟩
    ext; simp [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · intro a ha
    apply hf
    simp [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

/-- Exact fiber evaluation of `∑_{u : (ZMod q)ˣ} e(k * u / q₁) * star ((changeLevel hqstar χstar) u)`
for `q₁ ∣ q`, `qstar ∣ q`, primitive `χstar (mod qstar)`, and `k` coprime to `q₁`. -/
theorem fiber_character_sum_prim {q q₁ qstar : ℕ} [NeZero q] [NeZero q₁] [NeZero qstar]
    (hq₁ : q₁ ∣ q) (hqstar : qstar ∣ q)
    (χstar : DirichletCharacter ℂ qstar) (hχstar : χstar.IsPrimitive)
    {k : ℕ} (hk : k.Coprime q₁) :
    (∑ u : (ZMod q)ˣ,
        addPhase (((k : ℝ) * ((u : ZMod q).val : ℝ)) / (q₁ : ℝ)) *
          star ((DirichletCharacter.changeLevel hqstar χstar) (u : ZMod q))) =
      if hcond : qstar ∣ q₁ then
        ((q.totient / q₁.totient : ℕ) : ℂ) *
          χstar (k : ZMod qstar) *
          gaussSum (DirichletCharacter.changeLevel hcond χstar⁻¹) ZMod.stdAddChar
      else 0 := by
  let χ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hqstar χstar
  let φ : (ZMod q)ˣ →* (ZMod q₁)ˣ := ZMod.unitsMap hq₁
  have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective hq₁
  have hphase : ∀ u : (ZMod q)ˣ,
      addPhase (((k : ℝ) * ((u : ZMod q).val : ℝ)) / (q₁ : ℝ)) =
        ZMod.stdAddChar ((k : ZMod q₁) * ((φ u : (ZMod q₁)ˣ) : ZMod q₁)) := by
    intro u
    have hcast : (((φ u : (ZMod q₁)ˣ) : ZMod q₁)) = (((u : ZMod q).val : ℕ) : ZMod q₁) := by
      dsimp [φ]
      rw [ZMod.unitsMap_val, ← ZMod.cast_natCast hq₁, ZMod.natCast_zmod_val]
    rw [hcast, stdAddChar_mul_nat_fraction]
  simp_rw [hphase]
  have hgroup : (∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((k : ZMod q₁) * (φ u : ZMod q₁)) * star (χ (u : ZMod q))) =
      ∑ v : (ZMod q₁)ˣ, ZMod.stdAddChar ((k : ZMod q₁) * (v : ZMod q₁)) *
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = v), star (χ (u : ZMod q)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_filter.mp hu).2]
  change (∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((k : ZMod q₁) * (φ u : ZMod q₁)) * star (χ (u : ZMod q))) = _
  rw [hgroup]
  by_cases hcond : qstar ∣ q₁
  · rw [dif_pos hcond]
    let ψ : DirichletCharacter ℂ q₁ := DirichletCharacter.changeLevel hcond χstar
    have hlift : DirichletCharacter.changeLevel hq₁ ψ = χ := by
      dsimp [ψ, χ]
      exact (DirichletCharacter.changeLevel_trans χstar hcond hq₁).symm
    have hval : ∀ u : (ZMod q)ˣ, χ (u : ZMod q) = ψ ((φ u : (ZMod q₁)ˣ) : ZMod q₁) := by
      intro u
      rw [← hlift]
      dsimp [φ]
      rw [ZMod.unitsMap_val, ← DirichletCharacter.changeLevel_eq_cast_of_dvd]
    have hcard_fiber : ∀ v : (ZMod q₁)ˣ,
        (Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = v)).card = q.totient / q₁.totient := by
      intro v
      obtain ⟨u₀, rfl⟩ := hsurj v
      have hker_card : ∀ w : (ZMod q₁)ˣ,
          (Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = w)).card =
            (Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = 1)).card := by
        intro w
        obtain ⟨u₁, rfl⟩ := hsurj w
        refine Finset.card_bij (fun u _ => u₁⁻¹ * u) ?_ ?_ ?_
        · intro u hu
          have h1 := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, map_inv, h1, inv_mul_cancel]⟩
        · intro a _ b _ hEq; exact mul_left_cancel hEq
        · intro u hu
          have h1 := (Finset.mem_filter.mp hu).2
          exact ⟨u₁ * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, h1, mul_one]⟩,
            by simp⟩
      have htot_eq : q.totient = q₁.totient * (Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = 1)).card := by
        have hsum_card := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
        simp only [Finset.card_univ, ZMod.card_units_eq_totient] at hsum_card
        rw [hsum_card]
        simp_rw [hker_card]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
      rw [hker_card, htot_eq, Nat.mul_div_cancel_left _ (Nat.totient_pos.mpr (NeZero.pos q₁))]
    have hfib : ∀ v : (ZMod q₁)ˣ,
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = v), star (χ (u : ZMod q)) =
          ((q.totient / q₁.totient : ℕ) : ℂ) * star (ψ (v : ZMod q₁)) := by
      intro v
      have hconst : ∑ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = v), star (χ (u : ZMod q)) =
          ∑ _u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = v), star (ψ (v : ZMod q₁)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [hval u, (Finset.mem_filter.mp hu).2]
      rw [hconst, Finset.sum_const, hcard_fiber v, nsmul_eq_mul]
    simp_rw [hfib]
    have hpull : (∑ v : (ZMod q₁)ˣ, ZMod.stdAddChar ((k : ZMod q₁) * (v : ZMod q₁)) *
          (((q.totient / q₁.totient : ℕ) : ℂ) * star (ψ (v : ZMod q₁)))) =
        ((q.totient / q₁.totient : ℕ) : ℂ) *
          ∑ v : (ZMod q₁)ˣ, ψ⁻¹ (v : ZMod q₁) * ZMod.stdAddChar ((k : ZMod q₁) * (v : ZMod q₁)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [MulChar.star_apply']; ring
    rw [hpull]
    have hunit_to_zmod : (∑ v : (ZMod q₁)ˣ, ψ⁻¹ (v : ZMod q₁) * ZMod.stdAddChar ((k : ZMod q₁) * (v : ZMod q₁))) =
        gaussSum ψ⁻¹ (ZMod.stdAddChar.mulShift (k : ZMod q₁)) := by
      unfold gaussSum
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun v : (ZMod q₁)ˣ => (v : ZMod q₁))))]
      · rw [Finset.sum_image (fun a _ b _ h => Units.ext h)]
        refine Finset.sum_congr rfl fun v _ => by simp [AddChar.mulShift_apply]
      · intro z _ hz
        have hnotu : ¬ IsUnit z := by
          intro ⟨u, hu⟩
          exact hz (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)
        rw [MulChar.map_nonunit _ hnotu, zero_mul]
    rw [hunit_to_zmod]
    let ku : (ZMod q₁)ˣ := ZMod.unitOfCoprime k hk
    have hku : (ku : ZMod q₁) = (k : ZMod q₁) := ZMod.coe_unitOfCoprime k hk
    rw [← hku, gaussSum_mulShift_eq ψ⁻¹ ZMod.stdAddChar ku, inv_inv, hku]
    have hpsi_inv : ψ⁻¹ = DirichletCharacter.changeLevel hcond χstar⁻¹ := by
      dsimp [ψ]
      exact (map_inv (DirichletCharacter.changeLevel hcond) χstar).symm
    have hpsi_k : ψ (k : ZMod q₁) = χstar (k : ZMod qstar) := by
      dsimp [ψ]
      rw [changeLevel_nat_indicator hcond χstar k, if_pos hk, one_mul]
    rw [hpsi_inv, hpsi_k]
    ring
  · rw [dif_neg hcond]
    have hcond_eq : χ.conductor = qstar := by
      dsimp [χ]
      rw [DirichletCharacter.conductor_changeLevel χstar hqstar]
      exact hχstar
    have hnotfac : ¬ χ.FactorsThrough q₁ := by
      intro hfac
      have hd := (χ.mem_conductorSet_iff_conductor_dvd hq₁).mp hfac
      rw [hcond_eq] at hd
      exact hcond hd
    have hex : ∃ w : (ZMod q)ˣ, φ w = 1 ∧ χ (w : ZMod q) ≠ 1 := by
      by_contra hall
      push_neg at hall
      apply hnotfac
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hq₁]
      intro w hw
      rw [MonoidHom.mem_ker] at hw ⊢
      apply Units.ext
      rw [MulChar.coe_toUnitHom, Units.val_one]
      exact hall w hw
    obtain ⟨w, hw_ker, hw_ne⟩ := hex
    have hw_inv_ne : star (χ (w : ZMod q)) ≠ 1 := by
      intro h1
      apply hw_ne
      have := congrArg star h1
      simpa using this
    refine Finset.sum_eq_zero fun v _ => ?_
    have hfib_zero : ∑ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = v), star (χ (u : ZMod q)) = 0 := by
      set F := Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = v)
      have hshift : star (χ (w : ZMod q)) * ∑ u ∈ F, star (χ (u : ZMod q)) =
          ∑ u ∈ F, star (χ (u : ZMod q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun u _ => w * u) ?_ ?_ ?_ ?_
        · intro u hu
          have h1 := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, hw_ker, one_mul, h1]⟩
        · intro a _ b _ hEq; exact mul_left_cancel hEq
        · intro u hu
          have h1 := (Finset.mem_filter.mp hu).2
          exact ⟨w⁻¹ * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, map_inv, hw_ker, inv_one, one_mul, h1]⟩,
            by simp⟩
        · intro u _
          rw [Units.val_mul, map_mul, star_mul']
      have hsub : (star (χ (w : ZMod q)) - 1) * ∑ u ∈ F, star (χ (u : ZMod q)) = 0 := by
        rw [sub_mul, one_mul, hshift, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hw_inv_ne)
    rw [hfib_zero, mul_zero]

end
end F2Ae58Part2

-- === part3_mellin.lean ===
open scoped BigOperators Classical
open Finset MeasureTheory Complex

namespace F2Ae58Part3
open F2Ae58Common

noncomputable section

lemma mPhase_eq_inv_cpow (t : ℝ) {m : ℕ} (hm : 0 < m) :
    mPhase t m = ((m : ℂ) ^ ((t : ℂ) * Complex.I))⁻¹ := by
  dsimp [mPhase]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne'), ← Complex.exp_neg]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  push_cast; ring

/-- Explicit grid majorant splitting `(exp u, w]` into `k < J` full multiplicative cells
plus ONE remainder tail cell `(exp (u + k / T), w]` whose endpoint `k = ⌊T * (log w - u)⌋₊`
depends ONLY on `T, u, w` (NOT on the coefficients `c`). -/
lemma norm_addSeg_sq_le_grid_tail (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℂ)
    {T : ℝ} (hT : 0 < T) (J : ℕ) (u w : ℝ)
    (hl : Real.exp u ≤ w) (hw : w < Real.exp (u + (J : ℝ) / T)) :
    let k : ℕ := ⌊T * (Real.log w - u)⌋₊
    let vk : ℝ := Real.exp (u + (k : ℝ) / T)
    vk ≤ w ∧ w < Real.exp (u + ((k + 1 : ℕ) : ℝ) / T) ∧ k < J ∧
    ‖addSeg s c (Real.exp u) w‖ ^ 2 ≤
      2 * (J : ℝ) * (∑ i ∈ Finset.range J, ‖logWin s c T (u + (i : ℝ) / T)‖ ^ 2) +
      2 * ‖addSeg s c vk w‖ ^ 2 := by
  have hw_pos : 0 < w := lt_of_lt_of_le (Real.exp_pos u) hl
  have hlog_ge : u ≤ Real.log w := by
    have := Real.log_le_log (Real.exp_pos u) hl
    rwa [Real.log_exp] at this
  have hlog_lt : Real.log w < u + (J : ℝ) / T := by
    have := Real.log_lt_log hw_pos hw
    rwa [Real.log_exp] at this
  have harg_nn : 0 ≤ T * (Real.log w - u) := mul_nonneg hT.le (sub_nonneg.mpr hlog_ge)
  have harg_lt : T * (Real.log w - u) < (J : ℝ) := by
    have h1 : Real.log w - u < (J : ℝ) / T := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hT
    rwa [mul_div_cancel₀ _ hT.ne'] at h2
  set k : ℕ := ⌊T * (Real.log w - u)⌋₊
  have hk_lt : k < J := by
    have hk_le : (k : ℝ) ≤ T * (Real.log w - u) := Nat.floor_le harg_nn
    exact_mod_cast lt_of_le_of_lt hk_le harg_lt
  have hvk_le : Real.exp (u + (k : ℝ) / T) ≤ w := by
    have hk_le : (k : ℝ) ≤ T * (Real.log w - u) := Nat.floor_le harg_nn
    have h1 : u + (k : ℝ) / T ≤ Real.log w := by
      have := div_le_div_of_nonneg_right hk_le hT.le
      rw [mul_div_cancel_left₀ _ hT.ne'] at this
      linarith
    have := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log hw_pos] at this
  have hw_lt : w < Real.exp (u + ((k + 1 : ℕ) : ℝ) / T) := by
    have hlt := Nat.lt_floor_add_one (T * (Real.log w - u))
    have h1 : Real.log w < u + ((k + 1 : ℕ) : ℝ) / T := by
      have := div_lt_div_of_pos_right hlt hT
      rw [mul_div_cancel_left₀ _ hT.ne'] at this
      push_cast; linarith
    have := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log hw_pos] at this
  refine ⟨hvk_le, hw_lt, hk_lt, ?_⟩
  let v : ℕ → ℝ := fun i => Real.exp (u + (i : ℝ) / T)
  have hv_mono : Monotone v := fun i j hij =>
    Real.exp_le_exp.mpr (add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast hij) hT.le) u)
  have hsplit : addSeg s c (Real.exp u) w =
      (∑ i ∈ Finset.range k, addSeg s c (v i) (v (i + 1))) + addSeg s c (v k) w := by
    have htele : ∀ m : ℕ, addSeg s c (v 0) (v m) =
        ∑ i ∈ Finset.range m, addSeg s c (v i) (v (i + 1)) := by
      intro m
      induction m with
      | zero =>
        simp [addSeg]
        refine Finset.sum_eq_zero fun n hn => ?_
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hn
        linarith
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        dsimp [addSeg]
        rw [← Finset.sum_union]
        · congr 1; ext n
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hn, h1, h2⟩
            by_cases hm : (n : ℝ) ≤ v m
            · exact Or.inl ⟨hn, h1, hm⟩
            · exact Or.inr ⟨hn, not_le.mp hm, h2⟩
          · rintro (⟨hn, h1, h2⟩ | ⟨hn, h1, h2⟩)
            · exact ⟨hn, h1, h2.trans (hv_mono (Nat.le_succ m))⟩
            · exact ⟨hn, (hv_mono (Nat.zero_le m)).trans_lt h1, h2⟩
        · rw [Finset.disjoint_filter]; intro n _ h1 h2; linarith
    have hv0 : Real.exp u = v 0 := by simp [v]
    rw [hv0, ← htele k]
    dsimp [addSeg]
    rw [← Finset.sum_union]
    · congr 1; ext n
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hn, h1, h2⟩
        by_cases hk : (n : ℝ) ≤ v k
        · exact Or.inl ⟨hn, h1, hk⟩
        · exact Or.inr ⟨hn, not_le.mp hk, h2⟩
      · rintro (⟨hn, h1, h2⟩ | ⟨hn, h1, h2⟩)
        · exact ⟨hn, h1, h2.trans hvk_le⟩
        · exact ⟨hn, (hv_mono (Nat.zero_le k)).trans_lt h1, h2⟩
    · rw [Finset.disjoint_filter]; intro n _ h1 h2; linarith
  have hcell : ∀ i : ℕ, addSeg s c (v i) (v (i + 1)) = logWin s c T (u + (i : ℝ) / T) := by
    intro i
    dsimp [addSeg, logWin, v]
    congr 1; ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun hn => ?_
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hs n hn
    have hadd : u + ((i + 1 : ℕ) : ℝ) / T = u + (i : ℝ) / T + 1 / T := by push_cast; ring
    rw [hadd]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by have := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this,
             by have := Real.log_le_log hn0 h2; rwa [Real.log_exp] at this⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := Real.exp_lt_exp.mpr h1; rwa [Real.exp_log hn0] at this,
             by have := Real.exp_le_exp.mpr h2; rwa [Real.exp_log hn0] at this⟩
  rw [hsplit]
  set A : ℂ := ∑ i ∈ Finset.range k, addSeg s c (v i) (v (i + 1))
  set B : ℂ := addSeg s c (v k) w
  have hab : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
    have htri := norm_add_le A B
    nlinarith [sq_nonneg (‖A‖ - ‖B‖), norm_nonneg (A + B), norm_nonneg A, norm_nonneg B]
  have hA : ‖A‖ ^ 2 ≤ (J : ℝ) * ∑ i ∈ Finset.range J, ‖logWin s c T (u + (i : ℝ) / T)‖ ^ 2 := by
    dsimp [A]; simp_rw [hcell]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range k)
      (f := fun i => ‖logWin s c T (u + (i : ℝ) / T)‖)
    rw [Finset.card_range] at hcs
    have h1 : ‖∑ i ∈ Finset.range k, logWin s c T (u + (i : ℝ) / T)‖ ^ 2 ≤
        (∑ i ∈ Finset.range k, ‖logWin s c T (u + (i : ℝ) / T)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have h2 : (k : ℝ) ≤ (J : ℝ) := by exact_mod_cast hk_lt.le
    have h3 : ∑ i ∈ Finset.range k, ‖logWin s c T (u + (i : ℝ) / T)‖ ^ 2 ≤
        ∑ i ∈ Finset.range J, ‖logWin s c T (u + (i : ℝ) / T)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_lt.le) (fun _ _ _ => sq_nonneg _)
    calc _ ≤ (k : ℝ) * ∑ i ∈ Finset.range k, ‖logWin s c T (u + (i : ℝ) / T)‖ ^ 2 := h1.trans hcs
      _ ≤ (J : ℝ) * ∑ i ∈ Finset.range J, ‖logWin s c T (u + (i : ℝ) / T)‖ ^ 2 :=
          mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  linarith

/-- Dyadic decay integral: if `F : ℝ → ℝ` is continuous and nonnegative and satisfies
`∫ t in (-T')..T', F t ≤ A * T' + B` for all `T' ≥ T`, then
`∫ t : ℝ, (T / (T + |t|))^2 * F t ≤ 6 * A * T + 3 * B`. -/
theorem dyadic_t_integral_le {F : ℝ → ℝ} (hFcont : Continuous F) (hFnn : ∀ t, 0 ≤ F t)
    {T A B : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbd : ∀ T' : ℝ, T ≤ T' → ∫ t in (-T')..T', F t ≤ A * T' + B) :
    ∫ t : ℝ, (T / (T + |t|)) ^ 2 * F t ≤ 6 * A * T + 3 * B := by
  let g : ℝ → ℝ := fun t => (T / (T + |t|)) ^ 2 * F t
  have hg_cont : Continuous g := by
    dsimp [g]
    refine Continuous.mul (Continuous.pow (continuous_const.div (continuous_const.add continuous_abs) ?_) 2) hFcont
    intro t; dsimp; linarith [abs_nonneg t]
  have hg_nn : ∀ t, 0 ≤ g t := fun t => mul_nonneg (sq_nonneg _) (hFnn t)
  -- Show that for every K : ℕ, ∫ t in (-2^K * T)..(2^K * T), g t ≤ 6 * A * T + 3 * B
  have htrunc : ∀ K : ℕ, ∫ t in (-(2 : ℝ) ^ K * T)..((2 : ℝ) ^ K * T), g t ≤ 6 * A * T + 3 * B := by
    intro K
    -- Bound by [-T, T] plus shells s = 0..K-1 of 2^s * T < |t| ≤ 2^(s+1) * T
    have hstep : ∀ s : ℕ,
        (∫ t in (-(2 : ℝ) ^ (s + 1) * T)..(-(2 : ℝ) ^ s * T), g t) +
        (∫ t in ((2 : ℝ) ^ s * T)..((2 : ℝ) ^ (s + 1) * T), g t) ≤
        (1 / 4 : ℝ) ^ s * (A * ((2 : ℝ) ^ (s + 1) * T) + B) := by
      intro s
      have hs_pos : (0 : ℝ) < (2 : ℝ) ^ s * T := by positivity
      have hs1_le : (2 : ℝ) ^ s * T ≤ (2 : ℝ) ^ (s + 1) * T := by
        rw [pow_succ]; linarith
      have hwt : ∀ t : ℝ, (2 : ℝ) ^ s * T ≤ |t| → (T / (T + |t|)) ^ 2 ≤ (1 / 4 : ℝ) ^ s := by
        intro t ht
        have hden : (2 : ℝ) ^ s * T ≤ T + |t| := by linarith
        have hdiv : T / (T + |t|) ≤ 1 / (2 : ℝ) ^ s := by
          rw [div_le_div_iff₀ (by linarith [abs_nonneg t]) (by positivity)]
          linarith
        have hsq : (T / (T + |t|)) ^ 2 ≤ (1 / (2 : ℝ) ^ s) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiv 2
        have hpow : (1 / (2 : ℝ) ^ s) ^ 2 = (1 / 4 : ℝ) ^ s := by
          rw [div_pow, one_pow, ← pow_mul, mul_comm s 2, pow_mul, one_div, one_div, inv_pow]; norm_num
        rwa [hpow] at hsq
      have hL : ∫ t in (-(2 : ℝ) ^ (s + 1) * T)..(-(2 : ℝ) ^ s * T), g t ≤
          (1 / 4 : ℝ) ^ s * ∫ t in (-(2 : ℝ) ^ (s + 1) * T)..(-(2 : ℝ) ^ s * T), F t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
          ((continuous_const.mul hFcont).intervalIntegrable _ _) fun t ht => ?_
        have habs : (2 : ℝ) ^ s * T ≤ |t| := by
          rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
        exact mul_le_mul_of_nonneg_right (hwt t habs) (hFnn t)
      have hR : ∫ t in ((2 : ℝ) ^ s * T)..((2 : ℝ) ^ (s + 1) * T), g t ≤
          (1 / 4 : ℝ) ^ s * ∫ t in ((2 : ℝ) ^ s * T)..((2 : ℝ) ^ (s + 1) * T), F t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hs1_le (hg_cont.intervalIntegrable _ _)
          ((continuous_const.mul hFcont).intervalIntegrable _ _) fun t ht => ?_
        have habs : (2 : ℝ) ^ s * T ≤ |t| := by
          rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
        exact mul_le_mul_of_nonneg_right (hwt t habs) (hFnn t)
      have hmid_nn : 0 ≤ ∫ t in (-(2 : ℝ) ^ s * T)..((2 : ℝ) ^ s * T), F t :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => hFnn t
      have hsum_F : (∫ t in (-(2 : ℝ) ^ (s + 1) * T)..(-(2 : ℝ) ^ s * T), F t) +
          (∫ t in ((2 : ℝ) ^ s * T)..((2 : ℝ) ^ (s + 1) * T), F t) ≤
          ∫ t in (-(2 : ℝ) ^ (s + 1) * T)..((2 : ℝ) ^ (s + 1) * T), F t := by
        have ha : (∫ t in (-(2 : ℝ) ^ (s + 1) * T)..(-(2 : ℝ) ^ s * T), F t) +
            (∫ t in (-(2 : ℝ) ^ s * T)..((2 : ℝ) ^ s * T), F t) =
            ∫ t in (-(2 : ℝ) ^ (s + 1) * T)..((2 : ℝ) ^ s * T), F t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hFcont.intervalIntegrable _ _) (hFcont.intervalIntegrable _ _)
        have hb : (∫ t in (-(2 : ℝ) ^ (s + 1) * T)..((2 : ℝ) ^ s * T), F t) +
            (∫ t in ((2 : ℝ) ^ s * T)..((2 : ℝ) ^ (s + 1) * T), F t) =
            ∫ t in (-(2 : ℝ) ^ (s + 1) * T)..((2 : ℝ) ^ (s + 1) * T), F t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hFcont.intervalIntegrable _ _) (hFcont.intervalIntegrable _ _)
        linarith
      have hT' : T ≤ (2 : ℝ) ^ (s + 1) * T := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      have hbd_s := hbd ((2 : ℝ) ^ (s + 1) * T) hT'
      rw [show -((2 : ℝ) ^ (s + 1) * T) = -(2 : ℝ) ^ (s + 1) * T by ring] at hbd_s
      calc _ ≤ (1 / 4 : ℝ) ^ s * ((∫ t in (-(2 : ℝ) ^ (s + 1) * T)..(-(2 : ℝ) ^ s * T), F t) +
              (∫ t in ((2 : ℝ) ^ s * T)..((2 : ℝ) ^ (s + 1) * T), F t)) := by linarith
        _ ≤ (1 / 4 : ℝ) ^ s * (A * ((2 : ℝ) ^ (s + 1) * T) + B) :=
            mul_le_mul_of_nonneg_left (hsum_F.trans hbd_s) (by positivity)
    have htele : ∫ t in (-(2 : ℝ) ^ K * T)..((2 : ℝ) ^ K * T), g t ≤
        (∫ t in (-T)..T, g t) +
        ∑ s ∈ Finset.range K, (1 / 4 : ℝ) ^ s * (A * ((2 : ℝ) ^ (s + 1) * T) + B) := by
      induction K with
      | zero => simp
      | succ k ih =>
        have ha : (∫ t in (-(2 : ℝ) ^ (k + 1) * T)..(-(2 : ℝ) ^ k * T), g t) +
            (∫ t in (-(2 : ℝ) ^ k * T)..((2 : ℝ) ^ k * T), g t) =
            ∫ t in (-(2 : ℝ) ^ (k + 1) * T)..((2 : ℝ) ^ k * T), g t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
        have hb : (∫ t in (-(2 : ℝ) ^ (k + 1) * T)..((2 : ℝ) ^ k * T), g t) +
            (∫ t in ((2 : ℝ) ^ k * T)..((2 : ℝ) ^ (k + 1) * T), g t) =
            ∫ t in (-(2 : ℝ) ^ (k + 1) * T)..((2 : ℝ) ^ (k + 1) * T), g t :=
          intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
        rw [Finset.sum_range_succ]
        linarith [hstep k]
    have hbase : ∫ t in (-T)..T, g t ≤ A * T + B := by
      have h1 : ∫ t in (-T)..T, g t ≤ ∫ t in (-T)..T, F t := by
        refine intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
          (hFcont.intervalIntegrable _ _) fun t _ => ?_
        have hle : (T / (T + |t|)) ^ 2 ≤ 1 := by
          have h1 : T / (T + |t|) ≤ 1 := div_le_one_of_le₀ (by linarith [abs_nonneg t]) (by linarith [abs_nonneg t])
          have h0 : 0 ≤ T / (T + |t|) := by positivity
          nlinarith
        nlinarith [hFnn t]
      exact h1.trans (hbd T le_rfl)
    have hgeom : ∑ s ∈ Finset.range K, (1 / 4 : ℝ) ^ s * (A * ((2 : ℝ) ^ (s + 1) * T) + B) ≤
        4 * A * T + 2 * B := by
      have hrew : ∀ s : ℕ, (1 / 4 : ℝ) ^ s * (A * ((2 : ℝ) ^ (s + 1) * T) + B) =
          (2 * A * T) * (1 / 2 : ℝ) ^ s + B * (1 / 4 : ℝ) ^ s := by
        intro s
        have h1 : (1 / 4 : ℝ) ^ s * (2 : ℝ) ^ (s + 1) = 2 * (1 / 2 : ℝ) ^ s := by
          rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num; ring
        calc (1 / 4 : ℝ) ^ s * (A * ((2 : ℝ) ^ (s + 1) * T) + B)
            = A * T * ((1 / 4 : ℝ) ^ s * (2 : ℝ) ^ (s + 1)) + B * (1 / 4 : ℝ) ^ s := by ring
          _ = A * T * (2 * (1 / 2 : ℝ) ^ s) + B * (1 / 4 : ℝ) ^ s := by rw [h1]
          _ = (2 * A * T) * (1 / 2 : ℝ) ^ s + B * (1 / 4 : ℝ) ^ s := by ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ s ∈ Finset.range K, (1 / 2 : ℝ) ^ s ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
        have hrew1 : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
        linarith
      have hs2 : ∑ s ∈ Finset.range K, (1 / 4 : ℝ) ^ s ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
        have hrew2 : ((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1) = 4 / 3 - 4 / 3 * (1 / 4 : ℝ) ^ K := by ring
        linarith
      nlinarith [mul_nonneg hA hT.le]
    have hAT : 0 ≤ A * T := mul_nonneg hA hT.le
    linarith
  -- Pass from K → ∞ via monotone convergence on ENNReal lintegral
  have hlint : ∫⁻ t : ℝ, ENNReal.ofReal (g t) ≤ ENNReal.ofReal (6 * A * T + 3 * B) := by
    let fK : ℕ → ℝ → ENNReal := fun K t =>
      (Set.Ioc (-(2 : ℝ) ^ K * T) ((2 : ℝ) ^ K * T)).indicator (fun x => ENNReal.ofReal (g x)) t
    have hmono : Monotone fK := by
      intro K₁ K₂ hle t
      dsimp [fK]
      by_cases ht : t ∈ Set.Ioc (-(2 : ℝ) ^ K₁ * T) ((2 : ℝ) ^ K₁ * T)
      · have hpow : (2 : ℝ) ^ K₁ ≤ (2 : ℝ) ^ K₂ := pow_le_pow_right₀ (by norm_num) hle
        have ht2 : t ∈ Set.Ioc (-(2 : ℝ) ^ K₂ * T) ((2 : ℝ) ^ K₂ * T) :=
          ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht2]
      · rw [Set.indicator_of_notMem ht]; exact bot_le
    have hsup : ∀ t : ℝ, (⨆ K : ℕ, fK K t) = ENNReal.ofReal (g t) := by
      intro t
      refine le_antisymm (iSup_le fun K => by
        dsimp [fK]
        by_cases ht : t ∈ Set.Ioc (-(2 : ℝ) ^ K * T) ((2 : ℝ) ^ K * T)
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]; exact bot_le) ?_
      obtain ⟨K, hK⟩ := exists_nat_gt (|t| / T + 1)
      have h2K : (K : ℝ) < (2 : ℝ) ^ K := by
        have := Nat.lt_two_pow_self (n := K)
        exact_mod_cast this
      have habs : |t| < (2 : ℝ) ^ K * T := by
        have h1 : |t| / T < (2 : ℝ) ^ K := by linarith
        exact (div_lt_iff₀ hT).mp h1
      have htK : t ∈ Set.Ioc (-(2 : ℝ) ^ K * T) ((2 : ℝ) ^ K * T) := by
        obtain ⟨h1, h2⟩ := abs_lt.mp habs
        exact ⟨by linarith, by linarith⟩
      calc ENNReal.ofReal (g t) = fK K t := by dsimp [fK]; rw [Set.indicator_of_mem htK]
        _ ≤ ⨆ K' : ℕ, fK K' t := le_iSup (fun K' => fK K' t) K
    have hmeas : ∀ K : ℕ, Measurable (fK K) := fun K =>
      (ENNReal.continuous_ofReal.comp hg_cont).measurable.indicator measurableSet_Ioc
    calc ∫⁻ t : ℝ, ENNReal.ofReal (g t)
        = ∫⁻ t : ℝ, ⨆ K : ℕ, fK K t := by simp_rw [hsup]
      _ = ⨆ K : ℕ, ∫⁻ t : ℝ, fK K t := MeasureTheory.lintegral_iSup hmeas hmono
      _ ≤ ENNReal.ofReal (6 * A * T + 3 * B) := by
        refine iSup_le fun K => ?_
        rw [MeasureTheory.lintegral_indicator measurableSet_Ioc]
        have hleK : -(2 : ℝ) ^ K * T ≤ (2 : ℝ) ^ K * T := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
        have hintK : IntegrableOn g (Set.Ioc (-(2 : ℝ) ^ K * T) ((2 : ℝ) ^ K * T)) :=
          hg_cont.integrableOn_Ioc
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintK (ae_of_all _ hg_nn)]
        rw [← intervalIntegral.integral_of_le hleK]
        exact ENNReal.ofReal_le_ofReal (htrunc K)
  have hg_int : Integrable g := by
    refine ⟨hg_cont.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nn)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_cont.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

private lemma nat_cpow_mul_I (x : ℕ) (hx : 0 < x) (t : ℝ) :
    ((x : ℂ) ^ ((t : ℂ) * Complex.I)) =
      Complex.exp (((t * Real.log (x : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hxne : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hxne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg x)]
  congr 1; push_cast; ring

private lemma fin_prod_cpow {k : ℕ} (f : Fin k → ℕ) (hf : ∀ i, 0 < f i) (t : ℝ) :
    (∏ i : Fin k, ((f i : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
      ((∏ i : Fin k, f i : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hprod_pos : 0 < ∏ i : Fin k, f i := Finset.prod_pos fun i _ => hf i
  rw [nat_cpow_mul_I _ hprod_pos]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ((f i : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) =
        Complex.exp (((t * Real.log (f i : ℝ) : ℝ) : ℂ) * Complex.I) :=
    fun i _ => nat_cpow_mul_I (f i) (hf i) t
  rw [Finset.prod_congr rfl h1, ← Complex.exp_sum]
  congr 1
  have hlog : Real.log ((∏ i : Fin k, f i : ℕ) : ℝ) = ∑ i : Fin k, Real.log (f i : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.mpr (hf i).ne']
  rw [hlog, Finset.mul_sum]
  push_cast; rw [Finset.sum_mul]

/-- 40th-moment (20th-power) hybrid mean square bound for a Dirichlet polynomial using
`ShortAP.hybrid_character_mean_square` and the divisor bound `τ(m) ≤ C_div * m^ε`. -/
theorem dirichlet_poly_pow_20_mean_square
    (Q : ℕ) (hQ : 1 ≤ Q) (T' : ℝ) (hT' : 1 ≤ T')
    (Dmax : ℕ) (hDmax : 1 ≤ Dmax)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Dmax)
    (a : ℕ → ℂ) {Amax Cdiv ε : ℝ} (hAmax : 0 ≤ Amax) (hCdiv : 0 ≤ Cdiv) (hε : 0 < ε)
    (ha : ∀ d ∈ S, ‖a d‖ ≤ Amax)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ Cdiv * (m : ℝ) ^ ε)
    (hcard_prod : ∀ m : ℕ, 1 ≤ m →
      ((Fintype.piFinset (fun _ : Fin 20 => Finset.Icc 1 m)).filter
        (fun f : Fin 20 → ℕ => ∏ i : Fin 20, f i = m)).card ≤ m.divisors.card ^ 19) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ ShortAP.primitiveChars q,
      ∫ t : ℝ in (-T')..T', ‖∑ d ∈ S, a d * χ (d : ZMod q) / (d : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 40) ≤
    (8 * Real.pi) * (Real.pi + 1) * ((Q : ℝ) ^ 2 * T' + ((Dmax ^ 20 : ℕ) : ℝ)) *
      ((Dmax ^ 20 : ℕ) : ℝ) * Amax ^ 40 * (Cdiv * (((Dmax ^ 20 : ℕ) : ℝ)) ^ ε) ^ 38 := by
  let N : ℕ := Dmax ^ 20
  let PiS : Finset (Fin 20 → ℕ) := Fintype.piFinset (fun _ : Fin 20 => S)
  let c : ℕ → ℂ := fun m =>
    ∑ f ∈ PiS.filter (fun f => ∏ i : Fin 20, f i = m), ∏ i : Fin 20, a (f i)
  -- Express (∑ d ∈ S, a d * χ d / d^{it})^20 = ∑ m ∈ Icc 1 N, c m * χ m / m^{it}
  have hpow20 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∑ d ∈ S, a d * χ (d : ZMod q) / (d : ℂ) ^ ((t : ℂ) * Complex.I)) ^ 20 =
      ∑ m ∈ Finset.Icc 1 N, c m * χ (m : ZMod q) / (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro q χ t
    rw [← Fintype.card_fin 20, Finset.sum_pow']
    -- Group f ∈ PiS by m = ∏ i, f i ∈ Icc 1 N
    have hmap : ∀ f ∈ PiS, (∏ i : Fin 20, f i) ∈ Finset.Icc 1 N := by
      intro f hf
      have hf1 : ∀ i : Fin 20, 1 ≤ f i ∧ f i ≤ Dmax := fun i =>
        Finset.mem_Icc.mp (hS (Fintype.mem_piFinset.mp hf i))
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact Finset.one_le_prod' fun i _ => (hf1 i).1
      · calc ∏ i : Fin 20, f i ≤ ∏ _i : Fin 20, Dmax := Finset.prod_le_prod' fun i _ => (hf1 i).2
          _ = N := by simp [N]
    change ∑ p ∈ PiS, _ = _
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp [c]
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨hfPi, hprod⟩ := Finset.mem_filter.mp hf
    have hfi_pos : ∀ i : Fin 20, 0 < f i := fun i =>
      (Finset.mem_Icc.mp (hS (Fintype.mem_piFinset.mp hfPi i))).1
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
    -- Split ∏ i, (a (f i) * χ (f i) / (f i)^{it})
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hchi_prod : (∏ i : Fin 20, χ ((f i : ℕ) : ZMod q)) = χ (m : ZMod q) := by
      rw [← hprod, Nat.cast_prod, map_prod]
    have hcpow_prod : (∏ i : Fin 20, ((f i : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
        (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
      rw [← hprod]; exact fin_prod_cpow f hfi_pos t
    exact congrArg₂ (· / ·) (congrArg ((∏ i : Fin 20, a (f i)) * ·) hchi_prod) hcpow_prod
  have hnorm40 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖∑ d ∈ S, a d * χ (d : ZMod q) / (d : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 40 =
      ‖∑ m ∈ Finset.Icc 1 N, c m * χ (m : ZMod q) / (m : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
    intro q χ t
    rw [← hpow20 q χ t, norm_pow, ← pow_mul]
  simp_rw [hnorm40]
  have hhyb := ShortAP.hybrid_character_mean_square N Q T' hQ hT' c
  refine hhyb.trans ?_
  -- Bound ∑ m ∈ Icc 1 N, ‖c m‖^2
  have hc_bd : ∀ m ∈ Finset.Icc 1 N,
      ‖c m‖ ^ 2 ≤ Amax ^ 40 * (Cdiv * ((N : ℝ) ^ ε)) ^ 38 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hnorm_c : ‖c m‖ ≤ ((PiS.filter (fun f => ∏ i : Fin 20, f i = m)).card : ℝ) * Amax ^ 20 := by
      dsimp [c]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ f ∈ PiS.filter (fun f => ∏ i : Fin 20, f i = m), ‖∏ i : Fin 20, a (f i)‖
          ≤ ∑ _f ∈ PiS.filter (fun f => ∏ i : Fin 20, f i = m), Amax ^ 20 := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hfPi := (Finset.mem_filter.mp hf).1
            rw [norm_prod]
            calc ∏ i : Fin 20, ‖a (f i)‖ ≤ ∏ _i : Fin 20, Amax :=
                  Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                    (fun i _ => ha (f i) (Fintype.mem_piFinset.mp hfPi i))
              _ = Amax ^ 20 := by simp
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsub_pi : PiS.filter (fun f => ∏ i : Fin 20, f i = m) ⊆
        (Fintype.piFinset (fun _ : Fin 20 => Finset.Icc 1 m)).filter (fun f => ∏ i : Fin 20, f i = m) := by
      intro f hf
      obtain ⟨hfPi, hprod⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hprod⟩
      have h1 : 1 ≤ f i := (Finset.mem_Icc.mp (hS (Fintype.mem_piFinset.mp hfPi i))).1
      have hdvd : f i ∣ m := hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i)
      exact Finset.mem_Icc.mpr ⟨h1, Nat.le_of_dvd (by omega) hdvd⟩
    have hcard_le : ((PiS.filter (fun f => ∏ i : Fin 20, f i = m)).card : ℝ) ≤
        (Cdiv * ((N : ℝ) ^ ε)) ^ 19 := by
      have h1 : (PiS.filter (fun f => ∏ i : Fin 20, f i = m)).card ≤ m.divisors.card ^ 19 :=
        (Finset.card_le_card hsub_pi).trans (hcard_prod m hm1)
      have h2 : (m.divisors.card : ℝ) ≤ Cdiv * ((N : ℝ) ^ ε) :=
        (hdiv m hm1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmN) hε.le) hCdiv)
      calc ((PiS.filter (fun f => ∏ i : Fin 20, f i = m)).card : ℝ)
          ≤ ((m.divisors.card : ℝ)) ^ 19 := by exact_mod_cast h1
        _ ≤ (Cdiv * ((N : ℝ) ^ ε)) ^ 19 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 19
    have hnorm_le : ‖c m‖ ≤ Amax ^ 20 * (Cdiv * ((N : ℝ) ^ ε)) ^ 19 :=
      hnorm_c.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard_le (by positivity))
    calc ‖c m‖ ^ 2 ≤ (Amax ^ 20 * (Cdiv * ((N : ℝ) ^ ε)) ^ 19) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = Amax ^ 40 * (Cdiv * ((N : ℝ) ^ ε)) ^ 38 := by ring
  have hsum_c : ∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2 ≤
      (N : ℝ) * (Amax ^ 40 * (Cdiv * ((N : ℝ) ^ ε)) ^ 38) := by
    calc ∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2
        ≤ ∑ _m ∈ Finset.Icc 1 N, (Amax ^ 40 * (Cdiv * ((N : ℝ) ^ ε)) ^ 38) := Finset.sum_le_sum hc_bd
      _ = (N : ℝ) * (Amax ^ 40 * (Cdiv * ((N : ℝ) ^ ε)) ^ 38) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hpre_nn : 0 ≤ (8 * Real.pi) * (Real.pi + 1) * ((Q : ℝ) ^ 2 * T' + (N : ℝ)) := by positivity
  calc (8 * Real.pi) * (Real.pi + 1) * ((Q : ℝ) ^ 2 * T' + (N : ℝ)) * ∑ m ∈ Finset.Icc 1 N, ‖c m‖ ^ 2
      ≤ (8 * Real.pi) * (Real.pi + 1) * ((Q : ℝ) ^ 2 * T' + (N : ℝ)) *
          ((N : ℝ) * (Amax ^ 40 * (Cdiv * ((N : ℝ) ^ ε)) ^ 38)) :=
        mul_le_mul_of_nonneg_left hsum_c hpre_nn
    _ = _ := by ring

end
end F2Ae58Part3

-- === part4_transfer.lean ===
open scoped BigOperators Classical
open Finset MeasureTheory Complex

namespace F2Ae58Part4
open F2Ae58Common

noncomputable section

/-- Additive Fourier cutoff derived directly from `ShortAP.window_plancherel`,
`ShortAP.box_multiplier`, and `ShortAP.boxKernel_decay`. -/
theorem additive_fourier_cutoff (s : Finset ℕ) (c : ℕ → ℂ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (∫ β : ℝ in (-Δ)..Δ, ‖∑ n ∈ s, c n * Ex ((n : ℝ) * β)‖ ^ 2) ≤
      16 * Real.pi ^ 2 * Δ ^ 2 *
        ∫ x : ℝ, ‖addSeg s c x (x + 1 / (2 * Real.pi * Δ))‖ ^ 2 := by
  let a : ℕ → ℝ := fun n => 2 * Real.pi * (n : ℝ)
  let c' : ℕ → ℂ := fun n => star (c n)
  have hwp := ShortAP.window_plancherel s a c' hΔ
  let K : ℝ → ℂ := fun t => ∫ u : ℝ in (0 : ℝ)..(1 / Δ),
    Complex.exp (((-t * (-u) : ℝ) : ℂ) * Complex.I)
  let P : ℝ → ℂ := fun t => ∑ n ∈ s, Complex.exp (((-t * a n : ℝ) : ℂ) * Complex.I) * c' n
  have hnormP : ∀ β : ℝ, ‖∑ n ∈ s, c n * Ex ((n : ℝ) * β)‖ = ‖P β‖ := by
    intro β
    have hconj : star (∑ n ∈ s, c n * Ex ((n : ℝ) * β)) = P β := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [star_mul', mul_comm]
      congr 1
      dsimp [Ex, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex, a]
      rw [← Complex.exp_conj]
      congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [← norm_star, hconj]
  have hPcont : Continuous P := by dsimp [P]; fun_prop
  have hKcont : Continuous K := by
    -- K t = ∫ u in 0..1/Δ, exp(t * u * I) is continuous in t
    have h1 : ∀ t : ℝ, K t = ∫ u in Set.Ioc (0 : ℝ) (1 / Δ),
        Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) := by
      intro t
      dsimp [K]
      rw [intervalIntegral.integral_of_le (by positivity)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      congr 1; push_cast; ring
    show Continuous fun t => K t
    simp_rw [h1]
    refine continuous_of_dominated
      (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro t; exact (by fun_prop : Continuous fun u : ℝ => Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
    · intro t; exact ae_of_all _ fun u => by rw [Complex.norm_exp_ofReal_mul_I]
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · exact ae_of_all _ fun u => by fun_prop
  have hK_lower : ∀ β : ℝ, |β| ≤ Δ → 1 / (2 * Δ) ≤ ‖K β‖ := by
    intro β hβ
    have hb := ShortAP.box_multiplier hΔ hβ
    have hc : Continuous (fun u : ℝ => Complex.exp (((-β * (-u) : ℝ) : ℂ) * Complex.I)) := by fun_prop
    have hre : (K β).re = ∫ u : ℝ in (0 : ℝ)..(1 / Δ), Real.cos (β * u) := by
      dsimp [K]
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
      rw [show (∫ u in Set.Ioc (0 : ℝ) (1 / Δ), Complex.exp (((-β * (-u) : ℝ) : ℂ) * Complex.I)).re =
            ∫ u in Set.Ioc (0 : ℝ) (1 / Δ), (Complex.exp (((-β * (-u) : ℝ) : ℂ) * Complex.I)).re from
          (Complex.reCLM.integral_comp_comm hc.integrableOn_Ioc).symm]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      change (Complex.exp (((-β * (-u) : ℝ) : ℂ) * Complex.I)).re = Real.cos (β * u)
      rw [Complex.exp_ofReal_mul_I_re]; congr 1; ring
    exact hb.trans (hre ▸ Complex.re_le_norm _)
  have hK_decay : ∀ β : ℝ, ‖K β‖ ≤ 3 / (Δ + |β|) := fun β => ShortAP.boxKernel_decay hΔ β
  have hP_bd : ∀ β : ℝ, ‖P β‖ ≤ ∑ n ∈ s, ‖c' n‖ := by
    intro β
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint_rhs : Integrable (fun β : ℝ => ‖K β * P β‖ ^ 2) := by
    set M := ∑ n ∈ s, ‖c' n‖
    have hcont : Continuous (fun β : ℝ => ‖K β * P β‖ ^ 2) := (hKcont.mul hPcont).norm.pow 2
    have hdom : Integrable (fun β : ℝ => (9 * M ^ 2 / min 1 (Δ ^ 2)) * (1 + β ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun β => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have h1 : ‖K β‖ ^ 2 ≤ (3 / (Δ + |β|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hK_decay β) 2
    have h2 : ‖P β‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hP_bd β) 2
    have hden_pos : 0 < min 1 (Δ ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hΔ)
    have hden : min 1 (Δ ^ 2) * (1 + β ^ 2) ≤ (Δ + |β|) ^ 2 := by
      have h1' : min 1 (Δ ^ 2) ≤ Δ ^ 2 := min_le_right _ _
      have h2' : min 1 (Δ ^ 2) ≤ 1 := min_le_left _ _
      have hsq : |β| ^ 2 = β ^ 2 := sq_abs β
      nlinarith [mul_nonneg hΔ.le (abs_nonneg β), sq_nonneg β]
    calc ‖K β‖ ^ 2 * ‖P β‖ ^ 2
        ≤ (3 / (Δ + |β|)) ^ 2 * M ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = (9 * M ^ 2) / (Δ + |β|) ^ 2 := by rw [div_pow]; ring
      _ ≤ (9 * M ^ 2) / (min 1 (Δ ^ 2) * (1 + β ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (9 * M ^ 2 / min 1 (Δ ^ 2)) * (1 + β ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hstep1 : (∫ β : ℝ in (-Δ)..Δ, ‖P β‖ ^ 2) ≤
      (2 * Δ) ^ 2 * ∫ β : ℝ, ‖K β * P β‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc ∫ β in Set.Ioc (-Δ) Δ, ‖P β‖ ^ 2
        ≤ ∫ β in Set.Ioc (-Δ) Δ, (2 * Δ) ^ 2 * ‖K β * P β‖ ^ 2 := by
          refine setIntegral_mono_on (hPcont.norm.pow 2).integrableOn_Ioc
            (hint_rhs.const_mul _).integrableOn measurableSet_Ioc fun β hβ => ?_
          have habs : |β| ≤ Δ := abs_le.mpr ⟨hβ.1.le, hβ.2⟩
          have hk := hK_lower β habs
          have h1 : 1 ≤ (2 * Δ) * ‖K β‖ := by
            have := (div_le_iff₀ (by positivity : 0 < 2 * Δ)).mp hk
            linarith
          have h2 : ‖P β‖ ≤ (2 * Δ) * ‖K β * P β‖ := by
            rw [norm_mul, ← mul_assoc]
            exact le_mul_of_one_le_left (norm_nonneg _) h1
          have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          rwa [mul_pow] at h3
      _ ≤ ∫ β : ℝ, (2 * Δ) ^ 2 * ‖K β * P β‖ ^ 2 :=
          setIntegral_le_integral (hint_rhs.const_mul _) (ae_of_all _ fun _ => by positivity)
      _ = (2 * Δ) ^ 2 * ∫ β : ℝ, ‖K β * P β‖ ^ 2 := integral_const_mul _ _
  have hstep2 : ∫ β : ℝ, ‖K β * P β‖ ^ 2 =
      (2 * Real.pi) * ∫ v : ℝ, ‖∑ n ∈ s.filter (fun n => v < a n ∧ a n ≤ v + 1 / Δ), c' n‖ ^ 2 := by
    exact hwp.symm
  have hstep3 : ∫ v : ℝ, ‖∑ n ∈ s.filter (fun n => v < a n ∧ a n ≤ v + 1 / Δ), c' n‖ ^ 2 =
      (2 * Real.pi) * ∫ x : ℝ, ‖addSeg s c x (x + 1 / (2 * Real.pi * Δ))‖ ^ 2 := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let f : ℝ → ℝ := fun v => ‖∑ n ∈ s.filter (fun n => v < a n ∧ a n ≤ v + 1 / Δ), c' n‖ ^ 2
    have hcomp := Measure.integral_comp_mul_left f (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr h2pi), smul_eq_mul] at hcomp
    have hfeq : ∀ x : ℝ, f (2 * Real.pi * x) = ‖addSeg s c x (x + 1 / (2 * Real.pi * Δ))‖ ^ 2 := by
      intro x
      dsimp [f, addSeg, a, c']
      have hfilt : s.filter (fun n : ℕ => 2 * Real.pi * x < 2 * Real.pi * (n : ℝ) ∧
            2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * x + 1 / Δ) =
          s.filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + 1 / (2 * Real.pi * Δ)) := by
        refine Finset.filter_congr fun n _ => ?_
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨by nlinarith, ?_⟩
          have h3 : 2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * (x + 1 / (2 * Real.pi * Δ)) := by
            have : 2 * Real.pi * (x + 1 / (2 * Real.pi * Δ)) = 2 * Real.pi * x + 1 / Δ := by
              field_simp [h2pi.ne', hΔ.ne']
            linarith
          nlinarith
        · rintro ⟨h1, h2⟩
          refine ⟨by nlinarith, ?_⟩
          have : 2 * Real.pi * (x + 1 / (2 * Real.pi * Δ)) = 2 * Real.pi * x + 1 / Δ := by
            field_simp [h2pi.ne', hΔ.ne']
          nlinarith
      rw [hfilt]
      have hconj : star (∑ n ∈ s.filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + 1 / (2 * Real.pi * Δ)), c n) =
          ∑ n ∈ s.filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + 1 / (2 * Real.pi * Δ)), star (c n) :=
        star_sum _ _
      simp only [← Complex.star_def]
      rw [← hconj, norm_star]
    have hmul : ∫ x : ℝ, f (2 * Real.pi * x) = (2 * Real.pi)⁻¹ * ∫ v : ℝ, f v := hcomp
    simp_rw [hfeq] at hmul
    rw [eq_inv_mul_iff_mul_eq₀ h2pi.ne'] at hmul
    exact hmul.symm
  simp_rw [hnormP]
  calc ∫ β : ℝ in (-Δ)..Δ, ‖P β‖ ^ 2
      ≤ (2 * Δ) ^ 2 * ∫ β : ℝ, ‖K β * P β‖ ^ 2 := hstep1
    _ = (2 * Δ) ^ 2 * ((2 * Real.pi) * ((2 * Real.pi) *
          ∫ x : ℝ, ‖addSeg s c x (x + 1 / (2 * Real.pi * Δ))‖ ^ 2)) := by rw [hstep2, hstep3]
    _ = 16 * Real.pi ^ 2 * Δ ^ 2 *
          ∫ x : ℝ, ‖addSeg s c x (x + 1 / (2 * Real.pi * Δ))‖ ^ 2 := by ring

/-- Additive-to-Mellin transfer with explicit large-sieve remainder tail cell. -/
theorem arc_to_mellin_and_tail {ι : Type*} (I : Finset ι)
    (s : Finset ℕ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hs : ∀ m ∈ s, M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * M₁)
    {Δ' : ℝ} (hΔ' : 4 / M₁ ≤ Δ')
    (J : ℕ) (hJ : 1 ≤ J) (α : ι → ℕ → ℂ)
    (hgrid : ∀ (c : ℕ → ℂ) (T : ℝ) (hT : 0 < T) (u w : ℝ),
      Real.exp u ≤ w → w < Real.exp (u + (J : ℝ) / T) →
      let k : ℕ := ⌊T * (Real.log w - u)⌋₊
      let vk : ℝ := Real.exp (u + (k : ℝ) / T)
      ‖addSeg s c (Real.exp u) w‖ ^ 2 ≤
        2 * (J : ℝ) * (∑ i ∈ Finset.range J, ‖logWin s c T (u + (i : ℝ) / T)‖ ^ 2) +
        2 * ‖addSeg s c vk w‖ ^ 2) :
    let h' : ℝ := 1 / (2 * Real.pi * Δ')
    let T : ℝ := Real.pi * (J : ℝ) * M₁ * Δ'
    let v_tail : ℝ → ℝ := fun x =>
      Real.exp (Real.log x + (⌊T * (Real.log (x + h') - Real.log x)⌋₊ : ℝ) / T)
    (∑ idx ∈ I, ∫ β : ℝ in (-Δ')..Δ', ‖∑ m ∈ s, α idx m * Ex ((m : ℝ) * β)‖ ^ 2) ≤
      (576 / (Real.pi * M₁)) *
        (∫ t : ℝ, (T / (T + |t|)) ^ 2 *
          (∑ idx ∈ I, ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2)) +
      (32 * Real.pi ^ 2 * Δ' ^ 2) *
        (∫ x in Set.Icc (M₁ / 2) (4 * M₁),
          (∑ idx ∈ I, ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2)) := by
  intro h' T v_tail
  have hΔ_pos : 0 < Δ' := lt_of_lt_of_le (by positivity) hΔ'
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hT_ge1 : 1 ≤ T := by
    have h1 : 4 * Real.pi * (J : ℝ) ≤ T := by
      dsimp [T]
      have hmul : 4 ≤ M₁ * Δ' := by have := (div_le_iff₀ hM₁).mp hΔ'; linarith
      have hpiJ : 0 ≤ Real.pi * (J : ℝ) := mul_nonneg Real.pi_pos.le hJ_pos.le
      nlinarith [hmul, hpiJ]
    have h2 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    nlinarith [Real.pi_gt_three]
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hh'_pos : 0 < h' := by dsimp [h']; positivity
  have hh'_le : h' ≤ M₁ / 2 := by
    dsimp [h']
    have h1 : 4 ≤ M₁ * Δ' := by
      have := (div_le_iff₀ hM₁).mp hΔ'; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three]
  have hs_pos : ∀ m ∈ s, 0 < m := fun m hm => by
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hM₁ (hs m hm).1
    exact_mod_cast this
  -- Step 1: Apply additive_fourier_cutoff to each idx ∈ I
  have hcut : ∀ idx ∈ I,
      (∫ β : ℝ in (-Δ')..Δ', ‖∑ m ∈ s, α idx m * Ex ((m : ℝ) * β)‖ ^ 2) ≤
        16 * Real.pi ^ 2 * Δ' ^ 2 * ∫ x : ℝ, ‖addSeg s (α idx) x (x + h')‖ ^ 2 :=
    fun idx _ => additive_fourier_cutoff s (α idx) hΔ_pos
  -- Support of addSeg s c x (x + h') is contained in Icc (M₁ / 2) (4 * M₁)
  have hsupp : ∀ (c : ℕ → ℂ) (x : ℝ), x ∉ Set.Icc (M₁ / 2) (4 * M₁) →
      addSeg s c x (x + h') = 0 := by
    intro c x hx
    dsimp [addSeg]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨hms, h1, h2⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hm2⟩ := hs m hms
    exfalso; apply hx
    refine ⟨?_, ?_⟩ <;> linarith
  -- Integrability of addSeg on Icc (M₁/2) (4*M₁) (bounded measurable function on finite measure set)
  have hmeas_addSeg : ∀ (c : ℕ → ℂ) (f1 f2 : ℝ → ℝ), Measurable f1 → Measurable f2 →
      Measurable (fun x => ‖addSeg s c (f1 x) (f2 x)‖ ^ 2) := by
    intro c f1 f2 hf1 hf2
    have h1 : Measurable (fun x => addSeg s c (f1 x) (f2 x)) := by
      have heq : (fun x => addSeg s c (f1 x) (f2 x)) = fun x =>
          ∑ m ∈ s, (if f1 x < (m : ℝ) ∧ (m : ℝ) ≤ f2 x then c m else 0) := by
        ext x; dsimp [addSeg]; rw [Finset.sum_filter]
      rw [heq]
      refine Finset.measurable_sum s fun m _ => ?_
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_lt hf1 measurable_const).inter (measurableSet_le measurable_const hf2)
    exact (h1.norm).pow_const 2
  have hbd_addSeg : ∀ (c : ℕ → ℂ) (y w : ℝ), ‖addSeg s c y w‖ ^ 2 ≤ (∑ m ∈ s, ‖c m‖) ^ 2 := by
    intro c y w
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    dsimp [addSeg]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
  have hint_Icc : ∀ (c : ℕ → ℂ) (f1 f2 : ℝ → ℝ), Measurable f1 → Measurable f2 →
      IntegrableOn (fun x => ‖addSeg s c (f1 x) (f2 x)‖ ^ 2) (Set.Icc (M₁ / 2) (4 * M₁)) := by
    intro c f1 f2 hf1 hf2
    refine (integrableOn_const (C := (∑ m ∈ s, ‖c m‖) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      (hmeas_addSeg c f1 f2 hf1 hf2).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbd_addSeg c (f1 x) (f2 x)
  have hmeas_vtail : Measurable v_tail := by
    dsimp [v_tail]
    have hlog1 : Measurable (fun x : ℝ => Real.log x) := Real.measurable_log
    have hlog2 : Measurable (fun x : ℝ => Real.log (x + h')) := Real.measurable_log.comp (measurable_id.add_const h')
    have hfl : Measurable (fun x : ℝ => (⌊T * (Real.log (x + h') - Real.log x)⌋₊ : ℝ)) :=
      (measurable_from_top.comp (Nat.measurable_floor.comp (measurable_const.mul (hlog2.sub hlog1))))
    exact Real.measurable_exp.comp (hlog1.add (hfl.div_const T))
  -- For each x ∈ Icc (M₁/2) (4*M₁), apply hgrid with u = log x, w = x + h'
  have hgrid_x : ∀ (c : ℕ → ℂ) (x : ℝ), x ∈ Set.Icc (M₁ / 2) (4 * M₁) →
      ‖addSeg s c x (x + h')‖ ^ 2 ≤
        2 * (J : ℝ) * (∑ j ∈ Finset.range J, ‖logWin s c T (Real.log x + (j : ℝ) / T)‖ ^ 2) +
        2 * ‖addSeg s c (v_tail x) (x + h')‖ ^ 2 := by
    intro c x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hl : Real.exp (Real.log x) ≤ x + h' := by rw [Real.exp_log hx_pos]; linarith
    have hw : x + h' < Real.exp (Real.log x + (J : ℝ) / T) := by
      rw [Real.exp_add, Real.exp_log hx_pos]
      have h1 : 1 + (J : ℝ) / T < Real.exp ((J : ℝ) / T) := by
        have := Real.add_one_lt_exp (div_pos hJ_pos hT_pos).ne'
        linarith
      have h2 : h' / x ≤ (J : ℝ) / T := by
        have hJT : (J : ℝ) / T = 1 / (Real.pi * M₁ * Δ') := by
          dsimp [T]; field_simp [hJ_pos.ne', Real.pi_pos.ne', hM₁.ne', hΔ_pos.ne']
        rw [hJT]
        dsimp [h']
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpiΔ : 0 ≤ Real.pi * Δ' := mul_nonneg Real.pi_pos.le hΔ_pos.le
        have : M₁ / 2 ≤ x := hx.1
        nlinarith [hpiΔ]
      have h3 : h' ≤ x * ((J : ℝ) / T) := by rw [mul_comm]; exact (div_le_iff₀ hx_pos).mp h2
      nlinarith
    have hg := hgrid c T hT_pos (Real.log x) (x + h') hl hw
    rw [Real.exp_log hx_pos] at hg
    exact hg
  -- Bound ∫_{Icc (M₁/2) (4*M₁)} ‖logWin s c T (log x + j/T)‖² dx via multiplicative_window_frequency_bound
  have hlogWin_int : ∀ (c : ℕ → ℂ) (j : ℕ),
      ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖logWin s c T (Real.log x + (j : ℝ) / T)‖ ^ 2 ≤
        (18 * M₁ / (Real.pi * T ^ 2)) *
          ∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, c m * mPhase t m‖ ^ 2 := by
    intro c j
    let g : ℝ → ℝ := fun y =>
      ‖∑ m ∈ s.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp (1 / T)), c m‖ ^ 2
    have hgw : ∀ x : ℝ, 0 < x →
        ‖logWin s c T (Real.log x + (j : ℝ) / T)‖ ^ 2 = g (x * Real.exp ((j : ℝ) / T)) := by
      intro x hx
      dsimp [logWin, g]
      congr 3
      refine Finset.filter_congr fun m hm => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hs_pos m hm
      have h1 : Real.log (x * Real.exp ((j : ℝ) / T)) = Real.log x + (j : ℝ) / T := by
        rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
      have h2 : Real.log (x * Real.exp ((j : ℝ) / T) * Real.exp (1 / T)) =
          Real.log x + (j : ℝ) / T + 1 / T := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', h1, Real.log_exp]
      rw [← h2, ← h1, Real.log_lt_log_iff (by positivity) hm_pos, Real.log_le_log_iff hm_pos (by positivity)]
    have hfreq := ShortAP.multiplicative_window_frequency_bound s hs_pos c hT_ge1
    -- g (x * exp(j/T)) ≤ (4 * M₁) * (x⁻¹ * g (x * exp(j/T))) on Icc (M₁/2) (4*M₁)
    -- Change variable y = x * exp(j/T) on Ioi 0: ∫_{Ioi 0} x⁻¹ g(x * a) dx = ∫_{Ioi 0} y⁻¹ g(y) dy!
    have hscale : ∫ x in Set.Ioi (0 : ℝ), x⁻¹ * g (x * Real.exp ((j : ℝ) / T)) =
        ∫ y in Set.Ioi (0 : ℝ), y⁻¹ * g y := by
      set a : ℝ := Real.exp ((j : ℝ) / T)
      have ha : 0 < a := Real.exp_pos _
      have hcomp := MeasureTheory.integral_comp_mul_right_Ioi (fun y => y⁻¹ * g y) 0 ha
      simp only [zero_mul, smul_eq_mul] at hcomp
      -- hcomp : ∫ x in Ioi 0, (x * a)⁻¹ * g (x * a) = a⁻¹ * ∫ y in Ioi 0, y⁻¹ * g y
      have hrew : ∀ x : ℝ, (x * a)⁻¹ * g (x * a) = a⁻¹ * (x⁻¹ * g (x * a)) := by
        intro x; rw [mul_inv]; ring
      simp_rw [hrew, integral_const_mul] at hcomp
      exact mul_left_cancel₀ (inv_ne_zero ha.ne') hcomp
    have hmeas_g : Measurable g := by
      have heq : g = fun y => ‖addSeg s c y (y * Real.exp (1 / T))‖ ^ 2 := rfl
      rw [heq]
      exact hmeas_addSeg c id (fun y => y * Real.exp (1 / T)) measurable_id (measurable_id.mul_const _)
    have hint_y : IntegrableOn (fun y : ℝ => y⁻¹ * g y) (Set.Ioi 0) := by
      -- g y = 0 unless y ∈ [M₁ * exp(-1/T), 4*M₁]
      have hsupp_g : ∀ y : ℝ, y ∉ Set.Icc (M₁ * Real.exp (-(1 / T))) (4 * M₁) → g y = 0 := by
        intro y hy
        dsimp [g]
        have hsum0 : ∑ m ∈ s.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ y * Real.exp (1 / T)), c m = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          obtain ⟨hms, h1, h2⟩ := Finset.mem_filter.mp hm
          obtain ⟨hm1, hm2⟩ := hs m hms
          exfalso; apply hy
          refine ⟨?_, by linarith⟩
          have h3 : M₁ ≤ y * Real.exp (1 / T) := hm1.trans h2
          have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(1 / T))).le
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h4
          exact h4
        rw [hsum0, norm_zero, zero_pow two_ne_zero]
      set a₀ := M₁ * Real.exp (-(1 / T))
      have ha₀ : 0 < a₀ := by positivity
      have hsub : Set.Icc a₀ (4 * M₁) ⊆ Set.Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le ha₀ hy.1
      have hbd_on : IntegrableOn (fun y : ℝ => y⁻¹ * g y) (Set.Icc a₀ (4 * M₁)) := by
        refine (integrableOn_const (C := a₀⁻¹ * (∑ m ∈ s, ‖c m‖) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
          ((measurable_id.inv).mul hmeas_g).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le ha₀ hy.1).le) (sq_nonneg _))]
        exact mul_le_mul (inv_anti₀ ha₀ hy.1) (hbd_addSeg c y (y * Real.exp (1 / T))) (sq_nonneg _) (by positivity)
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have heq_ind : (Set.Ioi (0 : ℝ)).indicator (fun y => y⁻¹ * g y) =
          (Set.Icc a₀ (4 * M₁)).indicator (fun y => y⁻¹ * g y) := by
        ext y
        by_cases hy : y ∈ Set.Icc a₀ (4 * M₁)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hsub hy)]
        · rw [Set.indicator_of_notMem hy]
          by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hy0, hsupp_g y hy, mul_zero]
          · rw [Set.indicator_of_notMem hy0]
      rw [heq_ind, integrable_indicator_iff measurableSet_Icc]
      exact hbd_on
    have hint_x : IntegrableOn (fun x : ℝ => x⁻¹ * g (x * Real.exp ((j : ℝ) / T))) (Set.Ioi 0) := by
      set a : ℝ := Real.exp ((j : ℝ) / T)
      have ha : 0 < a := Real.exp_pos _
      have hy_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun y => y⁻¹ * g y)) :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hint_y
      have hcomp_ind : Integrable (fun x => (Set.Ioi (0 : ℝ)).indicator (fun y => y⁻¹ * g y) (x * a)) :=
        hy_ind.comp_mul_right' ha.ne'
      have h1 : IntegrableOn (fun x => (x * a)⁻¹ * g (x * a)) (Set.Ioi 0) := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine hcomp_ind.congr (ae_of_all _ fun x => ?_)
        dsimp only
        by_cases hx : 0 < x
        · have hxa : x * a ∈ Set.Ioi (0 : ℝ) := mul_pos hx ha
          rw [Set.indicator_of_mem hxa, Set.indicator_of_mem hx]
        · have hxa : x * a ∉ Set.Ioi (0 : ℝ) := by
            intro h; exact hx (pos_of_mul_pos_left h ha.le)
          rw [Set.indicator_of_notMem hxa, Set.indicator_of_notMem hx]
      have h2 : IntegrableOn (fun x => a * ((x * a)⁻¹ * g (x * a))) (Set.Ioi 0) := h1.const_mul a
      refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
      dsimp only; rw [mul_inv]; field_simp [ha.ne']
    have hIcc_le : ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖logWin s c T (Real.log x + (j : ℝ) / T)‖ ^ 2 ≤
        (4 * M₁) * ∫ y in Set.Ioi (0 : ℝ), y⁻¹ * g y := by
      rw [← hscale, ← integral_const_mul]
      have hsub : Set.Icc (M₁ / 2) (4 * M₁) ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le (by positivity) hx.1
      calc ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖logWin s c T (Real.log x + (j : ℝ) / T)‖ ^ 2
          ≤ ∫ x in Set.Icc (M₁ / 2) (4 * M₁), (4 * M₁) * (x⁻¹ * g (x * Real.exp ((j : ℝ) / T))) := by
            have hmeasL : Measurable (fun x : ℝ => ‖logWin s c T (Real.log x + (j : ℝ) / T)‖ ^ 2) := by
              have : (fun x : ℝ => ‖logWin s c T (Real.log x + (j : ℝ) / T)‖ ^ 2) =
                  fun x => ‖∑ m ∈ s, (if Real.log x + (j : ℝ) / T < Real.log (m : ℝ) ∧
                    Real.log (m : ℝ) ≤ Real.log x + (j : ℝ) / T + 1 / T then c m else 0)‖ ^ 2 := by
                ext x; dsimp [logWin]; rw [Finset.sum_filter]
              rw [this]
              refine ((Finset.measurable_sum s fun m _ => Measurable.ite ?_ measurable_const measurable_const).norm).pow_const 2
              exact (measurableSet_lt (Real.measurable_log.add_const _) measurable_const).inter
                (measurableSet_le measurable_const ((Real.measurable_log.add_const _).add_const _))
            have hintL : IntegrableOn (fun x => ‖logWin s c T (Real.log x + (j : ℝ) / T)‖ ^ 2)
                (Set.Icc (M₁ / 2) (4 * M₁)) := by
              refine (integrableOn_const (C := (∑ m ∈ s, ‖c m‖) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
                hmeasL.aestronglyMeasurable (ae_of_all _ fun x => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              dsimp [logWin]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
            refine setIntegral_mono_on hintL ((hint_x.mono_set hsub).const_mul (4 * M₁))
              measurableSet_Icc fun x hx => ?_
            have hx_pos : 0 < x := by linarith [hx.1]
            rw [hgw x hx_pos]
            have h1 : 1 ≤ (4 * M₁) * x⁻¹ := by
              rw [← div_eq_mul_inv, one_le_div hx_pos]; exact hx.2
            have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ g (x * Real.exp ((j : ℝ) / T)) by dsimp [g]; positivity)
            simpa only [one_mul, mul_assoc] using h2
        _ ≤ ∫ x in Set.Ioi (0 : ℝ), (4 * M₁) * (x⁻¹ * g (x * Real.exp ((j : ℝ) / T))) := by
            refine setIntegral_mono_set (hint_x.const_mul (4 * M₁)) ?_ hsub.eventuallySubset
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hx0 : 0 < x := hx
            exact mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hx0.le) (sq_nonneg _))
    -- Combine hIcc_le with ShortAP.multiplicative_window_frequency_bound
    have hfreq' : ∫ y in Set.Ioi (0 : ℝ), y⁻¹ * g y ≤
        (9 / (2 * Real.pi * T ^ 2)) *
          ∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, c m * mPhase t m‖ ^ 2 := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hdiv := (le_div_iff₀' h2pi).mpr hfreq
      refine hdiv.trans_eq ?_
      have hrew : ∀ t : ℝ, (‖∑ m ∈ s, Complex.exp (((-t * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c m‖ / (T + |t|)) ^ 2 =
          (1 / T ^ 2) * ((T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, c m * mPhase t m‖ ^ 2) := by
        intro t
        have hcomm : ∑ m ∈ s, Complex.exp (((-t * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c m =
            ∑ m ∈ s, c m * mPhase t m := by
          refine Finset.sum_congr rfl fun m _ => by dsimp [mPhase]; ring
        rw [hcomm, div_pow, div_pow]
        field_simp [hT_pos.ne', (add_pos_of_pos_of_nonneg hT_pos (abs_nonneg t)).ne']
      change 9 * (∫ t : ℝ, (‖∑ m ∈ s, Complex.exp (((-t * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c m‖ / (T + |t|)) ^ 2) / (2 * Real.pi) = _
      simp_rw [hrew, integral_const_mul]
      field_simp [Real.pi_pos.ne', hT_pos.ne']
    calc ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖logWin s c T (Real.log x + (j : ℝ) / T)‖ ^ 2
        ≤ (4 * M₁) * ∫ y in Set.Ioi (0 : ℝ), y⁻¹ * g y := hIcc_le
      _ ≤ (4 * M₁) * ((9 / (2 * Real.pi * T ^ 2)) *
            ∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, c m * mPhase t m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hfreq' (by positivity)
      _ = (18 * M₁ / (Real.pi * T ^ 2)) *
            ∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, c m * mPhase t m‖ ^ 2 := by ring
  -- Combine per-idx bounds and swap finite sums with integrals
  have hper_idx : ∀ idx ∈ I,
      (∫ β : ℝ in (-Δ')..Δ', ‖∑ m ∈ s, α idx m * Ex ((m : ℝ) * β)‖ ^ 2) ≤
        (576 / (Real.pi * M₁)) *
          (∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2) +
        (32 * Real.pi ^ 2 * Δ' ^ 2) *
          (∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2) := by
    intro idx hidx
    have h1 := hcut idx hidx
    -- Restrict ∫ x : ℝ to Set.Icc (M₁ / 2) (4 * M₁) using hsupp
    have hrest : ∫ x : ℝ, ‖addSeg s (α idx) x (x + h')‖ ^ 2 =
        ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) x (x + h')‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Set.Icc (M₁ / 2) (4 * M₁)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; dsimp only; rw [hsupp (α idx) x hx, norm_zero, zero_pow two_ne_zero]
    rw [hrest] at h1
    have hint_logWin : ∀ j ∈ Finset.range J,
        IntegrableOn (fun x => ‖logWin s (α idx) T (Real.log x + (j : ℝ) / T)‖ ^ 2)
          (Set.Icc (M₁ / 2) (4 * M₁)) := by
      intro j _
      have hmeasL : Measurable (fun x : ℝ => ‖logWin s (α idx) T (Real.log x + (j : ℝ) / T)‖ ^ 2) := by
        have : (fun x : ℝ => ‖logWin s (α idx) T (Real.log x + (j : ℝ) / T)‖ ^ 2) =
            fun x => ‖∑ m ∈ s, (if Real.log x + (j : ℝ) / T < Real.log (m : ℝ) ∧
              Real.log (m : ℝ) ≤ Real.log x + (j : ℝ) / T + 1 / T then α idx m else 0)‖ ^ 2 := by
          ext x; dsimp [logWin]; rw [Finset.sum_filter]
        rw [this]
        refine ((Finset.measurable_sum s fun m _ => Measurable.ite ?_ measurable_const measurable_const).norm).pow_const 2
        exact (measurableSet_lt (Real.measurable_log.add_const _) measurable_const).inter
          (measurableSet_le measurable_const ((Real.measurable_log.add_const _).add_const _))
      refine (integrableOn_const (C := (∑ m ∈ s, ‖α idx m‖) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        hmeasL.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      dsimp [logWin]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
    have hint_L := hint_Icc (α idx) id (fun x => x + h') measurable_id (measurable_id.add_const h')
    have hint_tail := hint_Icc (α idx) v_tail (fun x => x + h') hmeas_vtail (measurable_id.add_const h')
    have hint_rhs : IntegrableOn
        (fun x => 2 * (J : ℝ) * (∑ j ∈ Finset.range J, ‖logWin s (α idx) T (Real.log x + (j : ℝ) / T)‖ ^ 2) +
          2 * ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2)
        (Set.Icc (M₁ / 2) (4 * M₁)) :=
      ((integrable_finsetSum (Finset.range J) hint_logWin).const_mul _).add (hint_tail.const_mul 2)
    have h2 : ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) x (x + h')‖ ^ 2 ≤
        2 * (J : ℝ) * (∑ j ∈ Finset.range J,
          ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖logWin s (α idx) T (Real.log x + (j : ℝ) / T)‖ ^ 2) +
        2 * ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2 := by
      calc ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) x (x + h')‖ ^ 2
          ≤ ∫ x in Set.Icc (M₁ / 2) (4 * M₁),
              (2 * (J : ℝ) * (∑ j ∈ Finset.range J, ‖logWin s (α idx) T (Real.log x + (j : ℝ) / T)‖ ^ 2) +
                2 * ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2) :=
            setIntegral_mono_on hint_L hint_rhs measurableSet_Icc (hgrid_x (α idx))
        _ = _ := by
            rw [integral_add ((integrable_finsetSum (Finset.range J) hint_logWin).const_mul _) (hint_tail.const_mul 2),
                integral_const_mul, integral_const_mul, integral_finsetSum (Finset.range J) hint_logWin]
    have h3 : ∑ j ∈ Finset.range J,
          ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖logWin s (α idx) T (Real.log x + (j : ℝ) / T)‖ ^ 2 ≤
        (J : ℝ) * ((18 * M₁ / (Real.pi * T ^ 2)) *
          ∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2) := by
      calc _ ≤ ∑ _j ∈ Finset.range J, ((18 * M₁ / (Real.pi * T ^ 2)) *
              ∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hlogWin_int (α idx) j
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hconst_eq : (16 * Real.pi ^ 2 * Δ' ^ 2) * (2 * (J : ℝ) * ((J : ℝ) * (18 * M₁ / (Real.pi * T ^ 2)))) =
        576 / (Real.pi * M₁) := by
      dsimp [T]
      field_simp [Real.pi_pos.ne', hJ_pos.ne', hM₁.ne', hΔ_pos.ne']
      ring
    have h4 : (16 * Real.pi ^ 2 * Δ' ^ 2) *
          (2 * (J : ℝ) * (∑ j ∈ Finset.range J,
            ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖logWin s (α idx) T (Real.log x + (j : ℝ) / T)‖ ^ 2) +
          2 * ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2) ≤
        (576 / (Real.pi * M₁)) *
          (∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2) +
        (32 * Real.pi ^ 2 * Δ' ^ 2) *
          (∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 16 * Real.pi ^ 2 * Δ' ^ 2 * (2 * (J : ℝ)) by positivity)
      have hrew1 : (16 * Real.pi ^ 2 * Δ' ^ 2 * (2 * (J : ℝ))) *
            ((J : ℝ) * ((18 * M₁ / (Real.pi * T ^ 2)) *
              ∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2)) =
          (576 / (Real.pi * M₁)) *
            (∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2) := by
        rw [← hconst_eq]; ring
      rw [hrew1] at hmul
      have hrew2 : (16 * Real.pi ^ 2 * Δ' ^ 2) *
          (2 * (J : ℝ) * (∑ j ∈ Finset.range J,
            ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖logWin s (α idx) T (Real.log x + (j : ℝ) / T)‖ ^ 2) +
          2 * ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2) =
          (16 * Real.pi ^ 2 * Δ' ^ 2 * (2 * (J : ℝ))) *
            (∑ j ∈ Finset.range J, ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖logWin s (α idx) T (Real.log x + (j : ℝ) / T)‖ ^ 2) +
          (32 * Real.pi ^ 2 * Δ' ^ 2) *
            (∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2) := by ring
      rw [hrew2]; linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h4)
  -- Sum hper_idx over idx ∈ I and pull ∑ idx inside the two integrals
  have hint_mellin : ∀ idx ∈ I,
      Integrable (fun t : ℝ => (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2) := by
    intro idx _
    set M := ∑ m ∈ s, ‖α idx m‖
    have hcont : Continuous (fun t : ℝ => (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2) := by
      have hc1 : Continuous (fun t : ℝ => (T / (T + |t|)) ^ 2) :=
        (continuous_const.div (continuous_const.add continuous_abs)
          (fun t => (add_pos_of_pos_of_nonneg hT_pos (abs_nonneg t)).ne')).pow 2
      have hc2 : Continuous (fun t : ℝ => ‖∑ m ∈ s, α idx m * mPhase t m‖) :=
        (continuous_finset_sum _ fun m _ => continuous_const.mul (by unfold mPhase; fun_prop)).norm
      exact hc1.mul ((continuous_pow 2).comp hc2)
    have hdom : Integrable (fun t : ℝ => (T ^ 2 * M ^ 2 / min 1 (T ^ 2)) * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hP : ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2 ≤ M ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
      refine Finset.sum_congr rfl fun m _ => by rw [norm_mul, mPhase, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hden_pos : 0 < min 1 (T ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hT_pos)
    have hden : min 1 (T ^ 2) * (1 + t ^ 2) ≤ (T + |t|) ^ 2 := by
      have h1' : min 1 (T ^ 2) ≤ T ^ 2 := min_le_right _ _
      have h2' : min 1 (T ^ 2) ≤ 1 := min_le_left _ _
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [mul_nonneg hT_pos.le (abs_nonneg t), sq_nonneg t]
    calc (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2
        ≤ (T / (T + |t|)) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
      _ = (T ^ 2 * M ^ 2) / (T + |t|) ^ 2 := by rw [div_pow]; ring
      _ ≤ (T ^ 2 * M ^ 2) / (min 1 (T ^ 2) * (1 + t ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (T ^ 2 * M ^ 2 / min 1 (T ^ 2)) * (1 + t ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  calc ∑ idx ∈ I, ∫ β : ℝ in (-Δ')..Δ', ‖∑ m ∈ s, α idx m * Ex ((m : ℝ) * β)‖ ^ 2
      ≤ ∑ idx ∈ I, ((576 / (Real.pi * M₁)) *
            (∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2) +
          (32 * Real.pi ^ 2 * Δ' ^ 2) *
            (∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2)) :=
        Finset.sum_le_sum hper_idx
    _ = (576 / (Real.pi * M₁)) *
          (∑ idx ∈ I, ∫ t : ℝ, (T / (T + |t|)) ^ 2 * ‖∑ m ∈ s, α idx m * mPhase t m‖ ^ 2) +
        (32 * Real.pi ^ 2 * Δ' ^ 2) *
          (∑ idx ∈ I, ∫ x in Set.Icc (M₁ / 2) (4 * M₁), ‖addSeg s (α idx) (v_tail x) (x + h')‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
        rw [← integral_finsetSum I hint_mellin,
            ← integral_finsetSum I (fun idx _ => hint_Icc (α idx) v_tail (fun x => x + h') hmeas_vtail (measurable_id.add_const h'))]
        congr 1; congr 1; congr 1
        ext t
        rw [Finset.mul_sum]

end
end F2Ae58Part4

-- === part5_pieces.lean ===
open scoped BigOperators Classical
open Finset MeasureTheory Complex

namespace F2Ae58Part5
open F2Ae58Common

noncomputable section

/-- Reindexing bound: for `q = g * q'` and `d₁` coprime to `q'`, summing a `1`-periodic function
`F : ℝ → ℝ` (nonnegative) over `a` coprime to `q` at `a * d₁ / q'` is bounded by
`g * ∑_{a' < q', (a', q') = 1} F (a' / q')`. -/
lemma coprime_mul_div_sum_le {g q' d₁ : ℕ} (hg : 1 ≤ g) (hq' : 1 ≤ q') (hd₁ : d₁.Coprime q')
    (htot : (g * q').totient ≤ g * q'.totient)
    (F : ℕ → ℝ) (hFnn : ∀ k, 0 ≤ F k)
    (hFper : ∀ a b : ℕ, (a : ZMod q') = (b : ZMod q') → F a = F b) :
    (∑ a ∈ (Finset.range (g * q')).filter (fun a => a.Coprime (g * q')), F (a * d₁)) ≤
      (g : ℝ) * ∑ a' ∈ (Finset.range q').filter (fun a' => a'.Coprime q'), F a' := by
  let q := g * q'
  have hq_pos : 0 < q := Nat.mul_pos (by omega) (by omega)
  letI : NeZero q := ⟨hq_pos.ne'⟩
  letI : NeZero q' := ⟨by omega⟩
  have hdvd : q' ∣ q := dvd_mul_left q' g
  let φ : (ZMod q)ˣ →* (ZMod q')ˣ := ZMod.unitsMap hdvd
  let du : (ZMod q')ˣ := ZMod.unitOfCoprime d₁ hd₁
  let ψ : (ZMod q)ˣ → (ZMod q')ˣ := fun u => φ u * du
  have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective hdvd
  -- Convert LHS to sum over (ZMod q)ˣ
  have hLHS : (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), F (a * d₁)) =
      ∑ u : (ZMod q)ˣ, F ((ψ u : ZMod q').val) := by
    refine Finset.sum_bij (fun a ha => ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hEq
      have hval := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q).val) hEq
      simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast,
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] using hval
    · intro u _
      have hcop : (u : ZMod q).val.Coprime q :=
        (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      refine ⟨(u : ZMod q).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hcop⟩, ?_⟩
      ext; simp [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    · intro a ha
      apply hFper
      dsimp [ψ, φ, du]
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val, Units.val_mul, ZMod.coe_unitOfCoprime]
      congr 1
      change (a : ZMod q') = ((ZMod.castHom hdvd (ZMod q') (ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2 : ZMod q)))
      rw [ZMod.coe_unitOfCoprime, map_natCast]
  -- Convert RHS sum to sum over (ZMod q')ˣ
  have hRHS : (∑ a' ∈ (Finset.range q').filter (fun a' => a'.Coprime q'), F a') =
      ∑ v : (ZMod q')ˣ, F ((v : ZMod q').val) := by
    refine Finset.sum_bij (fun a' ha' => ZMod.unitOfCoprime a' (Finset.mem_filter.mp ha').2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hEq
      have hval := congrArg (fun u : (ZMod q')ˣ => (u : ZMod q').val) hEq
      simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast,
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] using hval
    · intro v _
      have hcop : (v : ZMod q').val.Coprime q' :=
        (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact v.isUnit)
      refine ⟨(v : ZMod q').val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hcop⟩, ?_⟩
      ext; simp [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    · intro a' _
      apply hFper
      simp [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  -- Fiber cardinality of ψ is exact q.totient / q'.totient ≤ g
  have hcard : ∀ v : (ZMod q')ˣ,
      (Finset.univ.filter (fun u : (ZMod q)ˣ => ψ u = v)).card ≤ g := by
    intro v
    have hfib_eq : Finset.univ.filter (fun u : (ZMod q)ˣ => ψ u = v) =
        Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = v * du⁻¹) := by
      ext u; simp [ψ, eq_mul_inv_iff_mul_eq]
    rw [hfib_eq]
    have hker_card : ∀ w : (ZMod q')ˣ,
        (Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = w)).card =
          (Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = 1)).card := by
      intro w
      obtain ⟨u₁, rfl⟩ := hsurj w
      refine Finset.card_bij (fun u _ => u₁⁻¹ * u) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_mul, map_inv, (Finset.mem_filter.mp hu).2, inv_mul_cancel]⟩
      · intro a _ b _ hEq; exact mul_left_cancel hEq
      · intro u hu
        exact ⟨u₁ * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_mul, (Finset.mem_filter.mp hu).2, mul_one]⟩, by simp⟩
    have htot_eq : q.totient = q'.totient * (Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = 1)).card := by
      have hs := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, ZMod.card_units_eq_totient] at hs
      rw [hs]; simp_rw [hker_card]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
    rw [hker_card]
    have hpos : 0 < q'.totient := Nat.totient_pos.mpr (by omega)
    have hle : q'.totient * (Finset.univ.filter (fun u : (ZMod q)ˣ => φ u = 1)).card ≤ q'.totient * g := by
      rw [← htot_eq, mul_comm]; exact htot
    exact Nat.le_of_mul_le_mul_left hle hpos
  rw [hLHS, hRHS, ← Finset.sum_fiberwise_of_maps_to (g := ψ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hconst : ∑ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => ψ u = v), F ((ψ u : ZMod q').val) =
      ((Finset.univ.filter (fun u : (ZMod q)ˣ => ψ u = v)).card : ℝ) * F ((v : ZMod q').val) := by
    have h1 : ∀ u ∈ Finset.univ.filter (fun u : (ZMod q)ˣ => ψ u = v),
        F ((ψ u : ZMod q').val) = F ((v : ZMod q').val) := fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard v) (hFnn _)

/-- Piece 1 (large `g = gcd(d, q) ≥ G₀`) pointwise additive large-sieve bound.
Handles both Piece 1 (`w d p = b p * Ex(d p β)`) and the large-`g` part of the remainder tail cell. -/
theorem large_g_pointwise_bound
    (R D G₀ M₀ H : ℕ) (hR : 1 ≤ R) (hD : 1 ≤ D) (hG₀ : 1 ≤ G₀)
    (SD : Finset ℕ) (hSD : ∀ d ∈ SD, D < d ∧ d ≤ 2 * D)
    (SP : Finset ℕ) (hSP : SP ⊆ Finset.Ico M₀ (M₀ + H))
    (c : ℕ → ℂ) {Cc Tq : ℝ} (hCc : 0 ≤ Cc) (hTq : 0 ≤ Tq)
    (hc : ∀ d ∈ SD, ‖c d‖ ≤ Cc)
    (hdiv_q : ∀ q ∈ Finset.Ico R (2 * R), (q.divisors.card : ℝ) ≤ Tq)
    (htot_mul : ∀ a b : ℕ, (a * b).totient ≤ a * b.totient)
    (w : ℕ → ℕ → ℂ) :
    (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖∑ d ∈ SD.filter (fun d => G₀ ≤ Nat.gcd d q),
          c d * ∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) ≤
    (Tq * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
      ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
        (g : ℝ) * (Real.pi * (H : ℝ) + (((2 * R / g : ℕ) : ℝ)) ^ 2) *
          ∑ d₁ ∈ Finset.Icc 1 (2 * D / g), ∑ p ∈ SP, ‖w (g * d₁) p‖ ^ 2 := by
  -- Step 1: For each (q, a), partition d by g = gcd d q and apply Cauchy-Schwarz over d
  have hCS : ∀ q ∈ Finset.Ico R (2 * R), ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖∑ d ∈ SD.filter (fun d => G₀ ≤ Nat.gcd d q),
          c d * ∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 ≤
      (Tq * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
        ∑ g ∈ q.divisors.filter (fun g => G₀ ≤ g ∧ g ≤ 2 * D),
          ∑ d₁ ∈ (Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g)),
            ‖∑ p ∈ SP, w (g * d₁) p * Ex (((p : ℝ) * (((a * d₁ : ℕ) : ℝ) / ((q / g : ℕ) : ℝ))))‖ ^ 2 := by
    intro q hq a _ha
    have hq_pos : 0 < q := lt_of_lt_of_le (by omega) (Finset.mem_Ico.mp hq).1
    have hq_lt : q < 2 * R := (Finset.mem_Ico.mp hq).2
    set S_q := SD.filter (fun d => G₀ ≤ Nat.gcd d q)
    -- Map d ∈ S_q injectively into Σ g ∈ q.divisors.filter (G₀ ≤ g ∧ g ≤ 2*D), Icc 1 (2*D/g).filter (Coprime · (q/g))
    let Gq := q.divisors.filter (fun g => G₀ ≤ g ∧ g ≤ 2 * D)
    let Pq : Finset (Σ g : ℕ, ℕ) := Gq.sigma (fun g => (Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g)))
    let φ : ℕ → (Σ g : ℕ, ℕ) := fun d => ⟨Nat.gcd d q, d / Nat.gcd d q⟩
    have hφ_maps : ∀ d ∈ S_q, φ d ∈ Pq := by
      intro d hd
      obtain ⟨hdSD, hgcd_ge⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd_gt, hd_le⟩ := hSD d hdSD
      set g := Nat.gcd d q
      have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d q
      have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right d q
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hq_pos
      have hg_le : g ≤ 2 * D := (Nat.le_of_dvd (by omega) hg_dvd_d).trans hd_le
      have hd₁_pos : 1 ≤ d / g := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_d) hg_pos
      have hd₁_le : d / g ≤ 2 * D / g := Nat.div_le_div_right hd_le
      have hcop : (d / g).Coprime (q / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg_dvd_q, hq_pos.ne'⟩, hgcd_ge, hg_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₁_pos, hd₁_le⟩, hcop⟩⟩
    have hφ_inj : Set.InjOn φ (S_q : Set ℕ) := by
      intro d1 _ d2 _ hEq
      have h1 : Nat.gcd d1 q = Nat.gcd d2 q := congrArg Sigma.fst hEq
      have h2 : d1 / Nat.gcd d1 q = d2 / Nat.gcd d2 q := by
        simpa [φ] using congrArg Sigma.snd hEq
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 q), ← Nat.mul_div_cancel' (Nat.gcd_dvd_left d2 q), h2, h1]
    have hcard_Sq : (S_q.card : ℝ) ≤ Tq * ((2 * D / G₀ : ℕ) : ℝ) := by
      have h1 : S_q.card ≤ Pq.card := by
        rw [← Finset.card_image_of_injOn hφ_inj]
        exact Finset.card_le_card (Finset.image_subset_iff.mpr hφ_maps)
      have h2 : Pq.card ≤ q.divisors.card * (2 * D / G₀) := by
        dsimp [Pq]
        rw [Finset.card_sigma]
        calc ∑ g ∈ Gq, ((Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g))).card
            ≤ ∑ g ∈ Gq, (2 * D / G₀) := by
              refine Finset.sum_le_sum fun g hg => ?_
              have hg_ge : G₀ ≤ g := (Finset.mem_filter.mp hg).2.1
              calc _ ≤ (Finset.Icc 1 (2 * D / g)).card := Finset.card_filter_le _ _
                _ = 2 * D / g := by rw [Nat.card_Icc, Nat.add_sub_cancel]
                _ ≤ 2 * D / G₀ := Nat.div_le_div_left hg_ge (by omega)
          _ = Gq.card * (2 * D / G₀) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ q.divisors.card * (2 * D / G₀) :=
              Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      have h3 : (S_q.card : ℝ) ≤ (q.divisors.card : ℝ) * ((2 * D / G₀ : ℕ) : ℝ) := by
        exact_mod_cast (h1.trans h2)
      exact h3.trans (mul_le_mul_of_nonneg_right (hdiv_q q hq) (Nat.cast_nonneg _))
    -- Apply Cauchy-Schwarz over d ∈ S_q
    have hcs1 := sq_sum_le_card_mul_sum_sq (s := S_q)
      (f := fun d => ‖c d * ∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖)
    have hnorm_sum : ‖∑ d ∈ S_q, c d * ∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 ≤
        (S_q.card : ℝ) * ∑ d ∈ S_q,
          ‖c d‖ ^ 2 * ‖∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
      have htri := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le S_q (fun d => c d * ∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))))) 2
      refine htri.trans (hcs1.trans_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun d _ => by rw [norm_mul, mul_pow]
    have hpull_Cc : ∑ d ∈ S_q, ‖c d‖ ^ 2 * ‖∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 ≤
        Cc ^ 2 * ∑ d ∈ S_q, ‖∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc d (Finset.mem_filter.mp hd).1) 2) (sq_nonneg _)
    -- Reindex d ∈ S_q into Pq via φ
    have hterm_eq : ∀ d ∈ S_q,
        ‖∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 =
        ‖∑ p ∈ SP, w ((φ d).1 * (φ d).2) p *
          Ex (((p : ℝ) * (((a * (φ d).2 : ℕ) : ℝ) / ((q / (φ d).1 : ℕ) : ℝ))))‖ ^ 2 := by
      intro d hd
      set g := Nat.gcd d q
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hq_pos
      have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)
      have hq_eq : g * (q / g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)
      have hqR : (q : ℝ) = (g : ℝ) * ((q / g : ℕ) : ℝ) := by exact_mod_cast hq_eq.symm
      have hdR : (d : ℝ) = (g : ℝ) * ((d / g : ℕ) : ℝ) := by exact_mod_cast hd_eq.symm
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hqgR : ((q / g : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_right d q)) hg_pos).ne'
      refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun p _ => ?_)
      dsimp [φ]; rw [hd_eq]
      have harg : ((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) =
          (p : ℝ) * (((a * (d / g) : ℕ) : ℝ) / ((q / g : ℕ) : ℝ)) := by
        push_cast; rw [hqR, hdR]; field_simp [hgR, hqgR]
      rw [harg]
    have hreidx : ∑ d ∈ S_q, ‖∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 ≤
        ∑ g ∈ Gq, ∑ d₁ ∈ (Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g)),
          ‖∑ p ∈ SP, w (g * d₁) p * Ex (((p : ℝ) * (((a * d₁ : ℕ) : ℝ) / ((q / g : ℕ) : ℝ))))‖ ^ 2 := by
      rw [Finset.sum_congr rfl hterm_eq]
      let gsum : (Σ g : ℕ, ℕ) → ℝ := fun x =>
        ‖∑ p ∈ SP, w (x.1 * x.2) p * Ex (((p : ℝ) * (((a * x.2 : ℕ) : ℝ) / ((q / x.1 : ℕ) : ℝ))))‖ ^ 2
      have h1 : ∑ d ∈ S_q, gsum (φ d) = ∑ x ∈ S_q.image φ, gsum x :=
        (Finset.sum_image hφ_inj).symm
      have h2 : ∑ x ∈ S_q.image φ, gsum x ≤ ∑ x ∈ Pq, gsum x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_maps)
          (fun _ _ _ => sq_nonneg _)
      have h3 : ∑ x ∈ Pq, gsum x =
          ∑ g ∈ Gq, ∑ d₁ ∈ (Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g)),
            gsum ⟨g, d₁⟩ := Finset.sum_sigma Gq _ gsum
      exact (h1.trans_le h2).trans_eq h3
    calc _ ≤ (S_q.card : ℝ) * (Cc ^ 2 * ∑ d ∈ S_q, ‖∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) :=
          hnorm_sum.trans (mul_le_mul_of_nonneg_left hpull_Cc (Nat.cast_nonneg _))
      _ ≤ (Tq * ((2 * D / G₀ : ℕ) : ℝ)) * (Cc ^ 2 * ∑ g ∈ Gq,
            ∑ d₁ ∈ (Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g)),
              ‖∑ p ∈ SP, w (g * d₁) p * Ex (((p : ℝ) * (((a * d₁ : ℕ) : ℝ) / ((q / g : ℕ) : ℝ))))‖ ^ 2) :=
          mul_le_mul hcard_Sq (mul_le_mul_of_nonneg_left hreidx (sq_nonneg _))
            (by positivity) (by positivity)
      _ = _ := by ring
  -- Step 2: Sum hCS over q ∈ Ico R (2*R), a coprime to q, swap with g and d₁, apply fiber bound + large_sieve
  have hsum1 : (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖∑ d ∈ SD.filter (fun d => G₀ ≤ Nat.gcd d q),
          c d * ∑ p ∈ SP, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) ≤
      (Tq * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
        ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∑ g ∈ q.divisors.filter (fun g => G₀ ≤ g ∧ g ≤ 2 * D),
            ∑ d₁ ∈ (Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g)),
              ‖∑ p ∈ SP, w (g * d₁) p * Ex (((p : ℝ) * (((a * d₁ : ℕ) : ℝ) / ((q / g : ℕ) : ℝ))))‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a ha => hCS q hq a ha
  refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- Swap sum over q, a, g, d₁ → sum over g ∈ Icc G₀ (min (2*D) (2*R)), d₁ ∈ Icc 1 (2*D/g), q' ∈ Icc 1 (2*R/g)
  let F_term : ℕ → ℕ → ℕ → ℕ → ℝ := fun g d₁ q' k =>
    ‖∑ p ∈ SP, w (g * d₁) p * Ex (((p : ℝ) * ((k : ℝ) / (q' : ℝ))))‖ ^ 2
  have hF_per : ∀ g d₁ q' : ℕ, 1 ≤ q' → ∀ a b : ℕ, (a : ZMod q') = (b : ZMod q') →
      F_term g d₁ q' a = F_term g d₁ q' b := by
    intro g d₁ q' hq' a b hEq
    dsimp [F_term]
    refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun p _ => congrArg (w (g * d₁) p * ·) ?_)
    have hdvd : (q' : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub (b : ℤ) (a : ℤ) q').mp (by simpa using hEq.symm)
      exact this
    obtain ⟨m, hm⟩ := hdvd
    have hdiff : (p : ℝ) * ((a : ℝ) / (q' : ℝ)) = (p : ℝ) * ((b : ℝ) / (q' : ℝ)) + ((p : ℤ) * m : ℤ) := by
      have haR : (a : ℝ) = (b : ℝ) + (q' : ℝ) * (m : ℝ) := by
        have : (a : ℤ) = (b : ℤ) + (q' : ℤ) * m := by linarith
        exact_mod_cast this
      have hqR : (q' : ℝ) ≠ 0 := by exact_mod_cast (show q' ≠ 0 by omega)
      rw [haR]; push_cast; field_simp [hqR]
    rw [hdiff, Ex_add, Ex_int, mul_one]
  -- Swap sums: ∑ q, ∑ a, ∑ g, ∑ d₁ ≤ ∑ g ∈ Icc G₀ (min (2*D) (2*R)), ∑ q' ∈ Icc 1 (2*R/g), ∑ d₁, ∑ a
  have hswap : (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ∑ g ∈ q.divisors.filter (fun g => G₀ ≤ g ∧ g ≤ 2 * D),
        ∑ d₁ ∈ (Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g)),
          F_term g d₁ (q / g) (a * d₁)) ≤
      ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
        ∑ d₁ ∈ Finset.Icc 1 (2 * D / g),
          ∑ q' ∈ (Finset.Icc 1 (2 * R / g)).filter (fun q' => d₁.Coprime q'),
            ∑ a ∈ (Finset.range (g * q')).filter (fun a => a.Coprime (g * q')),
              F_term g d₁ q' (a * d₁) := by
    -- First swap a inside g and d₁ for each q
    have h1 : ∀ q ∈ Finset.Ico R (2 * R),
        (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∑ g ∈ q.divisors.filter (fun g => G₀ ≤ g ∧ g ≤ 2 * D),
            ∑ d₁ ∈ (Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g)),
              F_term g d₁ (q / g) (a * d₁)) =
        ∑ g ∈ q.divisors.filter (fun g => G₀ ≤ g ∧ g ≤ 2 * D),
          ∑ d₁ ∈ (Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g)),
            ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), F_term g d₁ (q / g) (a * d₁) := by
      intro q _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1]
    -- Reindex (q, g) ↦ (g, q / g)
    let LHS_set := (Finset.Ico R (2 * R)).sigma (fun q => q.divisors.filter (fun g => G₀ ≤ g ∧ g ≤ 2 * D))
    let RHS_set := (Finset.Icc G₀ (min (2 * D) (2 * R))).sigma (fun g => Finset.Icc 1 (2 * R / g))
    have hLHS_eq : (∑ q ∈ Finset.Ico R (2 * R),
          ∑ g ∈ q.divisors.filter (fun g => G₀ ≤ g ∧ g ≤ 2 * D),
            ∑ d₁ ∈ (Finset.Icc 1 (2 * D / g)).filter (fun d₁ => d₁.Coprime (q / g)),
              ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), F_term g d₁ (q / g) (a * d₁)) =
        ∑ x ∈ LHS_set,
          ∑ d₁ ∈ (Finset.Icc 1 (2 * D / x.2)).filter (fun d₁ => d₁.Coprime (x.1 / x.2)),
            ∑ a ∈ (Finset.range x.1).filter (fun a => a.Coprime x.1), F_term x.2 d₁ (x.1 / x.2) (a * d₁) :=
      (Finset.sum_sigma (Finset.Ico R (2 * R))
        (fun q => q.divisors.filter (fun g => G₀ ≤ g ∧ g ≤ 2 * D))
        (fun x => ∑ d₁ ∈ (Finset.Icc 1 (2 * D / x.2)).filter (fun d₁ => d₁.Coprime (x.1 / x.2)),
          ∑ a ∈ (Finset.range x.1).filter (fun a => a.Coprime x.1), F_term x.2 d₁ (x.1 / x.2) (a * d₁))).symm
    rw [hLHS_eq]
    have hRHS_eq : (∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
          ∑ d₁ ∈ Finset.Icc 1 (2 * D / g),
            ∑ q' ∈ (Finset.Icc 1 (2 * R / g)).filter (fun q' => d₁.Coprime q'),
              ∑ a ∈ (Finset.range (g * q')).filter (fun a => a.Coprime (g * q')),
                F_term g d₁ q' (a * d₁)) =
        ∑ x ∈ RHS_set,
          ∑ d₁ ∈ (Finset.Icc 1 (2 * D / x.1)).filter (fun d₁ => d₁.Coprime x.2),
            ∑ a ∈ (Finset.range (x.1 * x.2)).filter (fun a => a.Coprime (x.1 * x.2)),
              F_term x.1 d₁ x.2 (a * d₁) := by
      dsimp [RHS_set]; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hRHS_eq]
    let ψ : (Σ q : ℕ, ℕ) → (Σ g : ℕ, ℕ) := fun x => ⟨x.2, x.1 / x.2⟩
    have hψ_maps : ∀ x ∈ LHS_set, ψ x ∈ RHS_set := by
      intro x hx
      obtain ⟨hq, hg⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hq_ge, hq_lt⟩ := Finset.mem_Ico.mp hq
      obtain ⟨hg_div, hg_ge, hg_leD⟩ := Finset.mem_filter.mp hg
      have hg_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hg_div
      have hg_pos : 0 < x.2 := Nat.pos_of_mem_divisors hg_div
      have hg_leR : x.2 ≤ 2 * R := (Nat.le_of_dvd (by omega) hg_dvd).trans hq_lt.le
      have hq'_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg_pos
      have hq'_le : x.1 / x.2 ≤ 2 * R / x.2 := Nat.div_le_div_right hq_lt.le
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hg_ge, le_min hg_leD hg_leR⟩,
        Finset.mem_Icc.mpr ⟨hq'_pos, hq'_le⟩⟩
    have hψ_inj : Set.InjOn ψ (LHS_set : Set _) := by
      intro x1 hx1 x2 hx2 hEq
      have h1 : x1.2 = x2.2 := congrArg Sigma.fst hEq
      have h2 : x1.1 / x1.2 = x2.1 / x2.2 := congrArg Sigma.snd hEq
      have hd1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx1).2).1
      have hd2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx2).2).1
      have hq_eq : x1.1 = x2.1 := by rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h2, h1]
      cases x1; cases x2; simp_all
    have hterm_eq : ∀ x ∈ LHS_set,
        (∑ d₁ ∈ (Finset.Icc 1 (2 * D / x.2)).filter (fun d₁ => d₁.Coprime (x.1 / x.2)),
          ∑ a ∈ (Finset.range x.1).filter (fun a => a.Coprime x.1), F_term x.2 d₁ (x.1 / x.2) (a * d₁)) =
        ∑ d₁ ∈ (Finset.Icc 1 (2 * D / (ψ x).1)).filter (fun d₁ => d₁.Coprime (ψ x).2),
          ∑ a ∈ (Finset.range ((ψ x).1 * (ψ x).2)).filter (fun a => a.Coprime ((ψ x).1 * (ψ x).2)),
            F_term (ψ x).1 d₁ (ψ x).2 (a * d₁) := by
      intro x hx
      have hd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
      dsimp [ψ]; rw [Nat.mul_div_cancel' hd]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image (f := fun y : Σ g : ℕ, ℕ =>
      ∑ d₁ ∈ (Finset.Icc 1 (2 * D / y.1)).filter (fun d₁ => d₁.Coprime y.2),
        ∑ a ∈ (Finset.range (y.1 * y.2)).filter (fun a => a.Coprime (y.1 * y.2)),
          F_term y.1 d₁ y.2 (a * d₁)) hψ_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hψ_maps)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine hswap.trans ?_
  -- Step 3: For each g and d₁, apply coprime_mul_div_sum_le (bound by g) and Conjectures.Goldbach.AnalyticLargeSieve_aux.large_sieve on Ico M₀ (M₀ + H)
  refine Finset.sum_le_sum fun g hg => ?_
  have hg_ge : G₀ ≤ g := (Finset.mem_Icc.mp hg).1
  have hg1 : 1 ≤ g := hG₀.trans hg_ge
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d₁ _ => ?_
  have hfib : (∑ q' ∈ (Finset.Icc 1 (2 * R / g)).filter (fun q' => d₁.Coprime q'),
        ∑ a ∈ (Finset.range (g * q')).filter (fun a => a.Coprime (g * q')),
          F_term g d₁ q' (a * d₁)) ≤
      (g : ℝ) * ∑ q' ∈ Finset.Icc 1 (2 * R / g),
        ∑ a' ∈ (Finset.range q').filter (fun a' => a'.Coprime q'), F_term g d₁ q' a' := by
    calc _ ≤ ∑ q' ∈ (Finset.Icc 1 (2 * R / g)).filter (fun q' => d₁.Coprime q'),
            (g : ℝ) * ∑ a' ∈ (Finset.range q').filter (fun a' => a'.Coprime q'), F_term g d₁ q' a' := by
          refine Finset.sum_le_sum fun q' hq' => ?_
          obtain ⟨hq'Icc, hcop⟩ := Finset.mem_filter.mp hq'
          exact coprime_mul_div_sum_le hg1 (Finset.mem_Icc.mp hq'Icc).1 hcop (htot_mul g q')
            (F_term g d₁ q') (fun _ => sq_nonneg _) (hF_per g d₁ q' (Finset.mem_Icc.mp hq'Icc).1)
      _ = (g : ℝ) * ∑ q' ∈ (Finset.Icc 1 (2 * R / g)).filter (fun q' => d₁.Coprime q'),
            ∑ a' ∈ (Finset.range q').filter (fun a' => a'.Coprime q'), F_term g d₁ q' a' := by
          rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (Nat.cast_nonneg _)
  -- Apply Conjectures.Goldbach.AnalyticLargeSieve_aux.large_sieve on Ico M₀ (M₀ + H) with indicator weight
  let b_ind : ℕ → ℂ := fun p => if p ∈ SP then w (g * d₁) p else 0
  have hls := Conjectures.Goldbach.AnalyticLargeSieve_aux.large_sieve M₀ H (2 * R / g) b_ind
  have hls_lhs : (∑ q' ∈ Finset.Icc 1 (2 * R / g),
        ∑ a' ∈ (Finset.range q').filter (fun a' => a'.Coprime q'), F_term g d₁ q' a') =
      ∑ q' ∈ Finset.Icc 1 (2 * R / g),
        ∑ a' ∈ (Finset.range q').filter (fun a' => a'.Coprime q'),
          ‖∑ k ∈ Finset.Ico M₀ (M₀ + H), b_ind k * Ex ((k : ℝ) * ((a' : ℝ) / (q' : ℝ)))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun a' _ => ?_
    dsimp [F_term, b_ind]
    congr 2
    rw [← Finset.sum_subset hSP (fun p _ hp => by simp [hp])]
    refine Finset.sum_congr rfl fun p hp => by simp [hp]
  have hls_rhs : (∑ k ∈ Finset.Ico M₀ (M₀ + H), ‖b_ind k‖ ^ 2) = ∑ p ∈ SP, ‖w (g * d₁) p‖ ^ 2 := by
    dsimp [b_ind]
    rw [← Finset.sum_subset hSP (fun p _ hp => by simp [hp])]
    refine Finset.sum_congr rfl fun p hp => by simp [hp]
  rw [hls_lhs] at hfib
  rw [hls_rhs] at hls
  calc _ ≤ (g : ℝ) * ((Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) * ∑ p ∈ SP, ‖w (g * d₁) p‖ ^ 2) :=
        hfib.trans (mul_le_mul_of_nonneg_left hls (Nat.cast_nonneg _))
    _ = _ := by ring

end
end F2Ae58Part5

-- === part5b_small_g.lean ===
open scoped BigOperators Classical
open Finset MeasureTheory Complex

namespace F2Ae58Part5b
open F2Ae58Common

noncomputable section

/-- The `1`-part of the remainder tail cell, bounded via `Conjectures.Goldbach.AnalyticLargeSieve_aux.large_sieve` on each
short tail window `(v_tail x, x + h']` of length `≤ L_tail`, integrated over `x`. -/
theorem tail_one_large_sieve_bound
    (R : ℕ) (hR : 1 ≤ R)
    (s : Finset ℕ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hs : ∀ m ∈ s, M₁ ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * M₁)
    {Δ' : ℝ} (hΔ' : 4 / M₁ ≤ Δ')
    (J : ℕ) (hJ : 1 ≤ J) (c : ℕ → ℂ) :
    let h' : ℝ := 1 / (2 * Real.pi * Δ')
    let T : ℝ := Real.pi * (J : ℝ) * M₁ * Δ'
    let v_tail : ℝ → ℝ := fun x =>
      Real.exp (Real.log x + (⌊T * (Real.log (x + h') - Real.log x)⌋₊ : ℝ) / T)
    let L_tail : ℝ := 10 / (Real.pi * (J : ℝ) * Δ')
    (∫ x in Set.Icc (M₁ / 2) (4 * M₁),
      ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ m ∈ s.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
          c m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) ≤
    (Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) * L_tail * ∑ m ∈ s, ‖c m‖ ^ 2 := by
  intro h' T v_tail L_tail
  have hΔ_pos : 0 < Δ' := lt_of_lt_of_le (by positivity) hΔ'
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hT_ge : 4 * Real.pi ≤ T := by
    dsimp [T]
    have hmul : 4 ≤ M₁ * Δ' := by have := (div_le_iff₀ hM₁).mp hΔ'; linarith
    have hpiJ : Real.pi ≤ Real.pi * (J : ℝ) := le_mul_of_one_le_right Real.pi_pos.le hJ_ge1
    nlinarith [Real.pi_pos, hmul, hpiJ]
  have hT_pos : 0 < T := by linarith [Real.pi_gt_three]
  have hh'_pos : 0 < h' := by dsimp [h']; positivity
  have hh'_le : h' ≤ M₁ / 2 := by
    dsimp [h']
    have h1 : 4 ≤ M₁ * Δ' := by have := (div_le_iff₀ hM₁).mp hΔ'; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three]
  have hLtail_pos : 0 < L_tail := by dsimp [L_tail]; positivity
  -- exp(1/T) - 1 ≤ 2 / T since 1/T ≤ 1/2
  have hexp_sub : Real.exp (1 / T) - 1 ≤ 2 / T := by
    have hz_pos : 0 < 1 / T := by positivity
    have hz_le : 1 / T ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hT_pos (by norm_num)]
      linarith [Real.pi_gt_three]
    have h1 : 1 - 1 / T ≤ Real.exp (-(1 / T)) := by
      have := Real.add_one_le_exp (-(1 / T)); linarith
    have h2 : 0 < 1 - 1 / T := by linarith
    have h3 : Real.exp (1 / T) ≤ (1 - 1 / T)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h2]
      have hmul' := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / T)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul'
    have h4 : (1 - 1 / T)⁻¹ ≤ 1 + 2 / T := by
      rw [inv_le_iff_one_le_mul₀' h2]
      have hsq : 0 ≤ (1 / T) * (1 - 2 * (1 / T)) := mul_nonneg hz_pos.le (by linarith)
      have hid : (1 - 1 / T) * (1 + 2 / T) = 1 + (1 / T) * (1 - 2 * (1 / T)) := by ring
      linarith
    linarith
  -- Pointwise on x ∈ Icc (M₁/2) (4*M₁): (x + h') - v_tail x ≤ L_tail
  have hlen_x : ∀ x ∈ Set.Icc (M₁ / 2) (4 * M₁),
      0 < v_tail x ∧ v_tail x ≤ x + h' ∧ (x + h') - v_tail x < L_tail := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hlog_ge : Real.log x ≤ Real.log (x + h') :=
      Real.log_le_log hx_pos (by linarith)
    have harg_nn : 0 ≤ T * (Real.log (x + h') - Real.log x) := mul_nonneg hT_pos.le (sub_nonneg.mpr hlog_ge)
    have hv_pos : 0 < v_tail x := Real.exp_pos _
    have hv_le : v_tail x ≤ x + h' := by
      dsimp [v_tail]
      have hk := Nat.floor_le harg_nn
      have h1 : Real.log x + (⌊T * (Real.log (x + h') - Real.log x)⌋₊ : ℝ) / T ≤ Real.log (x + h') := by
        have := div_le_div_of_nonneg_right hk hT_pos.le
        rw [mul_div_cancel_left₀ _ hT_pos.ne'] at this
        linarith
      have := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by positivity)] at this
    have hw_lt : x + h' < v_tail x * Real.exp (1 / T) := by
      dsimp [v_tail]
      rw [← Real.exp_add]
      have hk := Nat.lt_floor_add_one (T * (Real.log (x + h') - Real.log x))
      have h1 : Real.log (x + h') < Real.log x + (⌊T * (Real.log (x + h') - Real.log x)⌋₊ : ℝ) / T + 1 / T := by
        have := div_lt_div_of_pos_right hk hT_pos
        rw [mul_div_cancel_left₀ _ hT_pos.ne', add_div] at this
        linarith
      have := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log (by positivity)] at this
    have hv_ub : v_tail x ≤ 5 * M₁ := by linarith [hx.2, hh'_le]
    have hdiff : (x + h') - v_tail x < L_tail := by
      have h1 : (x + h') - v_tail x < v_tail x * (Real.exp (1 / T) - 1) := by linarith
      have h2 : v_tail x * (Real.exp (1 / T) - 1) ≤ (5 * M₁) * (2 / T) :=
        mul_le_mul hv_ub hexp_sub (by linarith [Real.add_one_le_exp (1 / T), div_nonneg zero_le_one hT_pos.le]) (by positivity)
      have h3 : (5 * M₁) * (2 / T) = L_tail := by
        dsimp [T, L_tail]
        field_simp [Real.pi_pos.ne', hJ_pos.ne', hM₁.ne', hΔ_pos.ne']
        ring
      linarith
    exact ⟨hv_pos, hv_le, hdiff⟩
  -- Pointwise large sieve bound at each x ∈ Icc (M₁/2) (4*M₁)
  let L₀ : ℕ := ⌈L_tail⌉₊
  have hL₀_le : (L₀ : ℝ) ≤ L_tail + 1 := (Nat.ceil_lt_add_one hLtail_pos.le).le
  have hpt : ∀ x ∈ Set.Icc (M₁ / 2) (4 * M₁),
      (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ m ∈ s.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
          c m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) ≤
      (Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) *
        ∑ m ∈ s, (if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0) := by
    intro x hx
    obtain ⟨hv_pos, hv_le, hdiff⟩ := hlen_x x hx
    let M₀ : ℕ := ⌊v_tail x⌋₊ + 1
    let s_x := s.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h')
    have hsub_Ico : s_x ⊆ Finset.Ico M₀ (M₀ + L₀) := by
      intro m hm
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hm
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · have hfl : ⌊v_tail x⌋₊ < m := (Nat.floor_lt hv_pos.le).mpr h1
        omega
      · have hM₀_gt : v_tail x < (M₀ : ℝ) := by
          dsimp [M₀]; push_cast; exact Nat.lt_floor_add_one _
        have hlt : (m : ℝ) < (M₀ : ℝ) + (L₀ : ℝ) := by
          have := Nat.le_ceil L_tail
          linarith
        exact_mod_cast hlt
    let c_x : ℕ → ℂ := fun m => if m ∈ s_x then c m else 0
    have hls := Conjectures.Goldbach.AnalyticLargeSieve_aux.large_sieve M₀ L₀ (2 * R) c_x
    have hsub_q : Finset.Ico R (2 * R) ⊆ Finset.Icc 1 (2 * R) := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hq
      exact Finset.mem_Icc.mpr ⟨by omega, h2.le⟩
    have hLHS_le : (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ m ∈ s_x, c m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) ≤
        ∑ q ∈ Finset.Icc 1 (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖∑ m ∈ Finset.Ico M₀ (M₀ + L₀), c_x m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
      have heq_in : ∀ q a, (∑ m ∈ s_x, c m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))) =
          ∑ m ∈ Finset.Ico M₀ (M₀ + L₀), c_x m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ))) := by
        intro q a
        rw [← Finset.sum_subset hsub_Ico (fun m _ hm => by simp [c_x, hm])]
        refine Finset.sum_congr rfl fun m hm => by simp [c_x, hm]
      simp_rw [heq_in]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_q
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hRHS_eq : (∑ m ∈ Finset.Ico M₀ (M₀ + L₀), ‖c_x m‖ ^ 2) = ∑ m ∈ s_x, ‖c m‖ ^ 2 := by
      rw [← Finset.sum_subset hsub_Ico (fun m _ hm => by simp [c_x, hm])]
      refine Finset.sum_congr rfl fun m hm => by simp [c_x, hm]
    rw [hRHS_eq] at hls
    have hsx_le : ∑ m ∈ s_x, ‖c m‖ ^ 2 ≤
        ∑ m ∈ s, (if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => sq_nonneg _)
      obtain ⟨hms, h1, h2⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hms, by linarith, h2⟩
    have hpre : Real.pi * (L₀ : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2 ≤
        Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2 := by
      nlinarith [Real.pi_pos]
    calc _ ≤ (Real.pi * (L₀ : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * ∑ m ∈ s_x, ‖c m‖ ^ 2 := hLHS_le.trans hls
      _ ≤ (Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) *
            ∑ m ∈ s, (if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0) :=
          mul_le_mul hpre hsx_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  -- Integrate hpt over Icc (M₁/2) (4*M₁)
  have hmeas_vtail : Measurable v_tail := by
    dsimp [v_tail]
    have hlog1 : Measurable (fun x : ℝ => Real.log x) := Real.measurable_log
    have hlog2 : Measurable (fun x : ℝ => Real.log (x + h')) := Real.measurable_log.comp (measurable_id.add_const h')
    have hfl : Measurable (fun x : ℝ => (⌊T * (Real.log (x + h') - Real.log x)⌋₊ : ℝ)) :=
      measurable_from_top.comp (Nat.measurable_floor.comp (measurable_const.mul (hlog2.sub hlog1)))
    exact Real.measurable_exp.comp (hlog1.add (hfl.div_const T))
  have hint_LHS : IntegrableOn (fun x =>
      ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ m ∈ s.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
          c m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) (Set.Icc (M₁ / 2) (4 * M₁)) := by
    refine integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => ?_
    have hmeas : Measurable (fun x => ‖∑ m ∈ s.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
        c m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) := by
      have heq : (fun x => ∑ m ∈ s.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
          c m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))) =
          fun x => ∑ m ∈ s, (if v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then
            c m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ))) else 0) := by
        ext x; rw [Finset.sum_filter]
      exact ((heq ▸ Finset.measurable_sum s fun m _ => Measurable.ite
        ((measurableSet_lt hmeas_vtail measurable_const).inter (measurableSet_le measurable_const (measurable_id.add_const h')))
        measurable_const measurable_const).norm).pow_const 2
    refine (integrableOn_const (C := (∑ m ∈ s, ‖c m‖) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ s.filter _, ‖c m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖
        = ∑ m ∈ s.filter _, ‖c m‖ := Finset.sum_congr rfl fun m _ => by
            rw [norm_mul, Conjectures.Goldbach.AnalyticLargeSieve_aux.norm_Ex, mul_one]
      _ ≤ ∑ m ∈ s, ‖c m‖ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)
  have hint_m : ∀ m ∈ s,
      Integrable (fun x : ℝ => if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0) := by
    intro m _
    have heq : (fun x : ℝ => if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0) =
        (Set.Ico ((m : ℝ) - h') ((m : ℝ) - h' + L_tail)).indicator (fun _ => ‖c m‖ ^ 2) := by
      ext x
      have hiff : (x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h') ↔
          x ∈ Set.Ico ((m : ℝ) - h') ((m : ℝ) - h' + L_tail) := by
        rw [Set.mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp [Set.indicator_apply, hiff]
    rw [heq, integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hint_RHS_full : Integrable (fun x : ℝ =>
      ∑ m ∈ s, (if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0)) :=
    integrable_finsetSum s hint_m
  calc ∫ x in Set.Icc (M₁ / 2) (4 * M₁),
        ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ‖∑ m ∈ s.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
            c m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2
      ≤ ∫ x in Set.Icc (M₁ / 2) (4 * M₁),
          (Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) *
            ∑ m ∈ s, (if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0) :=
        setIntegral_mono_on hint_LHS (hint_RHS_full.const_mul _).integrableOn measurableSet_Icc hpt
    _ = (Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) *
          ∫ x in Set.Icc (M₁ / 2) (4 * M₁),
            ∑ m ∈ s, (if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0) :=
        integral_const_mul _ _
    _ ≤ (Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) *
          ∫ x : ℝ, ∑ m ∈ s, (if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_RHS_full (ae_of_all _ fun x =>
          Finset.sum_nonneg fun m _ => by split_ifs <;> positivity)) (by positivity)
    _ = (Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) *
          ∑ m ∈ s, ∫ x : ℝ, (if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0) := by
        rw [integral_finsetSum s hint_m]
    _ = (Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) * (L_tail * ∑ m ∈ s, ‖c m‖ ^ 2) := by
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have heq : (fun x : ℝ => if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then ‖c m‖ ^ 2 else 0) =
            (Set.Ico ((m : ℝ) - h') ((m : ℝ) - h' + L_tail)).indicator (fun _ => ‖c m‖ ^ 2) := by
          ext x
          have hiff : (x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h') ↔
              x ∈ Set.Ico ((m : ℝ) - h') ((m : ℝ) - h' + L_tail) := by
            rw [Set.mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
          simp [Set.indicator_apply, hiff]
        rw [heq, integral_indicator_const _ measurableSet_Ico,
            Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
        ring
    _ = _ := by ring

end
end F2Ae58Part5b

-- === part5c_prim_mellin.lean ===
open scoped BigOperators Classical
open Finset MeasureTheory Complex

namespace F2Ae58Part5c
open F2Ae58Common

noncomputable section

set_option maxHeartbeats 800000 in
/-- Primitive-character bilinear decomposition for Piece 2 (`gcd(d, q) < G₀`). -/
theorem prim_char_bilinear_bound
    (R G₀ : ℕ) (hR : 1 ≤ R)
    (SD SP : Finset ℕ)
    (hSD_pos : ∀ d ∈ SD, 1 ≤ d)
    (hSP_pos : ∀ p ∈ SP, 1 ≤ p)
    (hSP_cop : ∀ p ∈ SP, ∀ q ∈ Finset.Ico R (2 * R), p.Coprime q)
    (c b : ℕ → ℂ) (t : ℝ)
    -- Helpers from Part 1 & Part 2:
    (htot_mul_le : ∀ x y : ℕ, (x * y).totient ≤ x * y.totient)
    (htot_mul_ge : ∀ x y : ℕ, x.totient * y.totient ≤ (x * y).totient)
    (hdiv_mul_le : ∀ x y : ℕ, (x * y).divisors.card ≤ x.divisors.card * y.divisors.card)
    (hparseval : ∀ (q : ℕ) [NeZero q] (F : (ZMod q)ˣ → ℂ),
      ∑ a : (ZMod q)ˣ, ‖F a‖ ^ 2 =
        ((q.totient : ℝ)⁻¹) *
          ∑ χ : DirichletCharacter ℂ q, ‖∑ a : (ZMod q)ˣ, F a * star (χ (a : ZMod q))‖ ^ 2)
    (hcop_units : ∀ (q : ℕ) [NeZero q] (f : ℕ → ℝ),
      (∀ a₁ a₂ : ℕ, (a₁ : ZMod q) = (a₂ : ZMod q) → f a₁ = f a₂) →
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f a = ∑ u : (ZMod q)ˣ, f (u : ZMod q).val)
    (hfiber_prim : ∀ {q q₁ qstar : ℕ} [NeZero q] [NeZero q₁] [NeZero qstar]
      (hq₁ : q₁ ∣ q) (hqstar : qstar ∣ q)
      (χstar : DirichletCharacter ℂ qstar) (_hχstar : χstar.IsPrimitive)
      {k : ℕ} (_hk : k.Coprime q₁),
      (∑ u : (ZMod q)ˣ,
          Ex (((k : ℝ) * ((u : ZMod q).val : ℝ)) / (q₁ : ℝ)) *
            star ((DirichletCharacter.changeLevel hqstar χstar) (u : ZMod q))) =
        if hcond : qstar ∣ q₁ then
          ((q.totient / q₁.totient : ℕ) : ℂ) *
            χstar (k : ZMod qstar) *
            gaussSum (DirichletCharacter.changeLevel hcond χstar⁻¹) ZMod.stdAddChar
        else 0)
    (hgauss : ∀ {r q : ℕ} [NeZero r] [NeZero q] (hr : r ∣ q)
      (χ : DirichletCharacter ℂ r) (_hχ : χ.IsPrimitive),
      ‖gaussSum (DirichletCharacter.changeLevel hr χ) ZMod.stdAddChar‖ ≤ Real.sqrt (r : ℝ)) :
    let Dsum : ℕ → ℕ → (qstar : ℕ) → DirichletCharacter ℂ qstar → ℂ := fun g r qstar χstar =>
      ∑ d₁ ∈ ((SD.filter (fun d => g ∣ d)).image (· / g)).filter (fun d₁ => d₁.Coprime r),
        c (g * d₁) * χstar (d₁ : ZMod qstar) / (d₁ : ℂ) ^ ((t : ℂ) * Complex.I)
    let Psum : (qstar : ℕ) → DirichletCharacter ℂ qstar → ℂ := fun qstar χstar =>
      ∑ p ∈ SP, b p * χstar (p : ZMod qstar) / (p : ℂ) ^ ((t : ℂ) * Complex.I)
    (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖∑ d ∈ SD.filter (fun d => Nat.gcd d q < G₀),
          ∑ p ∈ SP, c d * b p * mPhase t (d * p) * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) ≤
    ∑ g ∈ Finset.Ico 1 G₀,
      ∑ r ∈ Finset.Icc 1 (2 * R / g),
        (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
          ∑ qstar ∈ Finset.Icc 1 (2 * R / (g * r)),
            ((qstar : ℝ) / (qstar.totient : ℝ)) *
              ∑ χstar ∈ ShortAP.primitiveChars qstar,
                ‖Dsum g r qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2 := by
  intro Dsum Psum
  -- Step 1: Bound each fixed q ∈ Ico R (2*R) by a sum over qstar ∣ q and g ∣ (q / qstar)
  have hper_q : ∀ q ∈ Finset.Ico R (2 * R),
      (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ d ∈ SD.filter (fun d => Nat.gcd d q < G₀),
            ∑ p ∈ SP, c d * b p * mPhase t (d * p) * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) ≤
      ∑ qstar ∈ q.divisors,
        ∑ g ∈ (q / qstar).divisors.filter (fun g => g < G₀),
          (((g.divisors.card : ℝ) * (g : ℝ) * (((q / qstar / g).divisors.card : ℝ))) /
              (((q / qstar / g).totient : ℝ))) *
            ((qstar : ℝ) / (qstar.totient : ℝ)) *
              ∑ χstar ∈ ShortAP.primitiveChars qstar,
                ‖Dsum g (q / qstar / g) qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2 := by
    intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le (by omega) (Finset.mem_Ico.mp hq).1
    letI : NeZero q := ⟨hq_pos.ne'⟩
    let F : ℕ → ℂ := fun a =>
      ∑ d ∈ SD.filter (fun d => Nat.gcd d q < G₀),
        ∑ p ∈ SP, c d * b p * mPhase t (d * p) * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))
    have hF_per : ∀ a₁ a₂ : ℕ, (a₁ : ZMod q) = (a₂ : ZMod q) → ‖F a₁‖ ^ 2 = ‖F a₂‖ ^ 2 := by
      intro a₁ a₂ hEq
      suffices hFeq : F a₁ = F a₂ by rw [hFeq]
      dsimp [F]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ => ?_
      congr 1
      obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a₂ : ℤ) (a₁ : ℤ) q).mp (by simpa using hEq.symm)
      have haR : (a₁ : ℝ) = (a₂ : ℝ) + (q : ℝ) * (m : ℝ) := by
        have : (a₁ : ℤ) = (a₂ : ℤ) + (q : ℤ) * m := by linarith
        exact_mod_cast this
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      have hdiff : ((d * p : ℕ) : ℝ) * ((a₁ : ℝ) / (q : ℝ)) =
          ((d * p : ℕ) : ℝ) * ((a₂ : ℝ) / (q : ℝ)) + (((d * p : ℕ) : ℤ) * m : ℤ) := by
        rw [haR]; push_cast; field_simp [hqR]
      rw [hdiff, Ex_add, Ex_int, mul_one]
    change (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖F a‖ ^ 2) ≤ _
    rw [hcop_units q (fun a => ‖F a‖ ^ 2) hF_per, hparseval q (fun u => F (u : ZMod q).val)]
    rw [ShortAP.sum_primitive_conductors (q := q), Finset.mul_sum, ← Finset.sum_attach q.divisors]
    refine Finset.sum_le_sum fun ⟨qstar, hqstar_mem⟩ _ => ?_
    have hqstar_dvd : qstar ∣ q := (Nat.mem_divisors.mp hqstar_mem).1
    have hqstar_pos : 0 < qstar := Nat.pos_of_mem_divisors hqstar_mem
    letI : NeZero qstar := ⟨hqstar_pos.ne'⟩
    have hper_chi : ∀ χstar ∈ ShortAP.primitiveChars qstar,
        ((q.totient : ℝ)⁻¹) *
          ‖∑ u : (ZMod q)ˣ, F (u : ZMod q).val *
            star ((DirichletCharacter.changeLevel hqstar_dvd χstar) (u : ZMod q))‖ ^ 2 ≤
        ∑ g ∈ (q / qstar).divisors.filter (fun g => g < G₀),
          (((g.divisors.card : ℝ) * (g : ℝ) * (((q / qstar / g).divisors.card : ℝ))) /
              (((q / qstar / g).totient : ℝ))) *
            ((qstar : ℝ) / (qstar.totient : ℝ)) *
              (‖Dsum g (q / qstar / g) qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2) := by
      intro χstar hχstar_mem
      have hχstar_prim : χstar.IsPrimitive := by
        dsimp [ShortAP.primitiveChars] at hχstar_mem
        rw [if_neg hqstar_pos.ne'] at hχstar_mem
        exact (Finset.mem_filter.mp hχstar_mem).2
      let χ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hqstar_dvd χstar
      -- Swap u inside d, p and group d by g = Nat.gcd d q ∈ q.divisors.filter (· < G₀)
      have hswap_u : (∑ u : (ZMod q)ˣ, F (u : ZMod q).val * star (χ (u : ZMod q))) =
          ∑ g ∈ q.divisors.filter (fun g => g < G₀),
            ∑ d ∈ SD.filter (fun d => Nat.gcd d q = g),
              ∑ p ∈ SP, c d * b p * mPhase t (d * p) *
                (∑ u : (ZMod q)ˣ, Ex (((d * p : ℕ) : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ))) *
                  star (χ (u : ZMod q))) := by
        dsimp only [F]
        have h1 : (∑ u : (ZMod q)ˣ, (∑ d ∈ SD.filter (fun d => Nat.gcd d q < G₀),
              ∑ p ∈ SP, c d * b p * mPhase t (d * p) * Ex (((d * p : ℕ) : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ)))) *
                star (χ (u : ZMod q))) =
            ∑ d ∈ SD.filter (fun d => Nat.gcd d q < G₀),
              ∑ p ∈ SP, c d * b p * mPhase t (d * p) *
                (∑ u : (ZMod q)ˣ, Ex (((d * p : ℕ) : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ))) *
                  star (χ (u : ZMod q))) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [h1]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => Nat.gcd d q)
          (t := q.divisors.filter (fun g => g < G₀)) (fun d hd => by
            obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hd
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d q, hq_pos.ne'⟩, hlt⟩)]
        refine Finset.sum_congr rfl fun g hg => ?_
        have hg_lt : g < G₀ := (Finset.mem_filter.mp hg).2
        congr 1; ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hd, _⟩, rfl⟩; exact ⟨hd, rfl⟩
        · rintro ⟨hd, rfl⟩; exact ⟨⟨hd, hg_lt⟩, rfl⟩
      -- Evaluate each g ∈ q.divisors.filter (· < G₀) using hfiber_prim: zero if ¬(qstar ∣ q/g), norm bounded if qstar ∣ q/g
      have hterm_g_eval : ∀ g ∈ q.divisors.filter (fun g => g < G₀),
          (¬ (qstar ∣ q / g) →
            (∑ d ∈ SD.filter (fun d => Nat.gcd d q = g),
              ∑ p ∈ SP, c d * b p * mPhase t (d * p) *
                (∑ u : (ZMod q)ˣ, Ex (((d * p : ℕ) : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ))) *
                  star (χ (u : ZMod q)))) = 0) ∧
          (qstar ∣ q / g →
            ‖∑ d ∈ SD.filter (fun d => Nat.gcd d q = g),
              ∑ p ∈ SP, c d * b p * mPhase t (d * p) *
                (∑ u : (ZMod q)ˣ, Ex (((d * p : ℕ) : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ))) *
                  star (χ (u : ZMod q)))‖ ≤
            ((q.totient : ℝ) / ((q / g).totient : ℝ)) * Real.sqrt (qstar : ℝ) *
              ‖Dsum g (q / qstar / g) qstar χstar‖ * ‖Psum qstar χstar‖) := by
        intro g hg
        have hg_div := (Finset.mem_filter.mp hg).1
        have hg_dvd : g ∣ q := (Nat.mem_divisors.mp hg_div).1
        have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg_div
        set q₁ := q / g
        have hq₁_pos : 0 < q₁ := Nat.div_pos (Nat.le_of_dvd hq_pos hg_dvd) hg_pos
        have hq₁_dvd : q₁ ∣ q := Nat.div_dvd_of_dvd hg_dvd
        letI : NeZero q₁ := ⟨hq₁_pos.ne'⟩
        have hq_eq : g * q₁ = q := Nat.mul_div_cancel' hg_dvd
        have hinner : ∀ d ∈ SD.filter (fun d => Nat.gcd d q = g), ∀ p ∈ SP,
            (∑ u : (ZMod q)ˣ, Ex (((d * p : ℕ) : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ))) *
              star (χ (u : ZMod q))) =
            if hcond : qstar ∣ q₁ then
              ((q.totient / q₁.totient : ℕ) : ℂ) *
                χstar (((d / g) * p : ℕ) : ZMod qstar) *
                gaussSum (DirichletCharacter.changeLevel hcond χstar⁻¹) ZMod.stdAddChar
            else 0 := by
          intro d hd p hp
          have hgcd : Nat.gcd d q = g := (Finset.mem_filter.mp hd).2
          have hd_dvd : g ∣ d := hgcd ▸ Nat.gcd_dvd_left d q
          have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hd_dvd
          have hd₁_cop : (d / g).Coprime q₁ := by
            have := Nat.coprime_div_gcd_div_gcd (m := d) (n := q) (by rwa [hgcd])
            simpa [hgcd, q₁] using this
          have hp_cop : p.Coprime q₁ := (hSP_cop p hp q hq).coprime_dvd_right hq₁_dvd
          have hk_cop : ((d / g) * p).Coprime q₁ := hd₁_cop.mul_left hp_cop
          have hex_eq : ∀ u : (ZMod q)ˣ,
              ((d * p : ℕ) : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ)) =
                ((((d / g) * p : ℕ) : ℝ) * ((u : ZMod q).val : ℝ)) / (q₁ : ℝ) := by
            intro u
            have hqR : (q : ℝ) = (g : ℝ) * (q₁ : ℝ) := by exact_mod_cast hq_eq.symm
            have hdR : (d : ℝ) = (g : ℝ) * ((d / g : ℕ) : ℝ) := by exact_mod_cast hd_eq.symm
            have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
            have hq₁R : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq₁_pos.ne'
            push_cast; rw [hqR, hdR]; field_simp [hgR, hq₁R]
          simp_rw [hex_eq]
          exact hfiber_prim hq₁_dvd hqstar_dvd χstar hχstar_prim hk_cop
        have hrew : (∑ d ∈ SD.filter (fun d => Nat.gcd d q = g),
              ∑ p ∈ SP, c d * b p * mPhase t (d * p) *
                (∑ u : (ZMod q)ˣ, Ex (((d * p : ℕ) : ℝ) * (((u : ZMod q).val : ℝ) / (q : ℝ))) *
                  star (χ (u : ZMod q)))) =
            ∑ d ∈ SD.filter (fun d => Nat.gcd d q = g),
              ∑ p ∈ SP, c d * b p * mPhase t (d * p) *
                (if hcond : qstar ∣ q₁ then
                  ((q.totient / q₁.totient : ℕ) : ℂ) *
                    χstar (((d / g) * p : ℕ) : ZMod qstar) *
                    gaussSum (DirichletCharacter.changeLevel hcond χstar⁻¹) ZMod.stdAddChar
                else 0) :=
          Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun p hp => by rw [hinner d hd p hp]
        constructor
        · intro hcond
          rw [hrew]
          simp [dif_neg hcond]
        · intro hcond
          rw [hrew]
          simp only [dif_pos hcond]
          -- Note q₁ = qstar * r where r = q / qstar / g
          set r := q / qstar / g
          have hr_eq : qstar * r = q₁ := by
            have h1 : g * qstar ∣ q := (Nat.dvd_div_iff_mul_dvd hg_dvd).mp hcond
            have h2 : g ∣ q / qstar := (Nat.dvd_div_iff_mul_dvd hqstar_dvd).mpr (by rwa [mul_comm])
            have h3 : qstar * (g * r) = q := by
              dsimp [r]; rw [Nat.mul_div_cancel' h2, Nat.mul_div_cancel' hqstar_dvd]
            have h4 : g * (qstar * r) = g * q₁ := by
              calc g * (qstar * r) = qstar * (g * r) := by ring
                _ = q := h3
                _ = g * q₁ := hq_eq.symm
            exact Nat.eq_of_mul_eq_mul_left hg_pos h4
          -- Factor out constants and Psum qstar χstar
          have hfact : (∑ d ∈ SD.filter (fun d => Nat.gcd d q = g),
                ∑ p ∈ SP, c d * b p * mPhase t (d * p) *
                  (((q.totient / q₁.totient : ℕ) : ℂ) * χstar (((d / g) * p : ℕ) : ZMod qstar) *
                    gaussSum (DirichletCharacter.changeLevel hcond χstar⁻¹) ZMod.stdAddChar)) =
              ((q.totient / q₁.totient : ℕ) : ℂ) *
                gaussSum (DirichletCharacter.changeLevel hcond χstar⁻¹) ZMod.stdAddChar *
                mPhase t g *
                (∑ d ∈ SD.filter (fun d => Nat.gcd d q = g),
                  c d * χstar ((d / g : ℕ) : ZMod qstar) / ((d / g : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
                Psum qstar χstar := by
            dsimp [Psum]
            rw [Finset.mul_sum (s := SD.filter (fun d => Nat.gcd d q = g)), Finset.sum_mul]
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [Finset.mul_sum]
            have hd_pos : 0 < d := hSD_pos d (Finset.mem_filter.mp hd).1
            have hd_dvd : g ∣ d := (Finset.mem_filter.mp hd).2 ▸ Nat.gcd_dvd_left d q
            have hd₁_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd_pos hd_dvd) hg_pos
            have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hd_dvd
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp_pos : 0 < p := hSP_pos p hp
            rw [Nat.cast_mul, map_mul, mPhase_mul t hd_pos hp_pos, ← hd_eq, mPhase_mul t hg_pos hd₁_pos, hd_eq]
            rw [← mPhase_eq_div_cpow t hd₁_pos, ← mPhase_eq_div_cpow t hp_pos]
            ring
          have hDsum_eq : (∑ d ∈ SD.filter (fun d => Nat.gcd d q = g),
                c d * χstar ((d / g : ℕ) : ZMod qstar) / ((d / g : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
              Dsum g r qstar χstar := by
            dsimp [Dsum]
            have hbij : (∑ d ∈ SD.filter (fun d => Nat.gcd d q = g),
                  c d * χstar ((d / g : ℕ) : ZMod qstar) / ((d / g : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
                ∑ d₁ ∈ (((SD.filter (fun d => g ∣ d)).image (· / g)).filter (fun d₁ => d₁.Coprime r)).filter
                    (fun d₁ => d₁.Coprime qstar),
                  c (g * d₁) * χstar (d₁ : ZMod qstar) / (d₁ : ℂ) ^ ((t : ℂ) * Complex.I) := by
              refine Finset.sum_bij (fun d _ => d / g) ?_ ?_ ?_ ?_
              · intro d hd
                obtain ⟨hdSD, hgcd⟩ := Finset.mem_filter.mp hd
                have hd_dvd : g ∣ d := hgcd ▸ Nat.gcd_dvd_left d q
                have hd₁_cop : (d / g).Coprime (qstar * r) := by
                  rw [hr_eq]
                  have := Nat.coprime_div_gcd_div_gcd (m := d) (n := q) (by rwa [hgcd])
                  simpa [hgcd, q₁] using this
                have hcr := Nat.coprime_mul_iff_right.mp hd₁_cop
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hdSD, hd_dvd⟩, rfl⟩, hcr.2⟩, hcr.1⟩
              · intro d1 hd1 d2 hd2 hEq
                have h1 := Nat.mul_div_cancel' ((Finset.mem_filter.mp hd1).2 ▸ Nat.gcd_dvd_left d1 q)
                have h2 := Nat.mul_div_cancel' ((Finset.mem_filter.mp hd2).2 ▸ Nat.gcd_dvd_left d2 q)
                rw [← h1, ← h2, hEq]
              · intro d₁ hd₁
                obtain ⟨hd₁_f, hcop_q⟩ := Finset.mem_filter.mp hd₁
                obtain ⟨hd₁_im, hcop_r⟩ := Finset.mem_filter.mp hd₁_f
                obtain ⟨d, hd_f, rfl⟩ := Finset.mem_image.mp hd₁_im
                obtain ⟨hdSD, hd_dvd⟩ := Finset.mem_filter.mp hd_f
                refine ⟨d, Finset.mem_filter.mpr ⟨hdSD, ?_⟩, rfl⟩
                have hcop_q₁ : (d / g).Coprime q₁ := by
                  rw [← hr_eq]; exact Nat.coprime_mul_iff_right.mpr ⟨hcop_q, hcop_r⟩
                have hmul : d = g * (d / g) := (Nat.mul_div_cancel' hd_dvd).symm
                rw [hmul, ← hq_eq, Nat.gcd_mul_left, hcop_q₁.gcd_eq_one, mul_one]
              · intro d hd
                have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' ((Finset.mem_filter.mp hd).2 ▸ Nat.gcd_dvd_left d q)
                rw [hd_eq]
            rw [hbij]
            refine Finset.sum_subset (Finset.filter_subset _ _) fun d₁ hd₁ hnot => ?_
            have hnotcop : ¬ d₁.Coprime qstar := fun hc => hnot (Finset.mem_filter.mpr ⟨hd₁, hc⟩)
            have hzero : χstar (d₁ : ZMod qstar) = 0 :=
              MulChar.map_nonunit _ (fun hu => hnotcop ((ZMod.isUnit_iff_coprime d₁ qstar).mp hu))
            rw [hzero, mul_zero, zero_div]
          rw [hfact, hDsum_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_mPhase, mul_one, Complex.norm_natCast]
          have hgs := hgauss hcond χstar⁻¹ hχstar_prim.inv
          have hdiv_le : ((q.totient / q₁.totient : ℕ) : ℝ) ≤ (q.totient : ℝ) / (q₁.totient : ℝ) :=
            Nat.cast_div_le
          have h1 : ((q.totient / q₁.totient : ℕ) : ℝ) *
              ‖gaussSum (DirichletCharacter.changeLevel hcond χstar⁻¹) ZMod.stdAddChar‖ ≤
              ((q.totient : ℝ) / (q₁.totient : ℝ)) * Real.sqrt (qstar : ℝ) :=
            mul_le_mul hdiv_le hgs (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg (Dsum g r qstar χstar)) (norm_nonneg (Psum qstar χstar)))
          linarith [show (((q.totient / q₁.totient : ℕ) : ℝ) *
              ‖gaussSum (DirichletCharacter.changeLevel hcond χstar⁻¹) ZMod.stdAddChar‖) *
              (‖Dsum g r qstar χstar‖ * ‖Psum qstar χstar‖) =
              ((q.totient / q₁.totient : ℕ) : ℝ) *
              ‖gaussSum (DirichletCharacter.changeLevel hcond χstar⁻¹) ZMod.stdAddChar‖ *
              ‖Dsum g r qstar χstar‖ * ‖Psum qstar χstar‖ by ring,
            show (((q.totient : ℝ) / (q₁.totient : ℝ)) * Real.sqrt (qstar : ℝ)) *
              (‖Dsum g r qstar χstar‖ * ‖Psum qstar χstar‖) =
              ((q.totient : ℝ) / (q₁.totient : ℝ)) * Real.sqrt (qstar : ℝ) *
              ‖Dsum g r qstar χstar‖ * ‖Psum qstar χstar‖ by ring]
      -- Now restrict sum over g to (q / qstar).divisors.filter (· < G₀) and bound norm^2 by Cauchy-Schwarz
      have hset_eq : (q.divisors.filter (fun g => g < G₀)).filter (fun g => qstar ∣ q / g) =
          (q / qstar).divisors.filter (fun g => g < G₀) := by
        ext g
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨⟨hg_dvd, _⟩, hg_lt⟩, hq_dvd⟩
          have hmul : g * qstar ∣ q := (Nat.dvd_div_iff_mul_dvd hg_dvd).mp hq_dvd
          have hdiv : g ∣ q / qstar := (Nat.dvd_div_iff_mul_dvd hqstar_dvd).mpr (by rwa [mul_comm])
          have hqdiv_ne : q / qstar ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq_pos hqstar_dvd) hqstar_pos).ne'
          exact ⟨⟨hdiv, hqdiv_ne⟩, hg_lt⟩
        · rintro ⟨⟨hg_dvd, _⟩, hg_lt⟩
          have hmul : qstar * g ∣ q := (Nat.dvd_div_iff_mul_dvd hqstar_dvd).mp hg_dvd
          have hg_dvd_q : g ∣ q := dvd_trans (dvd_mul_left g qstar) hmul
          have hq_dvd : qstar ∣ q / g := (Nat.dvd_div_iff_mul_dvd hg_dvd_q).mpr (by rwa [mul_comm])
          exact ⟨⟨⟨hg_dvd_q, hq_pos.ne'⟩, hg_lt⟩, hq_dvd⟩
      -- Bound norm of sum by sum of norms over S_g = (q / qstar).divisors.filter (· < G₀)
      set S_g := (q / qstar).divisors.filter (fun g => g < G₀)
      have hnorm_le : ‖∑ u : (ZMod q)ˣ, F (u : ZMod q).val * star (χ (u : ZMod q))‖ ≤
          ∑ g ∈ S_g,
            (((q.totient : ℝ) / ((q / g).totient : ℝ)) * Real.sqrt (qstar : ℝ) *
              ‖Dsum g (q / qstar / g) qstar χstar‖ * ‖Psum qstar χstar‖) := by
        rw [hswap_u]
        rw [← Finset.sum_filter_of_ne (p := fun g => qstar ∣ q / g) (fun g hg hne => by
          by_contra hnot; exact hne ((hterm_g_eval g hg).1 hnot))]
        rw [hset_eq]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
        have hg_mem_q : g ∈ (q.divisors.filter (fun g => g < G₀)).filter (fun g => qstar ∣ q / g) :=
          hset_eq.symm ▸ hg
        exact (hterm_g_eval g (Finset.mem_filter.mp hg_mem_q).1).2 (Finset.mem_filter.mp hg_mem_q).2
      -- Square and apply Cauchy-Schwarz over g ∈ S_g (card S_g ≤ (q / qstar).divisors.card)
      have hcs := sq_sum_le_card_mul_sum_sq (s := S_g)
        (f := fun g => ((q.totient : ℝ) / ((q / g).totient : ℝ)) * Real.sqrt (qstar : ℝ) *
          ‖Dsum g (q / qstar / g) qstar χstar‖ * ‖Psum qstar χstar‖)
      have hsq : ‖∑ u : (ZMod q)ˣ, F (u : ZMod q).val * star (χ (u : ZMod q))‖ ^ 2 ≤
          ((q / qstar).divisors.card : ℝ) * ∑ g ∈ S_g,
            (((q.totient : ℝ) / ((q / g).totient : ℝ)) ^ 2 * (qstar : ℝ) *
              (‖Dsum g (q / qstar / g) qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2)) := by
        have hcard : (S_g.card : ℝ) ≤ ((q / qstar).divisors.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        have h1 := (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
        refine h1.trans ((mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
        congr 1; refine Finset.sum_congr rfl fun g _ => ?_
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
      -- Multiply by (q.totient)⁻¹ and bound each term using totient_mul_le, totient_mul_ge, divisor_card_mul_le
      have hphi_q_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
      calc ((q.totient : ℝ)⁻¹) * _
          ≤ ((q.totient : ℝ)⁻¹) * (((q / qstar).divisors.card : ℝ) * ∑ g ∈ S_g,
              (((q.totient : ℝ) / ((q / g).totient : ℝ)) ^ 2 * (qstar : ℝ) *
                (‖Dsum g (q / qstar / g) qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ∑ g ∈ S_g,
              (((q / qstar).divisors.card : ℝ) * (q.totient : ℝ) / ((q / g).totient : ℝ) ^ 2 * (qstar : ℝ)) *
                (‖Dsum g (q / qstar / g) qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2) := by
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            field_simp [hphi_q_pos.ne']
        _ ≤ ∑ g ∈ S_g,
              (((g.divisors.card : ℝ) * (g : ℝ) * (((q / qstar / g).divisors.card : ℝ))) /
                  (((q / qstar / g).totient : ℝ))) *
                ((qstar : ℝ) / (qstar.totient : ℝ)) *
                (‖Dsum g (q / qstar / g) qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2) := by
            refine Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hg_dvd_u : g ∣ q / qstar := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
            have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hg).1
            set u := q / qstar
            set r := u / g
            have hu_eq : g * r = u := Nat.mul_div_cancel' hg_dvd_u
            have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hq_pos hqstar_dvd) hqstar_pos
            have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hu_pos hg_dvd_u) hg_pos
            have hq_eq_g : g * (q / g) = q := Nat.mul_div_cancel'
              (dvd_trans hg_dvd_u (Nat.div_dvd_of_dvd hqstar_dvd))
            have hq_g_eq : q / g = qstar * r := by
              have h1 : g * (qstar * r) = g * (q / g) := by
                calc g * (qstar * r) = qstar * (g * r) := by ring
                  _ = qstar * u := by rw [hu_eq]
                  _ = q := Nat.mul_div_cancel' hqstar_dvd
                  _ = g * (q / g) := hq_eq_g.symm
              exact (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm
            have hphi_q_le : (q.totient : ℝ) ≤ (g : ℝ) * ((q / g).totient : ℝ) := by
              have : q.totient ≤ g * (q / g).totient := by
                conv_lhs => rw [← hq_eq_g]
                exact htot_mul_le g (q / g)
              exact_mod_cast this
            have hphi_qg_ge : (qstar.totient : ℝ) * (r.totient : ℝ) ≤ ((q / g).totient : ℝ) := by
              have : qstar.totient * r.totient ≤ (q / g).totient := by rw [hq_g_eq]; exact htot_mul_ge qstar r
              exact_mod_cast this
            have hdiv_u_le : (u.divisors.card : ℝ) ≤ (g.divisors.card : ℝ) * (r.divisors.card : ℝ) := by
              have : u.divisors.card ≤ g.divisors.card * r.divisors.card := by
                rw [← hu_eq]; exact hdiv_mul_le g r
              exact_mod_cast this
            have hphi_qg_pos : (0 : ℝ) < ((q / g).totient : ℝ) := by
              exact_mod_cast Nat.totient_pos.mpr (by rw [hq_g_eq]; exact Nat.mul_pos hqstar_pos hr_pos)
            have hphi_r_pos : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr_pos
            have hphi_qs_pos : (0 : ℝ) < (qstar.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqstar_pos
            have hfrac1 : (q.totient : ℝ) / ((q / g).totient : ℝ) ^ 2 ≤ (g : ℝ) / ((q / g).totient : ℝ) := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hphi_qg_pos) hphi_qg_pos]
              nlinarith
            have hfrac2 : (g : ℝ) / ((q / g).totient : ℝ) ≤ (g : ℝ) / ((qstar.totient : ℝ) * (r.totient : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hphi_qs_pos hphi_r_pos) hphi_qg_ge
            have hfrac := hfrac1.trans hfrac2
            calc (u.divisors.card : ℝ) * (q.totient : ℝ) / ((q / g).totient : ℝ) ^ 2 * (qstar : ℝ)
                = (u.divisors.card : ℝ) * ((q.totient : ℝ) / ((q / g).totient : ℝ) ^ 2) * (qstar : ℝ) := by ring
              _ ≤ ((g.divisors.card : ℝ) * (r.divisors.card : ℝ)) *
                    ((g : ℝ) / ((qstar.totient : ℝ) * (r.totient : ℝ))) * (qstar : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul hdiv_u_le hfrac (by positivity) (by positivity)) (Nat.cast_nonneg _)
              _ = (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
                    ((qstar : ℝ) / (qstar.totient : ℝ)) := by ring
    -- Sum hper_chi over χstar ∈ ShortAP.primitiveChars qstar and swap with ∑ g
    rw [Finset.mul_sum]
    calc ∑ χstar ∈ ShortAP.primitiveChars qstar,
            ((q.totient : ℝ)⁻¹) * ‖∑ u : (ZMod q)ˣ, F (u : ZMod q).val *
              star ((DirichletCharacter.changeLevel hqstar_dvd χstar) (u : ZMod q))‖ ^ 2
        ≤ ∑ χstar ∈ ShortAP.primitiveChars qstar,
            ∑ g ∈ (q / qstar).divisors.filter (fun g => g < G₀),
              (((g.divisors.card : ℝ) * (g : ℝ) * (((q / qstar / g).divisors.card : ℝ))) /
                  (((q / qstar / g).totient : ℝ))) *
                ((qstar : ℝ) / (qstar.totient : ℝ)) *
                  (‖Dsum g (q / qstar / g) qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2) :=
          Finset.sum_le_sum hper_chi
      _ = ∑ g ∈ (q / qstar).divisors.filter (fun g => g < G₀),
            (((g.divisors.card : ℝ) * (g : ℝ) * (((q / qstar / g).divisors.card : ℝ))) /
                (((q / qstar / g).totient : ℝ))) *
              ((qstar : ℝ) / (qstar.totient : ℝ)) *
                ∑ χstar ∈ ShortAP.primitiveChars qstar,
                  ‖Dsum g (q / qstar / g) qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]
  -- Step 2: Sum hper_q over q ∈ Ico R (2*R) and reindex (q, qstar, g) ↦ (g, r = q / qstar / g, qstar)
  refine (Finset.sum_le_sum hper_q).trans ?_
  let LHS_S := ((Finset.Ico R (2 * R)).sigma (fun q => q.divisors)).sigma
    (fun qq => (qq.1 / qq.2).divisors.filter (fun g => g < G₀))
  let RHS_S := ((Finset.Ico 1 G₀).sigma (fun g => Finset.Icc 1 (2 * R / g))).sigma
    (fun gr => Finset.Icc 1 (2 * R / (gr.1 * gr.2)))
  let Φ : (Σ qq : (Σ _q : ℕ, ℕ), ℕ) → (Σ gr : (Σ _g : ℕ, ℕ), ℕ) :=
    fun x => ⟨⟨x.2, x.1.1 / x.1.2 / x.2⟩, x.1.2⟩
  let term : (Σ gr : (Σ _g : ℕ, ℕ), ℕ) → ℝ := fun y =>
    (((y.1.1.divisors.card : ℝ) * (y.1.1 : ℝ) * (y.1.2.divisors.card : ℝ)) / (y.1.2.totient : ℝ)) *
      ((y.2 : ℝ) / (y.2.totient : ℝ)) *
        ∑ χstar ∈ ShortAP.primitiveChars y.2, ‖Dsum y.1.1 y.1.2 y.2 χstar‖ ^ 2 * ‖Psum y.2 χstar‖ ^ 2
  have hLHS_eq : (∑ q ∈ Finset.Ico R (2 * R), ∑ qstar ∈ q.divisors,
        ∑ g ∈ (q / qstar).divisors.filter (fun g => g < G₀),
          (((g.divisors.card : ℝ) * (g : ℝ) * (((q / qstar / g).divisors.card : ℝ))) /
              (((q / qstar / g).totient : ℝ))) *
            ((qstar : ℝ) / (qstar.totient : ℝ)) *
              ∑ χstar ∈ ShortAP.primitiveChars qstar,
                ‖Dsum g (q / qstar / g) qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2) =
      ∑ x ∈ LHS_S, term (Φ x) := by
    dsimp [LHS_S, term, Φ]
    rw [Finset.sum_sigma, Finset.sum_sigma]
  have hRHS_eq : (∑ g ∈ Finset.Ico 1 G₀, ∑ r ∈ Finset.Icc 1 (2 * R / g),
        (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
          ∑ qstar ∈ Finset.Icc 1 (2 * R / (g * r)),
            ((qstar : ℝ) / (qstar.totient : ℝ)) *
              ∑ χstar ∈ ShortAP.primitiveChars qstar,
                ‖Dsum g r qstar χstar‖ ^ 2 * ‖Psum qstar χstar‖ ^ 2) =
      ∑ y ∈ RHS_S, term y := by
    dsimp [RHS_S, term]
    rw [Finset.sum_sigma, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun qstar _ => by ring
  have hΦ_maps : ∀ x ∈ LHS_S, Φ x ∈ RHS_S := by
    intro x hx
    obtain ⟨hqq, hg⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq, hqstar⟩ := Finset.mem_sigma.mp hqq
    have hq_pos : 0 < x.1.1 := lt_of_lt_of_le (by omega) (Finset.mem_Ico.mp hq).1
    have hq_lt : x.1.1 < 2 * R := (Finset.mem_Ico.mp hq).2
    have hqstar_dvd : x.1.2 ∣ x.1.1 := (Nat.mem_divisors.mp hqstar).1
    have hqstar_pos : 0 < x.1.2 := Nat.pos_of_mem_divisors hqstar
    obtain ⟨hg_div, hg_lt⟩ := Finset.mem_filter.mp hg
    have hg_dvd : x.2 ∣ x.1.1 / x.1.2 := (Nat.mem_divisors.mp hg_div).1
    have hg_pos : 0 < x.2 := Nat.pos_of_mem_divisors hg_div
    have hu_pos : 0 < x.1.1 / x.1.2 := Nat.div_pos (Nat.le_of_dvd hq_pos hqstar_dvd) hqstar_pos
    have hr_pos : 0 < x.1.1 / x.1.2 / x.2 := Nat.div_pos (Nat.le_of_dvd hu_pos hg_dvd) hg_pos
    have hprod_eq : x.2 * (x.1.1 / x.1.2 / x.2) * x.1.2 = x.1.1 := by
      rw [Nat.mul_div_cancel' hg_dvd, mul_comm, Nat.mul_div_cancel' hqstar_dvd]
    have hgr_le : x.2 * (x.1.1 / x.1.2 / x.2) ≤ 2 * R := by
      calc x.2 * (x.1.1 / x.1.2 / x.2) ≤ x.2 * (x.1.1 / x.1.2 / x.2) * x.1.2 :=
            Nat.le_mul_of_pos_right _ hqstar_pos
        _ = x.1.1 := hprod_eq
        _ ≤ 2 * R := hq_lt.le
    have hr_le : x.1.1 / x.1.2 / x.2 ≤ 2 * R / x.2 :=
      (Nat.le_div_iff_mul_le hg_pos).mpr (by rw [mul_comm]; exact hgr_le)
    have hqstar_le : x.1.2 ≤ 2 * R / (x.2 * (x.1.1 / x.1.2 / x.2)) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos hg_pos hr_pos)).mpr (by rw [mul_comm, hprod_eq]; exact hq_lt.le)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hg_pos, hg_lt⟩,
      Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩⟩, Finset.mem_Icc.mpr ⟨hqstar_pos, hqstar_le⟩⟩
  have hΦ_inj : Set.InjOn Φ (LHS_S : Set _) := by
    intro x1 hx1 x2 hx2 hEq
    have hprod : ∀ x ∈ LHS_S, x.2 * (x.1.1 / x.1.2 / x.2) * x.1.2 = x.1.1 := by
      intro x hx
      obtain ⟨hqq, hg⟩ := Finset.mem_sigma.mp hx
      obtain ⟨_, hqstar⟩ := Finset.mem_sigma.mp hqq
      have hqstar_dvd := (Nat.mem_divisors.mp hqstar).1
      have hg_dvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
      rw [Nat.mul_div_cancel' hg_dvd, mul_comm, Nat.mul_div_cancel' hqstar_dvd]
    have hg_eq : x1.2 = x2.2 := congrArg (fun y => y.1.1) hEq
    have hr_eq : x1.1.1 / x1.1.2 / x1.2 = x2.1.1 / x2.1.2 / x2.2 := congrArg (fun y => y.1.2) hEq
    have hqs_eq : x1.1.2 = x2.1.2 := congrArg Sigma.snd hEq
    have hq_eq : x1.1.1 = x2.1.1 := by
      rw [← hprod x1 hx1, ← hprod x2 hx2, hr_eq, hg_eq, hqs_eq]
    cases x1 with | mk qq1 g1 =>
    cases x2 with | mk qq2 g2 =>
    cases qq1; cases qq2; simp_all
  rw [hLHS_eq, hRHS_eq, ← Finset.sum_image hΦ_inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hΦ_maps)
    (fun y _ _ => by dsimp [term]; positivity)

end
end F2Ae58Part5c

-- === part6_small_g_mellin.lean ===
open scoped BigOperators Classical
open Finset MeasureTheory Complex

namespace F2Ae58Part6
open F2Ae58Common

noncomputable section

/-- Elementary 3-line pointwise split: for `x, y ≥ 0`, `y ≤ Pmax`, `V > 0`:
`x^2 * y^2 ≤ V^2 * y^2 + V^(-38) * x^40 * Pmax^2`. -/
lemma sq_mul_sq_le_small_add_large {x y V Pmax : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hV : 0 < V) (hP : y ≤ Pmax) :
    x ^ 2 * y ^ 2 ≤ V ^ 2 * y ^ 2 + (V ^ 38)⁻¹ * x ^ 40 * Pmax ^ 2 := by
  by_cases hle : x ≤ V
  · have h1 : x ^ 2 * y ^ 2 ≤ V ^ 2 * y ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hle 2) (sq_nonneg y)
    have h2 : 0 ≤ (V ^ 38)⁻¹ * x ^ 40 * Pmax ^ 2 := by positivity
    linarith
  · have hgt : V ≤ x := le_of_not_ge hle
    have hpow : V ^ 38 ≤ x ^ 38 := pow_le_pow_left₀ hV.le hgt 38
    have h1 : 1 ≤ (V ^ 38)⁻¹ * x ^ 38 := by
      rw [inv_mul_eq_div, one_le_div (pow_pos hV 38)]
      exact hpow
    have h2 : x ^ 2 ≤ (V ^ 38)⁻¹ * x ^ 40 := by
      calc x ^ 2 = 1 * x ^ 2 := (one_mul _).symm
        _ ≤ ((V ^ 38)⁻¹ * x ^ 38) * x ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
        _ = (V ^ 38)⁻¹ * x ^ 40 := by ring
    have h3 : y ^ 2 ≤ Pmax ^ 2 := pow_le_pow_left₀ hy hP 2
    have h4 : x ^ 2 * y ^ 2 ≤ (V ^ 38)⁻¹ * x ^ 40 * Pmax ^ 2 :=
      mul_le_mul h2 h3 (sq_nonneg y) (by positivity)
    linarith [mul_nonneg (sq_nonneg V) (sq_nonneg y)]

private lemma sum_gr_weight_bound (R G₀ : ℕ) {L M_inner : ℝ} (hM_nn : 0 ≤ M_inner)
    (hdiv_tot_tau : ∀ m : ℕ, 1 ≤ m → (m : ℝ) / (m.totient : ℝ) ≤ (m.divisors.card : ℝ))
    (hsum_tau : ∑ g ∈ Finset.Icc 1 (2 * R), (g.divisors.card : ℝ) / (g : ℝ) ≤ (2 * L) ^ 2)
    (hsum_tau_sq : ∑ r ∈ Finset.Icc 1 (2 * R), ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) ≤ (2 * L) ^ 4)
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ g ∈ Finset.Ico 1 G₀, ∀ r ∈ Finset.Icc 1 (2 * R / g), f g r ≤ M_inner / (g : ℝ) ^ 2) :
    (∑ g ∈ Finset.Ico 1 G₀, ∑ r ∈ Finset.Icc 1 (2 * R / g),
        (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) * f g r) ≤
      ((2 * L) ^ 2 * (2 * L) ^ 4) * M_inner := by
  have hstep : (∑ g ∈ Finset.Ico 1 G₀, ∑ r ∈ Finset.Icc 1 (2 * R / g),
        (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) * f g r) ≤
      (∑ g ∈ Finset.Icc 1 (2 * R), (g.divisors.card : ℝ) / (g : ℝ)) *
        (∑ r ∈ Finset.Icc 1 (2 * R), ((r.divisors.card : ℝ) ^ 2) / (r : ℝ)) * M_inner := by
    have h1' : ∀ g ∈ Finset.Ico 1 G₀,
        (∑ r ∈ Finset.Icc 1 (2 * R / g),
          (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) * f g r) ≤
        (if g ≤ 2 * R then ((g.divisors.card : ℝ) / (g : ℝ)) *
          (∑ r ∈ Finset.Icc 1 (2 * R), ((r.divisors.card : ℝ) ^ 2) / (r : ℝ)) * M_inner else 0) := by
      intro g hg
      have hg1 : 1 ≤ g := (Finset.mem_Ico.mp hg).1
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
      by_cases hgle : g ≤ 2 * R
      · rw [if_pos hgle]
        calc _ ≤ ∑ r ∈ Finset.Icc 1 (2 * R / g),
                (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
                  (M_inner / (g : ℝ) ^ 2) :=
              Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hf g hg r hr) (by positivity)
          _ ≤ ∑ r ∈ Finset.Icc 1 (2 * R / g),
                ((g.divisors.card : ℝ) / (g : ℝ)) * (((r.divisors.card : ℝ) ^ 2) / (r : ℝ)) * M_inner := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
              have hrtau : (r.divisors.card : ℝ) / (r.totient : ℝ) ≤ ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) := by
                have h := hdiv_tot_tau r hr1
                have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r.divisors.card)
                have h2 := div_le_div_of_nonneg_right h1 hr_pos.le
                have hL_eq : (r.divisors.card : ℝ) * ((r : ℝ) / (r.totient : ℝ)) / (r : ℝ) =
                    (r.divisors.card : ℝ) / (r.totient : ℝ) := by field_simp [hr_pos.ne']
                have hR_eq : (r.divisors.card : ℝ) * (r.divisors.card : ℝ) / (r : ℝ) =
                    ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) := by ring
                rw [hL_eq, hR_eq] at h2; exact h2
              have heqL : (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
                    (M_inner / (g : ℝ) ^ 2) =
                  ((g.divisors.card : ℝ) / (g : ℝ)) * ((r.divisors.card : ℝ) / (r.totient : ℝ)) * M_inner := by
                field_simp [hg_pos.ne']
              rw [heqL]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrtau (by positivity)) hM_nn
          _ = ((g.divisors.card : ℝ) / (g : ℝ)) *
                (∑ r ∈ Finset.Icc 1 (2 * R / g), ((r.divisors.card : ℝ) ^ 2) / (r : ℝ)) * M_inner := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ ((g.divisors.card : ℝ) / (g : ℝ)) *
                (∑ r ∈ Finset.Icc 1 (2 * R), ((r.divisors.card : ℝ) ^ 2) / (r : ℝ)) * M_inner := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hM_nn
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)) (fun _ _ _ => by positivity)
      · rw [if_neg hgle]
        have h0 : 2 * R / g = 0 := Nat.div_eq_of_lt (by omega)
        rw [h0]
        have hemp : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
        rw [hemp, Finset.sum_empty]
    calc _ ≤ ∑ g ∈ Finset.Ico 1 G₀, (if g ≤ 2 * R then ((g.divisors.card : ℝ) / (g : ℝ)) *
              (∑ r ∈ Finset.Icc 1 (2 * R), ((r.divisors.card : ℝ) ^ 2) / (r : ℝ)) * M_inner else 0) :=
          Finset.sum_le_sum h1'
      _ = ∑ g ∈ (Finset.Ico 1 G₀).filter (· ≤ 2 * R), ((g.divisors.card : ℝ) / (g : ℝ)) *
            (∑ r ∈ Finset.Icc 1 (2 * R), ((r.divisors.card : ℝ) ^ 2) / (r : ℝ)) * M_inner := by
          rw [Finset.sum_filter]
      _ ≤ ∑ g ∈ Finset.Icc 1 (2 * R), ((g.divisors.card : ℝ) / (g : ℝ)) *
            (∑ r ∈ Finset.Icc 1 (2 * R), ((r.divisors.card : ℝ) ^ 2) / (r : ℝ)) * M_inner := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) (fun _ _ _ => by positivity)
          obtain ⟨hgIco, hgle⟩ := Finset.mem_filter.mp hg
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hgIco).1, hgle⟩
      _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]
  exact hstep.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hsum_tau hsum_tau_sq (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hM_nn)

/-- Complete Piece 2 Mellin integral bound combining `prim_char_bilinear_bound`,
`ShortAP.hybrid_character_mean_square`, `dirichlet_poly_pow_20_mean_square`,
and `dyadic_t_integral_le`. -/
theorem small_g_mellin_bound
    (R D G₀ N_P : ℕ) (hR : 1 ≤ R) (hD : 1 ≤ D) (hG₀ : 1 ≤ G₀) (hNP : 1 ≤ N_P)
    {T L Vscale Cc Pmax Cdiv ε : ℝ}
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hVscale : 1 ≤ Vscale)
    (hCc : 0 ≤ Cc) (hPmax : 0 ≤ Pmax) (hCdiv : 0 < Cdiv) (hε : 0 < ε)
    (hL_log : (Nat.log 2 (2 * R) : ℝ) + 1 ≤ 2 * L)
    (hL_harm : ∑ a ∈ Finset.Icc 1 (2 * R), (1 : ℝ) / (a : ℝ) ≤ 2 * L)
    (SD SP : Finset ℕ)
    (hSD : ∀ d ∈ SD, D < d ∧ d ≤ 2 * D)
    (hSP : SP ⊆ Finset.Icc 1 N_P)
    (c b : ℕ → ℂ)
    (hc : ∀ d ∈ SD, ‖c d‖ ≤ Cc)
    (hb_sum : ∑ p ∈ SP, ‖b p‖ ≤ Pmax)
    -- Helpers from Parts 1, 3, 5c:
    (hdiv_tot_log : ∀ m : ℕ, 1 ≤ m → (m : ℝ) / (m.totient : ℝ) ≤ (Nat.log 2 m : ℝ) + 1)
    (hdiv_tot_tau : ∀ m : ℕ, 1 ≤ m → (m : ℝ) / (m.totient : ℝ) ≤ (m.divisors.card : ℝ))
    (hsum_tau : ∑ g ∈ Finset.Icc 1 (2 * R), (g.divisors.card : ℝ) / (g : ℝ) ≤
      (∑ a ∈ Finset.Icc 1 (2 * R), (1 : ℝ) / (a : ℝ)) ^ 2)
    (hsum_tau_sq : ∑ r ∈ Finset.Icc 1 (2 * R), ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) ≤
      (∑ a ∈ Finset.Icc 1 (2 * R), (1 : ℝ) / (a : ℝ)) ^ 4)
    (hdyadic : ∀ {F : ℝ → ℝ}, Continuous F → (∀ t, 0 ≤ F t) → ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ T' : ℝ, T ≤ T' → ∫ t in (-T')..T', F t ≤ A * T' + B) →
      ∫ t : ℝ, (T / (T + |t|)) ^ 2 * F t ≤ 6 * A * T + 3 * B)
    (hpow20 : ∀ (Q : ℕ) (_hQ : 1 ≤ Q) (T' : ℝ) (_hT' : 1 ≤ T')
      (Dmax : ℕ) (_hDmax : 1 ≤ Dmax) (S : Finset ℕ) (_hS : S ⊆ Finset.Icc 1 Dmax)
      (a : ℕ → ℂ) (_ha : ∀ d ∈ S, ‖a d‖ ≤ Cc),
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ ShortAP.primitiveChars q,
        ∫ t : ℝ in (-T')..T', ‖∑ d ∈ S, a d * χ (d : ZMod q) / (d : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 40) ≤
      (8 * Real.pi) * (Real.pi + 1) * ((Q : ℝ) ^ 2 * T' + ((Dmax ^ 20 : ℕ) : ℝ)) *
        ((Dmax ^ 20 : ℕ) : ℝ) * Cc ^ 40 * (Cdiv * (((Dmax ^ 20 : ℕ) : ℝ)) ^ ε) ^ 38)
    (hprim_bilin : ∀ t : ℝ,
      (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ d ∈ SD.filter (fun d => Nat.gcd d q < G₀),
            ∑ p ∈ SP, c d * b p * mPhase t (d * p) * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) ≤
      ∑ g ∈ Finset.Ico 1 G₀,
        ∑ r ∈ Finset.Icc 1 (2 * R / g),
          (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
            ∑ qstar ∈ Finset.Icc 1 (2 * R / (g * r)),
              ((qstar : ℝ) / (qstar.totient : ℝ)) *
                ∑ χstar ∈ ShortAP.primitiveChars qstar,
                  ‖∑ d₁ ∈ ((SD.filter (fun d => g ∣ d)).image (· / g)).filter (fun d₁ => d₁.Coprime r),
                    c (g * d₁) * χstar (d₁ : ZMod qstar) / (d₁ : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 *
                  ‖∑ p ∈ SP, b p * χstar (p : ZMod qstar) / (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) :
    let F : ℝ → ℝ := fun t =>
      ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ d ∈ SD.filter (fun d => Nat.gcd d q < G₀),
            ∑ p ∈ SP, c d * b p * mPhase t (d * p) * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2
    let K_div : ℝ := Cdiv * (((((2 * D) ^ 20 : ℕ) : ℝ)) ^ ε)
    let C_large : ℝ := Pmax ^ 2 * Vscale ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 * K_div ^ 38
    (∫ t : ℝ, (T / (T + |t|)) ^ 2 * F t) ≤
      (8 * Real.pi) * (Real.pi + 1) * (2 * L) ^ 7 *
        ( ((D : ℝ) ^ 2 / Vscale ^ 2) * (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T + 3 * (N_P : ℝ)) * (∑ p ∈ SP, ‖b p‖ ^ 2) +
          C_large * (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 3) * (D : ℝ) ^ 2 ) := by
  intro F K_div C_large
  have hFcont : Continuous F := by
    dsimp [F, mPhase]
    refine continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ => ?_
    refine (Continuous.norm ?_).pow 2
    refine continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ => ?_
    fun_prop
  have hFnn : ∀ t, 0 ≤ F t := fun t =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hG₀_pos : (0 : ℝ) < (G₀ : ℝ) := by exact_mod_cast (show 0 < G₀ by omega)
  have hKdiv_nn : 0 ≤ K_div := by dsimp [K_div]; positivity
  have hClarge_nn : 0 ≤ C_large := by dsimp [C_large]; positivity
  set C₀ : ℝ := (8 * Real.pi) * (Real.pi + 1) * (2 * L) ^ 7
  set A : ℝ := C₀ * (((D : ℝ) ^ 2 / Vscale ^ 2) * ((2 * R : ℕ) : ℝ) ^ 2 * (∑ p ∈ SP, ‖b p‖ ^ 2) +
      C_large * (((2 * R : ℕ) : ℝ) ^ 2 / (((D : ℝ) / (G₀ : ℝ)) ^ 20)) * (D : ℝ) ^ 2)
  set B : ℝ := C₀ * (((D : ℝ) ^ 2 / Vscale ^ 2) * (N_P : ℝ) * (∑ p ∈ SP, ‖b p‖ ^ 2) +
      C_large * (D : ℝ) ^ 2)
  have hA_nn : 0 ≤ A := by
    dsimp [A, C₀]
    refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · positivity
  have hB_nn : 0 ≤ B := by
    dsimp [B, C₀]
    refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · positivity
  -- Prove ∫_{-T'}^{T'} F t ≤ A * T' + B for all T' ≥ T
  have hbd : ∀ T' : ℝ, T ≤ T' → ∫ t in (-T')..T', F t ≤ A * T' + B := by
    intro T' hT'
    have hT'1 : 1 ≤ T' := hT.trans hT'
    have hT'pos : 0 < T' := lt_of_lt_of_le zero_lt_one hT'1
    let Dsum : ℕ → ℕ → (qstar : ℕ) → DirichletCharacter ℂ qstar → ℝ → ℂ := fun g r qstar χstar t =>
      ∑ d₁ ∈ ((SD.filter (fun d => g ∣ d)).image (· / g)).filter (fun d₁ => d₁.Coprime r),
        c (g * d₁) * χstar (d₁ : ZMod qstar) / (d₁ : ℂ) ^ ((t : ℂ) * Complex.I)
    let Psum : (qstar : ℕ) → DirichletCharacter ℂ qstar → ℝ → ℂ := fun qstar χstar t =>
      ∑ p ∈ SP, b p * χstar (p : ZMod qstar) / (p : ℂ) ^ ((t : ℂ) * Complex.I)
    have hDcont : ∀ g r qstar χstar, Continuous (fun t => Dsum g r qstar χstar t) := by
      intro g r qstar χstar
      dsimp [Dsum]
      refine continuous_finset_sum _ fun d₁ hd₁ => ?_
      have hd₁_pos : 0 < d₁ := by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hd₁).1
        obtain ⟨hdSD, hgdvd⟩ := Finset.mem_filter.mp hd
        have hd_pos : 0 < d := by linarith [(hSD d hdSD).1]
        have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgdvd hd_pos
        exact Nat.div_pos (Nat.le_of_dvd hd_pos hgdvd) hg_pos
      have hne : (d₁ : ℂ) ≠ 0 := by exact_mod_cast hd₁_pos.ne'
      refine continuous_const.div ?_ (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hne))
      exact Continuous.const_cpow (by fun_prop) (Or.inl hne)
    have hPcont : ∀ qstar χstar, Continuous (fun t => Psum qstar χstar t) := by
      intro qstar χstar
      dsimp [Psum]
      refine continuous_finset_sum _ fun p hp => ?_
      have hp_pos : 0 < p := (Finset.mem_Icc.mp (hSP hp)).1
      have hne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      refine continuous_const.div ?_ (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hne))
      exact Continuous.const_cpow (by fun_prop) (Or.inl hne)
    have hP_bd : ∀ qstar χstar t, ‖Psum qstar χstar t‖ ≤ Pmax := by
      intro qstar χstar t
      dsimp [Psum]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun p hp => ?_).trans hb_sum
      have hp_pos : 0 < p := (Finset.mem_Icc.mp (hSP hp)).1
      have hcpow : ‖(p : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'), ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
        rw [show ((Real.log (p : ℝ) : ℝ) : ℂ) * ((t : ℂ) * Complex.I) =
            ((Real.log (p : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_div, hcpow, div_one, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
    -- Integrate hprim_bilin over [-T', T'] and pull integral inside finite sums
    have hint_RHS : Continuous (fun t : ℝ =>
        ∑ g ∈ Finset.Ico 1 G₀, ∑ r ∈ Finset.Icc 1 (2 * R / g),
          (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
            ∑ qstar ∈ Finset.Icc 1 (2 * R / (g * r)),
              ((qstar : ℝ) / (qstar.totient : ℝ)) *
                ∑ χstar ∈ ShortAP.primitiveChars qstar,
                  ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2) := by
      refine continuous_finset_sum _ fun g _ => continuous_finset_sum _ fun r _ => ?_
      refine Continuous.mul continuous_const ?_
      refine continuous_finset_sum (Finset.Icc 1 (2 * R / (g * r))) fun qstar _ => ?_
      refine Continuous.mul continuous_const ?_
      refine continuous_finset_sum (ShortAP.primitiveChars qstar) fun χstar _ => ?_
      exact ((hDcont g r qstar χstar).norm.pow 2).mul ((hPcont qstar χstar).norm.pow 2)
    have h1 : (∫ t in (-T')..T', F t) ≤
        ∑ g ∈ Finset.Ico 1 G₀, ∑ r ∈ Finset.Icc 1 (2 * R / g),
          (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
            ∑ qstar ∈ Finset.Icc 1 (2 * R / (g * r)),
              ((qstar : ℝ) / (qstar.totient : ℝ)) *
                ∑ χstar ∈ ShortAP.primitiveChars qstar,
                  ∫ t in (-T')..T', ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2 := by
      have hDP_cont : ∀ g r qstar χstar, Continuous (fun t : ℝ =>
          ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2) := fun g r qstar χstar =>
        ((continuous_pow 2).comp (hDcont g r qstar χstar).norm).mul
          ((continuous_pow 2).comp (hPcont qstar χstar).norm)
      have hmono : (∫ t in (-T')..T', F t) ≤
          ∫ t in (-T')..T',
            ∑ g ∈ Finset.Ico 1 G₀, ∑ r ∈ Finset.Icc 1 (2 * R / g),
              (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
                ∑ qstar ∈ Finset.Icc 1 (2 * R / (g * r)),
                  ((qstar : ℝ) / (qstar.totient : ℝ)) *
                    ∑ χstar ∈ ShortAP.primitiveChars qstar,
                      ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith)
          (hFcont.intervalIntegrable _ _) (hint_RHS.intervalIntegrable _ _)
          (fun t _ => hprim_bilin t)
      refine hmono.trans_eq ?_
      have hInt_chi : ∀ (g r qstar : ℕ) (χstar : DirichletCharacter ℂ qstar), IntervalIntegrable
          (fun t : ℝ => ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2) volume (-T') T' :=
        fun g r qstar χstar => (hDP_cont g r qstar χstar).intervalIntegrable _ _
      have hCont_qs : ∀ (g r qstar : ℕ), Continuous
          (fun t : ℝ => ((qstar : ℝ) / (qstar.totient : ℝ)) *
            ∑ χstar ∈ ShortAP.primitiveChars qstar, ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2) :=
        fun g r qstar => continuous_const.mul (continuous_finset_sum (ShortAP.primitiveChars qstar) fun χstar _ => hDP_cont g r qstar χstar)
      have hCont_r : ∀ (g r : ℕ), Continuous
          (fun t : ℝ => (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
            ∑ qstar ∈ Finset.Icc 1 (2 * R / (g * r)),
              ((qstar : ℝ) / (qstar.totient : ℝ)) *
                ∑ χstar ∈ ShortAP.primitiveChars qstar, ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2) :=
        fun g r => continuous_const.mul (continuous_finset_sum (Finset.Icc 1 (2 * R / (g * r))) fun qstar _ => hCont_qs g r qstar)
      have hCont_g : ∀ (g : ℕ), Continuous
          (fun t : ℝ => ∑ r ∈ Finset.Icc 1 (2 * R / g),
            (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
              ∑ qstar ∈ Finset.Icc 1 (2 * R / (g * r)),
                ((qstar : ℝ) / (qstar.totient : ℝ)) *
                  ∑ χstar ∈ ShortAP.primitiveChars qstar, ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2) :=
        fun g => continuous_finset_sum (Finset.Icc 1 (2 * R / g)) fun r _ => hCont_r g r
      rw [intervalIntegral.integral_finsetSum (fun g _ => (hCont_g g).intervalIntegrable _ _)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun r _ => (hCont_r g r).intervalIntegrable _ _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_finsetSum (fun qstar _ => (hCont_qs g r qstar).intervalIntegrable _ _)]
      refine Finset.sum_congr rfl fun qstar _ => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_finsetSum (fun χstar _ => hInt_chi g r qstar χstar)]
    -- Bound each (g, r) inner sum over qstar, χstar
    have hper_gr : ∀ g ∈ Finset.Ico 1 G₀, ∀ r ∈ Finset.Icc 1 (2 * R / g),
        (∑ qstar ∈ Finset.Icc 1 (2 * R / (g * r)),
          ((qstar : ℝ) / (qstar.totient : ℝ)) *
            ∑ χstar ∈ ShortAP.primitiveChars qstar,
              ∫ t in (-T')..T', ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2) ≤
        (2 * L) * (8 * Real.pi) * (Real.pi + 1) * ((D : ℝ) ^ 2 / (g : ℝ) ^ 2) *
          ( (1 / Vscale ^ 2) * (((2 * R : ℕ) : ℝ) ^ 2 * T' + (N_P : ℝ)) * (∑ p ∈ SP, ‖b p‖ ^ 2) +
            C_large * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1) ) := by
      intro g hg r hr
      have hg1 : 1 ≤ g := (Finset.mem_Ico.mp hg).1
      have hg_lt : g < G₀ := (Finset.mem_Ico.mp hg).2
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
      set Qstar := 2 * R / (g * r)
      by_cases hQs0 : Qstar = 0
      · rw [hQs0]
        have hemp : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
        rw [hemp, Finset.sum_empty]
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · positivity
      · have hQs1 : 1 ≤ Qstar := Nat.one_le_iff_ne_zero.mpr hQs0
        have hQs_le : Qstar ≤ 2 * R := Nat.div_le_self _ _
        -- Pull out qstar / φ(qstar) ≤ 2 * L
        have hpull_L : (∑ qstar ∈ Finset.Icc 1 Qstar, ((qstar : ℝ) / (qstar.totient : ℝ)) *
              ∑ χstar ∈ ShortAP.primitiveChars qstar,
                ∫ t in (-T')..T', ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2) ≤
            (2 * L) * ∑ qstar ∈ Finset.Icc 1 Qstar, ∑ χstar ∈ ShortAP.primitiveChars qstar,
              ∫ t in (-T')..T', ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun qstar hqstar => ?_
          have hq1 : 1 ≤ qstar := (Finset.mem_Icc.mp hqstar).1
          have hq_le : qstar ≤ 2 * R := (Finset.mem_Icc.mp hqstar).2.trans hQs_le
          have hlog_mono : (Nat.log 2 qstar : ℝ) ≤ (Nat.log 2 (2 * R) : ℝ) := by
            exact_mod_cast Nat.log_mono_right hq_le
          have hfac : (qstar : ℝ) / (qstar.totient : ℝ) ≤ 2 * L :=
            (hdiv_tot_log qstar hq1).trans (by linarith)
          exact mul_le_mul_of_nonneg_right hfac (Finset.sum_nonneg fun _ _ =>
            intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity)
        -- Split integrand by sq_mul_sq_le_small_add_large with V = ((D : ℝ) / (g : ℝ)) / Vscale
        set V : ℝ := ((D : ℝ) / (g : ℝ)) / Vscale
        have hV_pos : 0 < V := by dsimp [V]; positivity
        have hsplit : (∑ qstar ∈ Finset.Icc 1 Qstar, ∑ χstar ∈ ShortAP.primitiveChars qstar,
              ∫ t in (-T')..T', ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2) ≤
            V ^ 2 * (∑ qstar ∈ Finset.Icc 1 Qstar, ∑ χstar ∈ ShortAP.primitiveChars qstar,
              ∫ t in (-T')..T', ‖Psum qstar χstar t‖ ^ 2) +
            ((V ^ 38)⁻¹ * Pmax ^ 2) * (∑ qstar ∈ Finset.Icc 1 Qstar, ∑ χstar ∈ ShortAP.primitiveChars qstar,
              ∫ t in (-T')..T', ‖Dsum g r qstar χstar t‖ ^ 40) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun qstar _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun χstar _ => ?_
          have h1' : Continuous (fun t : ℝ => V ^ 2 * ‖Psum qstar χstar t‖ ^ 2) :=
            continuous_const.mul ((hPcont qstar χstar).norm.pow 2)
          have h2' : Continuous (fun t : ℝ => (V ^ 38)⁻¹ * Pmax ^ 2 * ‖Dsum g r qstar χstar t‖ ^ 40) :=
            continuous_const.mul ((hDcont g r qstar χstar).norm.pow 40)
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_add (h1'.intervalIntegrable _ _) (h2'.intervalIntegrable _ _)]
          refine intervalIntegral.integral_mono_on (by linarith)
            ((((hDcont g r qstar χstar).norm.pow 2).mul ((hPcont qstar χstar).norm.pow 2)).intervalIntegrable _ _)
            (((continuous_const.mul ((hPcont qstar χstar).norm.pow 2)).add
              (continuous_const.mul ((hDcont g r qstar χstar).norm.pow 40))).intervalIntegrable _ _)
            fun t _ => ?_
          have hpt := sq_mul_sq_le_small_add_large (norm_nonneg (Dsum g r qstar χstar t))
            (norm_nonneg (Psum qstar χstar t)) hV_pos (hP_bd qstar χstar t)
          linarith
        -- Bound the Psum mean square via ShortAP.hybrid_character_mean_square
        have hP_ms : (∑ qstar ∈ Finset.Icc 1 Qstar, ∑ χstar ∈ ShortAP.primitiveChars qstar,
              ∫ t in (-T')..T', ‖Psum qstar χstar t‖ ^ 2) ≤
            (8 * Real.pi) * (Real.pi + 1) * (((2 * R : ℕ) : ℝ) ^ 2 * T' + (N_P : ℝ)) * (∑ p ∈ SP, ‖b p‖ ^ 2) := by
          let b_ind : ℕ → ℂ := fun p => if p ∈ SP then b p else 0
          have hhyb := ShortAP.hybrid_character_mean_square N_P Qstar T' hQs1 hT'1 b_ind
          have hLHS_eq : ∀ qstar χstar t,
              Psum qstar χstar t = ∑ n ∈ Finset.Icc 1 N_P, b_ind n * χstar (n : ZMod qstar) / (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
            intro qstar χstar t
            dsimp [Psum, b_ind]
            rw [← Finset.sum_subset hSP (fun n _ hn => by simp [hn])]
            refine Finset.sum_congr rfl fun n hn => by simp [hn]
          have hRHS_eq : ∑ n ∈ Finset.Icc 1 N_P, ‖b_ind n‖ ^ 2 = ∑ p ∈ SP, ‖b p‖ ^ 2 := by
            dsimp [b_ind]
            rw [← Finset.sum_subset hSP (fun n _ hn => by simp [hn])]
            refine Finset.sum_congr rfl fun n hn => by simp [hn]
          simp_rw [hLHS_eq]; rw [hRHS_eq] at hhyb
          refine hhyb.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          have hQleR : (Qstar : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by exact_mod_cast hQs_le
          have hQsq : (Qstar : ℝ) ^ 2 ≤ ((2 * R : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQleR 2
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hQsq hT'pos.le) le_rfl) (by positivity)
        -- Bound the Dsum 40th moment via hpow20
        have hD_ms : ((V ^ 38)⁻¹ * Pmax ^ 2) * (∑ qstar ∈ Finset.Icc 1 Qstar, ∑ χstar ∈ ShortAP.primitiveChars qstar,
              ∫ t in (-T')..T', ‖Dsum g r qstar χstar t‖ ^ 40) ≤
            (8 * Real.pi) * (Real.pi + 1) * ((D : ℝ) ^ 2 / (g : ℝ) ^ 2) *
              (C_large * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1)) := by
          set S_d1 := ((SD.filter (fun d => g ∣ d)).image (· / g)).filter (fun d₁ => d₁.Coprime r)
          set Dmax := 2 * D / g
          by_cases hDmax0 : Dmax = 0
          · -- Then S_d1 is empty so Dsum = 0
            have hSemp : S_d1 = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro d₁ hd₁
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hd₁).1
              obtain ⟨hdSD, hgdvd⟩ := Finset.mem_filter.mp hd
              have hd_pos : 0 < d := by linarith [(hSD d hdSD).1]
              have hd_le : d ≤ 2 * D := (hSD d hdSD).2
              have h1 : 1 ≤ d / g := Nat.div_pos (Nat.le_of_dvd hd_pos hgdvd) (by omega)
              have h2 : d / g ≤ Dmax := Nat.div_le_div_right hd_le
              omega
            have hzero : ∀ qstar χstar t, ‖Dsum g r qstar χstar t‖ ^ 40 = 0 := fun qstar χstar t => by
              change ‖∑ d₁ ∈ S_d1, _‖ ^ 40 = 0
              rw [hSemp, Finset.sum_empty, norm_zero, zero_pow (by norm_num)]
            simp_rw [hzero, intervalIntegral.integral_zero, Finset.sum_const_zero, mul_zero]
            positivity
          · have hDmax1 : 1 ≤ Dmax := Nat.one_le_iff_ne_zero.mpr hDmax0
            have hSsub : S_d1 ⊆ Finset.Icc 1 Dmax := by
              intro d₁ hd₁
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hd₁).1
              obtain ⟨hdSD, hgdvd⟩ := Finset.mem_filter.mp hd
              have hd_pos : 0 < d := by linarith [(hSD d hdSD).1]
              exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd_pos hgdvd) (by omega),
                Nat.div_le_div_right (hSD d hdSD).2⟩
            have ha_bd : ∀ d₁ ∈ S_d1, ‖c (g * d₁)‖ ≤ Cc := by
              intro d₁ hd₁
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hd₁).1
              obtain ⟨hdSD, hgdvd⟩ := Finset.mem_filter.mp hd
              rw [Nat.mul_div_cancel' hgdvd]
              exact hc d hdSD
            have hp20 := hpow20 Qstar hQs1 T' hT'1 Dmax hDmax1 S_d1 hSsub (fun d₁ => c (g * d₁)) ha_bd
            have hDmax_le : (Dmax : ℝ) ≤ 2 * ((D : ℝ) / (g : ℝ)) := by
              dsimp [Dmax]
              calc ((2 * D / g : ℕ) : ℝ) ≤ ((2 * D : ℕ) : ℝ) / (g : ℝ) := Nat.cast_div_le
                _ = 2 * ((D : ℝ) / (g : ℝ)) := by push_cast; ring
            have hDmax_le2D : Dmax ≤ 2 * D := Nat.div_le_self _ _
            have hK_mono : Cdiv * (((Dmax ^ 20 : ℕ) : ℝ) ^ ε) ≤ K_div := by
              dsimp [K_div]
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hε.le) hCdiv.le
              exact_mod_cast Nat.pow_le_pow_left hDmax_le2D 20
            have hQleR : (Qstar : ℝ) ^ 2 ≤ ((2 * R : ℕ) : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hQs_le) 2
            have hD1_ge : (D : ℝ) / (G₀ : ℝ) ≤ (D : ℝ) / (g : ℝ) :=
              div_le_div_of_nonneg_left hD_pos.le hg_pos (by exact_mod_cast hg_lt.le)
            have hD1_pow20 : ((D : ℝ) / (G₀ : ℝ)) ^ 20 ≤ ((D : ℝ) / (g : ℝ)) ^ 20 :=
              pow_le_pow_left₀ (by positivity) hD1_ge 20
            -- Bound (V^38)⁻¹ * ((Q*^2 T' + Dmax^20) * Dmax^20)
            have hDmax20_le : ((Dmax ^ 20 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 20 * ((D : ℝ) / (g : ℝ)) ^ 20 := by
              rw [Nat.cast_pow, ← mul_pow]
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) hDmax_le 20
            have hV38 : (V ^ 38)⁻¹ = Vscale ^ 38 / ((D : ℝ) / (g : ℝ)) ^ 38 := by
              dsimp [V]; rw [div_pow, inv_div]
            have hmain_alg : (V ^ 38)⁻¹ * (((Qstar : ℝ) ^ 2 * T' + ((Dmax ^ 20 : ℕ) : ℝ)) * ((Dmax ^ 20 : ℕ) : ℝ)) ≤
                Vscale ^ 38 * (2 : ℝ) ^ 40 * ((D : ℝ) ^ 2 / (g : ℝ) ^ 2) *
                  ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1) := by
              set u := (D : ℝ) / (g : ℝ)
              have hu_pos : 0 < u := by dsimp [u]; positivity
              have h1 : ((Qstar : ℝ) ^ 2 * T' + ((Dmax ^ 20 : ℕ) : ℝ)) * ((Dmax ^ 20 : ℕ) : ℝ) ≤
                  (((2 * R : ℕ) : ℝ) ^ 2 * T' + (2 : ℝ) ^ 20 * u ^ 20) * ((2 : ℝ) ^ 20 * u ^ 20) := by
                refine mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hQleR hT'pos.le) hDmax20_le)
                  hDmax20_le (Nat.cast_nonneg _) (by positivity)
              have h2 : (V ^ 38)⁻¹ * ((((2 * R : ℕ) : ℝ) ^ 2 * T' + (2 : ℝ) ^ 20 * u ^ 20) * ((2 : ℝ) ^ 20 * u ^ 20)) =
                  Vscale ^ 38 * (2 : ℝ) ^ 20 * u ^ 2 * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / u ^ 20 + (2 : ℝ) ^ 20) := by
                rw [hV38]
                field_simp [hu_pos.ne']
              have h3 : (((2 * R : ℕ) : ℝ) ^ 2 * T') / u ^ 20 + (2 : ℝ) ^ 20 ≤
                  (2 : ℝ) ^ 20 * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1) := by
                have hdiv_le : (((2 * R : ℕ) : ℝ) ^ 2 * T') / u ^ 20 ≤
                    (((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hD1_pow20
                have h220 : (1 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
                have hmul_le : (((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) ≤
                    (2 : ℝ) ^ 20 * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20)) :=
                  le_mul_of_one_le_left (by positivity) h220
                linarith
              have hu_sq : u ^ 2 = (D : ℝ) ^ 2 / (g : ℝ) ^ 2 := by dsimp [u]; rw [div_pow]
              calc (V ^ 38)⁻¹ * (((Qstar : ℝ) ^ 2 * T' + ((Dmax ^ 20 : ℕ) : ℝ)) * ((Dmax ^ 20 : ℕ) : ℝ))
                  ≤ (V ^ 38)⁻¹ * ((((2 * R : ℕ) : ℝ) ^ 2 * T' + (2 : ℝ) ^ 20 * u ^ 20) * ((2 : ℝ) ^ 20 * u ^ 20)) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = Vscale ^ 38 * (2 : ℝ) ^ 20 * u ^ 2 * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / u ^ 20 + (2 : ℝ) ^ 20) := h2
                _ ≤ Vscale ^ 38 * (2 : ℝ) ^ 20 * u ^ 2 *
                      ((2 : ℝ) ^ 20 * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1)) :=
                    mul_le_mul_of_nonneg_left h3 (by positivity)
                _ = Vscale ^ 38 * (2 : ℝ) ^ 40 * ((D : ℝ) ^ 2 / (g : ℝ) ^ 2) *
                      ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1) := by rw [hu_sq]; ring
            have hK38 : (Cdiv * (((Dmax ^ 20 : ℕ) : ℝ) ^ ε)) ^ 38 ≤ K_div ^ 38 :=
              pow_le_pow_left₀ (by positivity) hK_mono 38
            calc ((V ^ 38)⁻¹ * Pmax ^ 2) * _
                ≤ ((V ^ 38)⁻¹ * Pmax ^ 2) *
                    ((8 * Real.pi) * (Real.pi + 1) * ((Qstar : ℝ) ^ 2 * T' + ((Dmax ^ 20 : ℕ) : ℝ)) *
                      ((Dmax ^ 20 : ℕ) : ℝ) * Cc ^ 40 * (Cdiv * (((Dmax ^ 20 : ℕ) : ℝ)) ^ ε) ^ 38) :=
                  mul_le_mul_of_nonneg_left hp20 (by positivity)
              _ = ((8 * Real.pi) * (Real.pi + 1) * Pmax ^ 2 * Cc ^ 40) *
                    ((V ^ 38)⁻¹ * (((Qstar : ℝ) ^ 2 * T' + ((Dmax ^ 20 : ℕ) : ℝ)) * ((Dmax ^ 20 : ℕ) : ℝ))) *
                    (Cdiv * (((Dmax ^ 20 : ℕ) : ℝ)) ^ ε) ^ 38 := by ring
              _ ≤ ((8 * Real.pi) * (Real.pi + 1) * Pmax ^ 2 * Cc ^ 40) *
                    (Vscale ^ 38 * (2 : ℝ) ^ 40 * ((D : ℝ) ^ 2 / (g : ℝ) ^ 2) *
                      ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1)) *
                    K_div ^ 38 := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hmain_alg (by positivity)) hK38
                    (by positivity) (by positivity)
              _ = (8 * Real.pi) * (Real.pi + 1) * ((D : ℝ) ^ 2 / (g : ℝ) ^ 2) *
                    (C_large * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1)) := by
                  dsimp [C_large]; ring
        have hV_sq : V ^ 2 = ((D : ℝ) ^ 2 / (g : ℝ) ^ 2) * (1 / Vscale ^ 2) := by
          dsimp [V]; rw [div_pow, div_pow]; ring
        calc _ ≤ (2 * L) * (V ^ 2 * (∑ qstar ∈ Finset.Icc 1 Qstar, ∑ χstar ∈ ShortAP.primitiveChars qstar,
                  ∫ t in (-T')..T', ‖Psum qstar χstar t‖ ^ 2) +
                ((V ^ 38)⁻¹ * Pmax ^ 2) * (∑ qstar ∈ Finset.Icc 1 Qstar, ∑ χstar ∈ ShortAP.primitiveChars qstar,
                  ∫ t in (-T')..T', ‖Dsum g r qstar χstar t‖ ^ 40)) :=
              hpull_L.trans (mul_le_mul_of_nonneg_left hsplit (by positivity))
          _ ≤ (2 * L) * (V ^ 2 * ((8 * Real.pi) * (Real.pi + 1) * (((2 * R : ℕ) : ℝ) ^ 2 * T' + (N_P : ℝ)) *
                  (∑ p ∈ SP, ‖b p‖ ^ 2)) +
                (8 * Real.pi) * (Real.pi + 1) * ((D : ℝ) ^ 2 / (g : ℝ) ^ 2) *
                  (C_large * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1))) :=
              mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hP_ms (sq_nonneg _)) hD_ms)
                (by positivity)
          _ = _ := by rw [hV_sq]; ring
    -- Sum hper_gr over g ∈ Ico 1 G₀, r ∈ Icc 1 (2*R/g) and bound the (g, r) weights by (2*L)^6
    set M_inner : ℝ := (2 * L) * (8 * Real.pi) * (Real.pi + 1) * (D : ℝ) ^ 2 *
      ( (1 / Vscale ^ 2) * (((2 * R : ℕ) : ℝ) ^ 2 * T' + (N_P : ℝ)) * (∑ p ∈ SP, ‖b p‖ ^ 2) +
        C_large * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1) )
    have hM_nn : 0 ≤ M_inner := by
      dsimp [M_inner]
      refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · positivity
    have hsum_gr : (∑ g ∈ Finset.Ico 1 G₀, ∑ r ∈ Finset.Icc 1 (2 * R / g),
          (((g.divisors.card : ℝ) * (g : ℝ) * (r.divisors.card : ℝ)) / (r.totient : ℝ)) *
            ∑ qstar ∈ Finset.Icc 1 (2 * R / (g * r)),
              ((qstar : ℝ) / (qstar.totient : ℝ)) *
                ∑ χstar ∈ ShortAP.primitiveChars qstar,
                  ∫ t in (-T')..T', ‖Dsum g r qstar χstar t‖ ^ 2 * ‖Psum qstar χstar t‖ ^ 2) ≤
        ((2 * L) ^ 2 * (2 * L) ^ 4) * M_inner := by
      have hS1 : ∑ g ∈ Finset.Icc 1 (2 * R), (g.divisors.card : ℝ) / (g : ℝ) ≤ (2 * L) ^ 2 :=
        hsum_tau.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hL_harm 2)
      have hS2 : ∑ r ∈ Finset.Icc 1 (2 * R), ((r.divisors.card : ℝ) ^ 2) / (r : ℝ) ≤ (2 * L) ^ 4 :=
        hsum_tau_sq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hL_harm 4)
      refine sum_gr_weight_bound R G₀ hM_nn hdiv_tot_tau hS1 hS2 _ fun g hg r hr => ?_
      refine (hper_gr g hg r hr).trans_eq ?_
      set X : ℝ := (1 / Vscale ^ 2) * (((2 * R : ℕ) : ℝ) ^ 2 * T' + (N_P : ℝ)) * (∑ p ∈ SP, ‖b p‖ ^ 2) +
        C_large * ((((2 * R : ℕ) : ℝ) ^ 2 * T') / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 1)
      change (2 * L) * (8 * Real.pi) * (Real.pi + 1) * ((D : ℝ) ^ 2 / (g : ℝ) ^ 2) * X =
        ((2 * L) * (8 * Real.pi) * (Real.pi + 1) * (D : ℝ) ^ 2 * X) / (g : ℝ) ^ 2
      ring
    refine (h1.trans hsum_gr).trans_eq ?_
    dsimp [A, B, C₀, M_inner]
    ring
  refine (hdyadic hFcont hFnn hA_nn hB_nn hbd).trans_eq ?_
  dsimp [A, B, C₀]
  ring

end
end F2Ae58Part6

-- === part7a_steps0123.lean ===
open scoped BigOperators ArithmeticFunction.Moebius Classical
open Finset MeasureTheory Complex

namespace F2Ae58Assembly
open F2Ae58Common

noncomputable section

lemma ae_x1_eq_Ex (k : ℤ) (t : ℝ) : ae_x1 k t = Ex ((k : ℝ) * t) := by
  dsimp [ae_x1, Ex, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex]
  congr 1; push_cast; ring

lemma norm_ae_x1 (k : ℤ) (t : ℝ) : ‖ae_x1 k t‖ = 1 := by
  rw [ae_x1_eq_Ex, Conjectures.Goldbach.AnalyticLargeSieve_aux.norm_Ex]

lemma continuous_ae_x7 (n p : ℕ) : Continuous (ae_x7 n p) := by
  unfold ae_x7 ae_x1; fun_prop

lemma continuous_ae_x10 (n : ℕ) (S : Finset (ℕ × ℕ)) : Continuous (ae_x10 n S) := by
  unfold ae_x10
  refine Continuous.mul (continuous_finset_sum _ fun z _ =>
    (continuous_ae_x7 n z.1).mul (continuous_ae_x7 n z.2)) ?_
  unfold ae_x1; fun_prop

lemma measurableSet_wideArcs (n : ℕ) : MeasurableSet (Set.Icc (0 : ℝ) 1 ∩ ae_x11 n) :=
  measurableSet_Icc.inter (Conjectures.Goldbach.FrontierType2B1B1WidearcsMeasurable n)

/-- Step 0: Reduce the difference of wide-arc integrals to `∫ |∑_{z ∈ ae_x9 n} x7 z.1 * x7 z.2|`. -/
theorem step0_diff_le (n : ℕ) :
    ‖(∫ α in Set.Icc (0 : ℝ) 1 ∩ ae_x11 n, ae_x10 n (ae_x8 n \ ae_x9 n) α) -
      ∫ α in Set.Icc (0 : ℝ) 1 ∩ ae_x11 n, ae_x10 n (ae_x8 n) α‖ ≤
    ∫ α in Set.Icc (0 : ℝ) 1 ∩ ae_x11 n, ‖∑ z ∈ ae_x9 n, ae_x7 n z.1 α * ae_x7 n z.2 α‖ := by
  have hfin : volume (Set.Icc (0 : ℝ) 1 ∩ ae_x11 n) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top
  have hint1 : IntegrableOn (ae_x10 n (ae_x8 n \ ae_x9 n)) (Set.Icc (0 : ℝ) 1 ∩ ae_x11 n) :=
    (continuous_ae_x10 n _).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.inter_subset_left
  have hint2 : IntegrableOn (ae_x10 n (ae_x8 n)) (Set.Icc (0 : ℝ) 1 ∩ ae_x11 n) :=
    (continuous_ae_x10 n _).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.inter_subset_left
  rw [← integral_sub hint1 hint2]
  have hsub : ae_x9 n ⊆ ae_x8 n := Finset.filter_subset _ _
  have hdiff : ∀ α : ℝ, ae_x10 n (ae_x8 n \ ae_x9 n) α - ae_x10 n (ae_x8 n) α =
      -(∑ z ∈ ae_x9 n, ae_x7 n z.1 α * ae_x7 n z.2 α) * ae_x1 (-(↑n : ℤ)) α := by
    intro α
    dsimp [ae_x10]
    have hs := Finset.sum_sdiff hsub (f := fun z : ℕ × ℕ => ae_x7 n z.1 α * ae_x7 n z.2 α)
    linear_combination hs * ae_x1 (-(↑n : ℤ)) α
  simp_rw [hdiff]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun (measurableSet_wideArcs n) fun α _ => ?_
  rw [norm_mul, norm_neg, norm_ae_x1, mul_one]

private lemma step1_blocks_decomp (n : ℕ) (hH : 1 ≤ ae_x5 n) (α : ℝ) :
    let H := ae_x5 n
    let J := Finset.range (n / H + 1)
    let S : ℕ → ℝ → ℝ → ℂ := fun j θ α => ∑ p ∈ blockI n j, Ex ((p : ℝ) * θ) * ae_x7 n p α
    let D_H : ℝ → ℂ := fun θ => ∑ h ∈ Finset.range (H + 1), Ex (-((h : ℝ) * θ))
    (∑ z ∈ ae_x9 n, ae_x7 n z.1 α * ae_x7 n z.2 α) =
      (∑ j ∈ J, (S j 0 α) ^ 2) +
      2 * ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            D_H θ * ∑ j ∈ J, S j (-θ) α * S (j + 1) θ α := by
  set H := ae_x5 n
  set J := Finset.range (n / H + 1)
  let S : ℕ → ℝ → ℝ → ℂ := fun j θ α => ∑ p ∈ blockI n j, Ex ((p : ℝ) * θ) * ae_x7 n p α
  let D_H : ℝ → ℂ := fun θ => ∑ h ∈ Finset.range (H + 1), Ex (-((h : ℝ) * θ))
  -- First partition ae_x4 n by block index b(p) = (p - 1) / H ∈ J
  let blk : ℕ → ℕ := fun p => (p - 1) / H
  have hblk_mem : ∀ p ∈ ae_x4 n, blk p ∈ J ∧ p ∈ blockI n (blk p) := by
    intro p hp
    have hp_lt : p < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2.2
    have hp1 : 1 ≤ p := hp_pr.one_le
    have hdiv_le : (p - 1) / H ≤ n / H := Nat.div_le_div_right (by omega)
    have hmul_le : blk p * H ≤ p - 1 := by
      dsimp [blk]; rw [mul_comm]; exact Nat.mul_div_le (p - 1) H
    have hlt_mul : p - 1 < (blk p + 1) * H := by
      dsimp [blk]
      have h1 := Nat.div_add_mod (p - 1) H
      have h2 := Nat.mod_lt (p - 1) (by omega : 0 < H)
      rw [add_mul, one_mul, mul_comm ((p - 1) / H) H]; omega
    dsimp [J, blockI, blk] at hmul_le hlt_mul ⊢
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hp, by change ((p - 1) / H) * H < p; omega, by change p ≤ ((p - 1) / H + 1) * H; omega⟩⟩
  have hblk_unique : ∀ p j, p ∈ blockI n j → blk p = j := by
    intro p j hp
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
    dsimp [blk]
    change j * H < p at h1; change p ≤ (j + 1) * H at h2
    have hge : j * H ≤ p - 1 := by omega
    have hlt : p - 1 < (j + 1) * H := by omega
    have hHpos : 0 < H := by omega
    have hlo : j ≤ (p - 1) / H := (Nat.le_div_iff_mul_le hHpos).mpr hge
    have hhi : (p - 1) / H < j + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
    omega
  -- Partition ae_x9 n into 3 disjoint pieces: blk z.1 = blk z.2, blk z.2 = blk z.1 + 1, blk z.1 = blk z.2 + 1
  have htri : ∀ z ∈ ae_x9 n,
      blk z.1 = blk z.2 ∨ blk z.2 = blk z.1 + 1 ∨ blk z.1 = blk z.2 + 1 := by
    intro z hz
    obtain ⟨hz8, habs⟩ := Finset.mem_filter.mp hz
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hz8
    have h1 : blk z.1 * H < z.1 ∧ z.1 ≤ (blk z.1 + 1) * H := (Finset.mem_filter.mp (hblk_mem z.1 hp1).2).2
    have h2 : blk z.2 * H < z.2 ∧ z.2 ≤ (blk z.2 + 1) * H := (Finset.mem_filter.mp (hblk_mem z.2 hp2).2).2
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    have hle1 : z.1 ≤ z.2 + H := by change -((H : ℕ) : ℤ) ≤ _ at hl; change _ ≤ ((H : ℕ) : ℤ) at hu; omega
    have hle2 : z.2 ≤ z.1 + H := by change -((H : ℕ) : ℤ) ≤ _ at hl; change _ ≤ ((H : ℕ) : ℤ) at hu; omega
    by_cases hlt1 : blk z.1 + 2 ≤ blk z.2
    · exfalso
      have hstep : (blk z.1 + 2) * H ≤ blk z.2 * H := Nat.mul_le_mul_right H hlt1
      rw [add_mul] at hstep
      have h1u : z.1 ≤ blk z.1 * H + H := by have := h1.2; rw [add_mul, one_mul] at this; exact this
      omega
    · by_cases hlt2 : blk z.2 + 2 ≤ blk z.1
      · exfalso
        have hstep : (blk z.2 + 2) * H ≤ blk z.1 * H := Nat.mul_le_mul_right H hlt2
        rw [add_mul] at hstep
        have h2u : z.2 ≤ blk z.2 * H + H := by have := h2.2; rw [add_mul, one_mul] at this; exact this
        omega
      · omega
  let A0 := (ae_x9 n).filter (fun z => blk z.1 = blk z.2)
  let A1 := (ae_x9 n).filter (fun z => blk z.2 = blk z.1 + 1)
  let A2 := (ae_x9 n).filter (fun z => blk z.1 = blk z.2 + 1)
  have hpart_x9 : ae_x9 n = A0 ∪ (A1 ∪ A2) := by
    ext z; simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz; rcases htri z hz with h | h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr (Or.inl ⟨hz, h⟩)
      · exact Or.inr (Or.inr ⟨hz, h⟩)
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_filter]; intro z _ h1 h2; omega
  have hdisj0 : Disjoint A0 (A1 ∪ A2) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_filter.mpr fun z _ h0 h1 => by omega,
           Finset.disjoint_filter.mpr fun z _ h0 h2 => by omega⟩
  have hsum_split : ∑ z ∈ ae_x9 n, ae_x7 n z.1 α * ae_x7 n z.2 α =
      (∑ z ∈ A0, ae_x7 n z.1 α * ae_x7 n z.2 α) +
      (∑ z ∈ A1, ae_x7 n z.1 α * ae_x7 n z.2 α) +
      (∑ z ∈ A2, ae_x7 n z.1 α * ae_x7 n z.2 α) := by
    rw [hpart_x9, Finset.sum_union hdisj0, Finset.sum_union hdisj12]; ring
  -- A2 sum = A1 sum by swapping (p1, p2)
  have hA2_eq : ∑ z ∈ A2, ae_x7 n z.1 α * ae_x7 n z.2 α =
      ∑ z ∈ A1, ae_x7 n z.1 α * ae_x7 n z.2 α := by
    refine Finset.sum_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz9, hblk⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz8, habs⟩ := Finset.mem_filter.mp hz9
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hz8
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, ?_⟩, hblk⟩
      rwa [abs_sub_comm]
    · intro z1 _ z2 _ hEq; cases z1; cases z2; simp_all
    · intro z hz
      obtain ⟨hz9, hblk⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz8, habs⟩ := Finset.mem_filter.mp hz9
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hz8
      refine ⟨(z.2, z.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, ?_⟩, hblk⟩, rfl⟩
      rwa [abs_sub_comm]
    · intro z _; ring
  -- A0 sum = ∑ j ∈ J, (S j 0 α)^2
  have hA0_eq : ∑ z ∈ A0, ae_x7 n z.1 α * ae_x7 n z.2 α = ∑ j ∈ J, (S j 0 α) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := A0) (g := fun z : ℕ × ℕ => blk z.1) (t := J) (fun z hz =>
      (hblk_mem z.1 (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1).1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfib : A0.filter (fun z => blk z.1 = j) = (blockI n j) ×ˢ (blockI n j) := by
      ext ⟨p1, p2⟩
      simp only [A0, ae_x9, ae_x8, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨⟨hp1, hp2⟩, _⟩, hbeq⟩, hbj⟩
        exact ⟨hbj ▸ (hblk_mem p1 hp1).2, (hbj ▸ hbeq.symm) ▸ (hblk_mem p2 hp2).2⟩
      · rintro ⟨hp1, hp2⟩
        have hb1 := hblk_unique p1 j hp1
        have hb2 := hblk_unique p2 j hp2
        obtain ⟨hp1', h1l, h1u⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2', h2l, h2u⟩ := Finset.mem_filter.mp hp2
        rw [add_mul, one_mul] at h1u h2u
        refine ⟨⟨⟨⟨hp1', hp2'⟩, ?_⟩, hb1.trans hb2.symm⟩, hb1⟩
        rw [abs_le]; constructor <;> omega
    rw [hfib, Finset.sum_product, sq, Finset.sum_mul]
    dsimp [S]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    simp [Ex, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex]
  -- A1 sum = ∫_{-1/2}^{1/2} D_H θ * ∑ j ∈ J, S j (-θ) α * S (j + 1) θ α
  have hA1_eq : ∑ z ∈ A1, ae_x7 n z.1 α * ae_x7 n z.2 α =
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), D_H θ * ∑ j ∈ J, S j (-θ) α * S (j + 1) θ α := by
    -- First prove Dirichlet kernel orthogonality: for 0 < k, ∫_{-1/2}^{1/2} D_H θ * Ex (k * θ) = if k ≤ H then 1 else 0
    have horth : ∀ k : ℕ, ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), D_H θ * Ex ((k : ℝ) * θ) =
        if k ≤ H then (1 : ℂ) else 0 := by
      intro k
      have hrew : ∀ θ : ℝ, D_H θ * Ex ((k : ℝ) * θ) =
          ∑ h ∈ Finset.range (H + 1), Ex ((((k : ℤ) - (h : ℤ) : ℤ) : ℝ) * θ) := by
        intro θ
        dsimp [D_H]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex_add]; congr 1; push_cast; ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_finsetSum (fun h _ => (by
        dsimp [Ex, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex]; fun_prop : Continuous _).intervalIntegrable _ _)]
      have hterm : ∀ h ∈ Finset.range (H + 1),
          ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Ex ((((k : ℤ) - (h : ℤ) : ℤ) : ℝ) * θ) =
            if k = h then (1 : ℂ) else 0 := by
        intro h _
        have ho := Conjectures.Goldbach.AnalyticLargeSieve_aux.orth ((k : ℤ) - (h : ℤ)) (-1 / 2 : ℝ)
        rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at ho
        rw [ho]
        have hiff : ((k : ℤ) - (h : ℤ) = 0) ↔ k = h := by omega
        simp [hiff]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk : k ≤ H
      · rw [if_pos hk, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
      · rw [if_neg hk, Finset.sum_ite_eq, if_neg (by simp; omega)]
    -- Expand the integral on the RHS
    have hexp : ∀ θ : ℝ, D_H θ * ∑ j ∈ J, S j (-θ) α * S (j + 1) θ α =
        ∑ j ∈ J, ∑ p1 ∈ blockI n j, ∑ p2 ∈ blockI n (j + 1),
          (ae_x7 n p1 α * ae_x7 n p2 α) * (D_H θ * Ex (((p2 - p1 : ℕ) : ℝ) * θ)) := by
      intro θ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmulS : S j (-θ) α * S (j + 1) θ α =
          ∑ p1 ∈ blockI n j, ∑ p2 ∈ blockI n (j + 1),
            (Ex ((p1 : ℝ) * -θ) * ae_x7 n p1 α) * (Ex ((p2 : ℝ) * θ) * ae_x7 n p2 α) := by
        dsimp [S]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p1 _ => Finset.mul_sum ..
      rw [hmulS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p1 hp1 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p2 hp2 => ?_
      have h1 := (Finset.mem_filter.mp hp1).2.2
      have h2 := (Finset.mem_filter.mp hp2).2.1
      have hlt : p1 ≤ p2 := by omega
      have hmul : Ex ((p1 : ℝ) * -θ) * Ex ((p2 : ℝ) * θ) = Ex (((p2 - p1 : ℕ) : ℝ) * θ) := by
        rw [← Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex_add]; congr 1
        rw [Nat.cast_sub hlt]; ring
      calc D_H θ * (Ex ((p1 : ℝ) * -θ) * ae_x7 n p1 α * (Ex ((p2 : ℝ) * θ) * ae_x7 n p2 α))
          = (ae_x7 n p1 α * ae_x7 n p2 α) * (D_H θ * (Ex ((p1 : ℝ) * -θ) * Ex ((p2 : ℝ) * θ))) := by ring
        _ = (ae_x7 n p1 α * ae_x7 n p2 α) * (D_H θ * Ex (((p2 - p1 : ℕ) : ℝ) * θ)) := by rw [hmul]
    simp_rw [hexp]
    have hDH_cont : Continuous D_H :=
      continuous_finset_sum _ fun h _ => by unfold Ex Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex; fun_prop
    have hterm_cont : ∀ p1 p2 : ℕ, Continuous (fun θ : ℝ =>
        (ae_x7 n p1 α * ae_x7 n p2 α) * (D_H θ * Ex (((p2 - p1 : ℕ) : ℝ) * θ))) := fun p1 p2 =>
      continuous_const.mul (hDH_cont.mul (by unfold Ex Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex; fun_prop))
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuous_finset_sum _ fun p1 _ => continuous_finset_sum _ fun p2 _ =>
        hterm_cont p1 p2).intervalIntegrable _ _)]
    have hRHS_simp : (∑ j ∈ J, ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ∑ p1 ∈ blockI n j, ∑ p2 ∈ blockI n (j + 1),
            (ae_x7 n p1 α * ae_x7 n p2 α) * (D_H θ * Ex (((p2 - p1 : ℕ) : ℝ) * θ))) =
        ∑ j ∈ J, ∑ z ∈ ((blockI n j) ×ˢ (blockI n (j + 1))).filter (fun z => z.2 - z.1 ≤ H),
          ae_x7 n z.1 α * ae_x7 n z.2 α := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun p1 _ =>
        (continuous_finset_sum _ fun p2 _ => hterm_cont p1 p2).intervalIntegrable _ _)]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun p2 _ => (hterm_cont p1 p2).intervalIntegrable _ _)]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [intervalIntegral.integral_const_mul, horth (p2 - p1)]
      split_ifs <;> ring
    rw [hRHS_simp]
    -- Identify A1 with fiberwise union over j ∈ J
    rw [← Finset.sum_fiberwise_of_maps_to (s := A1) (g := fun z : ℕ × ℕ => blk z.1) (t := J) (fun z hz =>
      (hblk_mem z.1 (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1).1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ext ⟨p1, p2⟩
    simp only [A1, ae_x9, ae_x8, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨⟨hp1, hp2⟩, habs⟩, hbeq⟩, hbj⟩
      have h1 := hbj ▸ (hblk_mem p1 hp1).2
      have h2 := hbj ▸ hbeq ▸ (hblk_mem p2 hp2).2
      have hlt : p1 < p2 := by
        have := (Finset.mem_filter.mp h1).2.2
        have := (Finset.mem_filter.mp h2).2.1
        omega
      obtain ⟨hl, hu⟩ := abs_le.mp habs
      exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro ⟨⟨hp1, hp2⟩, hdiff⟩
      have hb1 := hblk_unique p1 j hp1
      have hb2 := hblk_unique p2 (j + 1) hp2
      obtain ⟨hp1', _, h1u⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hp2', h2l, _⟩ := Finset.mem_filter.mp hp2
      refine ⟨⟨⟨⟨hp1', hp2'⟩, ?_⟩, hb2.trans (by rw [hb1])⟩, hb1⟩
      rw [abs_le]; constructor <;> omega
  rw [hsum_split, hA0_eq, hA2_eq, hA1_eq]; ring

set_option maxHeartbeats 800000 in
/-- Step 1: Partition `ae_x9 n` into diagonal and adjacent prime blocks and separate via
the one-sided Dirichlet kernel `D_H(θ)`. -/
theorem step1_blocks_dirichlet (n : ℕ) (hH : 1 ≤ ae_x5 n) {B : ℝ} (hB : 0 ≤ B)
    (hD_L1 : ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ‖∑ h ∈ Finset.range (ae_x5 n + 1),
        Complex.exp (-((2 * Real.pi * (h : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      1 + Real.log ((ae_x5 n : ℝ) + 1))
    (hunif : ∀ θ : ℝ,
      ∫ α in Set.Icc (0 : ℝ) 1 ∩ ae_x11 n,
        ∑ j ∈ Finset.range (n / ae_x5 n + 1),
          ‖∑ p ∈ blockI n j, Ex ((p : ℝ) * θ) * ae_x7 n p α‖ ^ 2 ≤ B) :
    ∫ α in Set.Icc (0 : ℝ) 1 ∩ ae_x11 n, ‖∑ z ∈ ae_x9 n, ae_x7 n z.1 α * ae_x7 n z.2 α‖ ≤
      (3 + 2 * Real.log ((ae_x5 n : ℝ) + 1)) * B := by
  set H := ae_x5 n
  set J := Finset.range (n / H + 1)
  set W := Set.Icc (0 : ℝ) 1 ∩ ae_x11 n
  have hW_meas : MeasurableSet W := measurableSet_wideArcs n
  let S : ℕ → ℝ → ℝ → ℂ := fun j θ α => ∑ p ∈ blockI n j, Ex ((p : ℝ) * θ) * ae_x7 n p α
  let D_H : ℝ → ℂ := fun θ => ∑ h ∈ Finset.range (H + 1), Ex (-((h : ℝ) * θ))
  have hcont_Ex : Continuous Ex := by
    unfold Ex Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hdecomp : ∀ α : ℝ,
      (∑ z ∈ ae_x9 n, ae_x7 n z.1 α * ae_x7 n z.2 α) =
      (∑ j ∈ J, (S j 0 α) ^ 2) +
      2 * ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            D_H θ * ∑ j ∈ J, S j (-θ) α * S (j + 1) θ α :=
    fun α => step1_blocks_decomp n hH α
  -- Now take norm and integrate over α ∈ W
  have hcont_S : ∀ j θ, Continuous (S j θ) := fun j θ =>
    continuous_finset_sum _ fun p _ => continuous_const.mul (continuous_ae_x7 n p)
  have hcont_DH : Continuous D_H :=
    continuous_finset_sum _ fun h _ => hcont_Ex.comp (continuous_const.mul continuous_id).neg
  have hS2_pair : ∀ j, Continuous (fun p : ℝ × ℝ => S j (-p.2) p.1) := fun j =>
    continuous_finset_sum _ fun q _ =>
      (hcont_Ex.comp (continuous_const.mul continuous_snd.neg)).mul
        ((continuous_ae_x7 n q).comp continuous_fst)
  have hS3_pair : ∀ j, Continuous (fun p : ℝ × ℝ => S (j + 1) p.2 p.1) := fun j =>
    continuous_finset_sum _ fun q _ =>
      (hcont_Ex.comp (continuous_const.mul continuous_snd)).mul
        ((continuous_ae_x7 n q).comp continuous_fst)
  have hcont_pair : Continuous (fun p : ℝ × ℝ => D_H p.2 * ∑ j ∈ J, S j (-p.2) p.1 * S (j + 1) p.2 p.1) :=
    (hcont_DH.comp continuous_snd).mul (continuous_finset_sum J fun j _ => (hS2_pair j).mul (hS3_pair j))
  -- Pointwise norm bound
  have hpt_norm : ∀ α : ℝ,
      ‖∑ z ∈ ae_x9 n, ae_x7 n z.1 α * ae_x7 n z.2 α‖ ≤
      (∑ j ∈ J, ‖S j 0 α‖ ^ 2) +
      2 * ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            ‖D_H θ‖ * (1 / 2 * (∑ j ∈ J, ‖S j (-θ) α‖ ^ 2) + 1 / 2 * (∑ j ∈ J, ‖S (j + 1) θ α‖ ^ 2)) := by
    intro α
    rw [hdecomp α]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by rw [norm_pow])
    · rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
      have hS_cont_neg : ∀ j, Continuous (fun θ : ℝ => ‖S j (-θ) α‖ ^ 2) := fun j =>
        (continuous_pow 2).comp
          (continuous_finset_sum _ fun p _ =>
            (hcont_Ex.comp (continuous_const.mul continuous_neg)).mul continuous_const).norm
      have hS_cont_pos : ∀ j, Continuous (fun θ : ℝ => ‖S (j + 1) θ α‖ ^ 2) := fun j =>
        (continuous_pow 2).comp
          (continuous_finset_sum _ fun p _ =>
            (hcont_Ex.comp (continuous_const.mul continuous_id)).mul continuous_const).norm
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((hcont_pair.comp (continuous_const.prodMk continuous_id)).norm.intervalIntegrable _ _)
        ((hcont_DH.norm.mul ((continuous_const.mul (continuous_finset_sum J fun j _ => hS_cont_neg j)).add
          (continuous_const.mul (continuous_finset_sum J fun j _ => hS_cont_pos j)))).intervalIntegrable _ _)
        fun θ _ => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      have hAM : ∀ j ∈ J, ‖S j (-θ) α * S (j + 1) θ α‖ ≤ 1 / 2 * ‖S j (-θ) α‖ ^ 2 + 1 / 2 * ‖S (j + 1) θ α‖ ^ 2 := by
        intro j _
        rw [norm_mul]
        nlinarith [sq_nonneg (‖S j (-θ) α‖ - ‖S (j + 1) θ α‖)]
      calc ∑ j ∈ J, ‖S j (-θ) α * S (j + 1) θ α‖
          ≤ ∑ j ∈ J, (1 / 2 * ‖S j (-θ) α‖ ^ 2 + 1 / 2 * ‖S (j + 1) θ α‖ ^ 2) := Finset.sum_le_sum hAM
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Integrate hpt_norm over α ∈ W and swap ∫_W and ∫_{-1/2}^{1/2}
  let g : ℝ → ℝ → ℝ := fun α θ =>
    ‖D_H θ‖ * (1 / 2 * (∑ j ∈ J, ‖S j (-θ) α‖ ^ 2) + 1 / 2 * (∑ j ∈ J, ‖S (j + 1) θ α‖ ^ 2))
  have hg_cont : Continuous (Function.uncurry g) := by
    have hS2_sq : ∀ j, Continuous (fun p : ℝ × ℝ => ‖S j (-p.2) p.1‖ ^ 2) := fun j =>
      (continuous_pow 2).comp (hS2_pair j).norm
    have hS3_sq : ∀ j, Continuous (fun p : ℝ × ℝ => ‖S (j + 1) p.2 p.1‖ ^ 2) := fun j =>
      (continuous_pow 2).comp (hS3_pair j).norm
    change Continuous (fun p : ℝ × ℝ =>
      ‖D_H p.2‖ * (1 / 2 * (∑ j ∈ J, ‖S j (-p.2) p.1‖ ^ 2) + 1 / 2 * (∑ j ∈ J, ‖S (j + 1) p.2 p.1‖ ^ 2)))
    exact (hcont_DH.norm.comp continuous_snd).mul
      ((continuous_const.mul (continuous_finset_sum J fun j _ => hS2_sq j)).add
       (continuous_const.mul (continuous_finset_sum J fun j _ => hS3_sq j)))
  have hcomp_int : Integrable (Function.uncurry g)
      ((volume.restrict W).prod (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))) := by
    have hsub : W ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      Set.prod_mono Set.inter_subset_left Set.Ioc_subset_Icc_self
    have hbd_on : IntegrableOn (Function.uncurry g)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (volume.prod volume) :=
      hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hbd_sub := hbd_on.mono_set hsub
    rw [IntegrableOn, ← Measure.prod_restrict] at hbd_sub
    exact hbd_sub
  have hswap : (∫ α in W, ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g α θ) =
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ α in W, g α θ := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    exact MeasureTheory.integral_integral_swap hcomp_int
  have hinner_bd : ∀ θ : ℝ, ∫ α in W, g α θ ≤ ‖D_H θ‖ * B := by
    intro θ
    dsimp [g]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hintA : IntegrableOn (fun α => 1 / 2 * ∑ j ∈ J, ‖S j (-θ) α‖ ^ 2) W :=
      (continuous_const.mul (continuous_finset_sum _ fun j _ => (continuous_pow 2).comp (hcont_S j (-θ)).norm)).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Set.inter_subset_left
    have hintB : IntegrableOn (fun α => 1 / 2 * ∑ j ∈ J, ‖S (j + 1) θ α‖ ^ 2) W :=
      (continuous_const.mul (continuous_finset_sum _ fun j _ => (continuous_pow 2).comp (hcont_S (j + 1) θ).norm)).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Set.inter_subset_left
    rw [integral_add hintA hintB, integral_const_mul, integral_const_mul]
    have hA : ∫ α in W, ∑ j ∈ J, ‖S j (-θ) α‖ ^ 2 ≤ B := hunif (-θ)
    -- For j + 1: if j = n / H, blockI n (j + 1) is empty!
    have hB_le : ∫ α in W, ∑ j ∈ J, ‖S (j + 1) θ α‖ ^ 2 ≤ B := by
      have hpt_shift : ∀ α : ℝ, ∑ j ∈ J, ‖S (j + 1) θ α‖ ^ 2 ≤ ∑ j ∈ J, ‖S j θ α‖ ^ 2 := by
        intro α
        have hemp : blockI n (n / H + 1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨hp4, hgt, _⟩ := Finset.mem_filter.mp hp
          have hple : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp4).1)
          have h1 : n < (n / H + 1) * H := by
            have := Nat.div_add_mod n H
            have := Nat.mod_lt n (by omega : 0 < H)
            rw [add_mul, one_mul, mul_comm (n / H) H]; omega
          change (n / H + 1) * H < p at hgt
          omega
        have hzero : S (n / H + 1) θ α = 0 := by dsimp [S]; rw [hemp, Finset.sum_empty]
        dsimp [J]
        rw [Finset.sum_range_succ, hzero, norm_zero, zero_pow two_ne_zero, add_zero]
        rw [Finset.sum_range_succ']
        have h0_nn : 0 ≤ ‖S 0 θ α‖ ^ 2 := sq_nonneg _
        linarith
      have h1 : ∫ α in W, ∑ j ∈ J, ‖S (j + 1) θ α‖ ^ 2 ≤ ∫ α in W, ∑ j ∈ J, ‖S j θ α‖ ^ 2 :=
        setIntegral_mono_on
          ((continuous_finset_sum _ fun j _ => (continuous_pow 2).comp (hcont_S (j + 1) θ).norm).continuousOn.integrableOn_compact
            isCompact_Icc |>.mono_set Set.inter_subset_left)
          ((continuous_finset_sum _ fun j _ => (continuous_pow 2).comp (hcont_S j θ).norm).continuousOn.integrableOn_compact
            isCompact_Icc |>.mono_set Set.inter_subset_left)
          hW_meas (fun α _ => hpt_shift α)
      exact h1.trans (hunif θ)
    linarith
  have hint_LHS : IntegrableOn (fun α => ‖∑ z ∈ ae_x9 n, ae_x7 n z.1 α * ae_x7 n z.2 α‖) W :=
    ((continuous_finset_sum _ fun z _ => (continuous_ae_x7 n z.1).mul (continuous_ae_x7 n z.2)).norm).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Set.inter_subset_left
  have hint_diag : IntegrableOn (fun α => ∑ j ∈ J, ‖S j 0 α‖ ^ 2) W :=
    (continuous_finset_sum _ fun j _ => (hcont_S j 0).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Set.inter_subset_left
  have hint_off : IntegrableOn (fun α => 2 * ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g α θ) W := by
    have h1 := hcomp_int.integral_prod_left
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    exact h1.const_mul 2
  have hDH_eq : ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖D_H θ‖ ≤ 1 + Real.log ((H : ℝ) + 1) := by
    refine le_trans ?_ hD_L1
    refine le_of_eq (intervalIntegral.integral_congr fun θ _ => ?_)
    exact congrArg norm (Finset.sum_congr rfl fun h _ =>
      congrArg Complex.exp (by push_cast; ring))
  have hint_inner : IntervalIntegrable (fun θ => ∫ α in W, g α θ) volume (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hcomp_int.integral_prod_right
  have h1 : ∫ α in W, ‖∑ z ∈ ae_x9 n, ae_x7 n z.1 α * ae_x7 n z.2 α‖ ≤
      (∫ α in W, ∑ j ∈ J, ‖S j 0 α‖ ^ 2) + 2 * ∫ α in W, ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g α θ := by
    calc ∫ α in W, ‖∑ z ∈ ae_x9 n, ae_x7 n z.1 α * ae_x7 n z.2 α‖
        ≤ ∫ α in W, ((∑ j ∈ J, ‖S j 0 α‖ ^ 2) + 2 * ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g α θ) :=
          setIntegral_mono_on hint_LHS (hint_diag.add hint_off) hW_meas (fun α _ => hpt_norm α)
      _ = _ := by rw [integral_add hint_diag hint_off, integral_const_mul]
  have h2 : ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ α in W, g α θ ≤ (1 + Real.log ((H : ℝ) + 1)) * B := by
    calc ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ α in W, g α θ
        ≤ ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖D_H θ‖ * B :=
          intervalIntegral.integral_mono_on (by norm_num) hint_inner
            ((hcont_DH.norm.mul continuous_const).intervalIntegrable _ _) (fun θ _ => hinner_bd θ)
      _ = (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖D_H θ‖) * B := intervalIntegral.integral_mul_const _ _
      _ ≤ (1 + Real.log ((H : ℝ) + 1)) * B := mul_le_mul_of_nonneg_right hDH_eq hB
  have h0 : ∫ α in W, ∑ j ∈ J, ‖S j 0 α‖ ^ 2 ≤ B := hunif 0
  rw [hswap] at h1
  linarith

/-- Step 3: Cover `Set.Icc 0 1 ∩ ae_x11 n` by dyadic wide-arc shells with a factor of `2`
(accounting for the `1`-periodic duplicate arc at `q = 1, a = 1`). -/
theorem step3_wide_arcs_dyadic (n : ℕ) (hn : 8 ≤ n)
    (f : ℝ → ℝ) (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_per : ∀ x, f (x + 1) = f x) :
    let Q : ℕ := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let H₁ : ℕ := 256 * Q * Nat.log 2 (n + 2) ^ 2
    let ΔR : ℕ → ℝ := fun R => (H₁ : ℝ) / ((R : ℝ) * (n : ℝ))
    (∫ α in Set.Icc (0 : ℝ) 1 ∩ ae_x11 n, f α) ≤
      2 * ∑ r ∈ Finset.range (Nat.log 2 Q + 1),
            ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r),
              ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
                ∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)), f ((a : ℝ) / (q : ℝ) + β) := by
  intro Q H₁ ΔR
  have hQ1 : 1 ≤ Q := by
    dsimp [Q]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
    exact Nat.one_le_iff_ne_zero.mpr (by intro h; have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 3 : ℝ)); rw [h] at this; norm_num at this; linarith)
  let arcs : Finset (Σ q : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma (fun q => (Finset.range (q + 1)).filter (fun a => a.Coprime q))
  let arcSet : (Σ q : ℕ, ℕ) → Set ℝ := fun p =>
    Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - (H₁ : ℝ) / ((p.1 : ℝ) * (n : ℝ)))
            ((p.2 : ℝ) / (p.1 : ℝ) + (H₁ : ℝ) / ((p.1 : ℝ) * (n : ℝ)))
  have hcov : Set.Icc (0 : ℝ) 1 ∩ ae_x11 n ⊆ ⋃ p ∈ arcs, arcSet p := by
    intro α hα
    obtain ⟨_, q, a, hq1, hqQ, haq, hcop, habs⟩ := hα
    refine Set.mem_iUnion₂.mpr ⟨⟨q, a⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqQ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), hcop⟩⟩
    · obtain ⟨h1, h2⟩ := abs_le.mp habs
      exact ⟨by linarith, by linarith⟩
  have hunion_le : ∀ (S : Finset (Σ q : ℕ, ℕ)),
      ∫ α in ⋃ p ∈ S, arcSet p, f α ≤ ∑ p ∈ S, ∫ α in arcSet p, f α := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.sum_insert hps]
      have heq : (⋃ x ∈ insert p s, arcSet x) = arcSet p ∪ (⋃ x ∈ s, arcSet x) := by
        ext α; simp
      rw [heq]
      have h1 : IntegrableOn f (arcSet p) := hf_cont.continuousOn.integrableOn_compact isCompact_Icc
      have h2 : IntegrableOn f (⋃ x ∈ s, arcSet x) := by
        have hcomp : IsCompact (⋃ x ∈ s, arcSet x) := s.isCompact_biUnion fun x _ => isCompact_Icc
        exact hf_cont.continuousOn.integrableOn_compact hcomp
      have hmeas_u : MeasurableSet (⋃ x ∈ s, arcSet x) :=
        Finset.measurableSet_biUnion s fun _ _ => measurableSet_Icc
      have hsub_int : ∫ α in arcSet p ∪ ⋃ x ∈ s, arcSet x, f α ≤
          (∫ α in arcSet p, f α) + ∫ α in ⋃ x ∈ s, arcSet x, f α := by
        rw [← Set.union_diff_self, setIntegral_union disjoint_sdiff_self_right
          (hmeas_u.diff measurableSet_Icc) h1 (h2.mono_set Set.diff_subset)]
        exact add_le_add le_rfl (setIntegral_mono_set h2 (ae_of_all _ hf_nn) Set.diff_subset.eventuallySubset)
      linarith
  have hW_le : ∫ α in Set.Icc (0 : ℝ) 1 ∩ ae_x11 n, f α ≤ ∑ p ∈ arcs, ∫ α in arcSet p, f α := by
    have hcomp : IsCompact (⋃ p ∈ arcs, arcSet p) := arcs.isCompact_biUnion fun _ _ => isCompact_Icc
    have hint_big : IntegrableOn f (⋃ p ∈ arcs, arcSet p) := hf_cont.continuousOn.integrableOn_compact hcomp
    have hmono := setIntegral_mono_set hint_big (ae_of_all _ hf_nn) hcov.eventuallySubset
    exact hmono.trans (hunion_le arcs)
  have harc_shift : ∀ (q a : ℕ) (δ : ℝ), 0 ≤ δ →
      ∫ α in Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ), f α =
        ∫ β in (-δ)..δ, f ((a : ℝ) / (q : ℝ) + β) := by
    intro q a δ hδ
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hcomp := intervalIntegral.integral_comp_add_left (fun x => f x) ((a : ℝ) / (q : ℝ)) (a := -δ) (b := δ)
    simpa [sub_eq_add_neg] using hcomp.symm
  have h11_eq_10 : ∫ α in arcSet ⟨1, 1⟩, f α = ∫ α in arcSet ⟨1, 0⟩, f α := by
    dsimp [arcSet]
    have hδ : 0 ≤ (H₁ : ℝ) / (((1 : ℕ) : ℝ) * (n : ℝ)) := by positivity
    rw [harc_shift 1 1 _ hδ, harc_shift 1 0 _ hδ]
    refine intervalIntegral.integral_congr fun β _ => ?_
    push_cast
    have h1 : (1 : ℝ) / (1 : ℝ) + β = ((0 : ℝ) / (1 : ℝ) + β) + 1 := by ring
    rw [h1, hf_per]
  have hsplit_a : ∑ p ∈ arcs, ∫ α in arcSet p, f α ≤
      2 * ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ α in arcSet ⟨q, a⟩, f α := by
    dsimp [arcs]; rw [Finset.sum_sigma]
    have hq_split : ∀ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), ∫ α in arcSet ⟨q, a⟩, f α ≤
        2 * ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∫ α in arcSet ⟨q, a⟩, f α := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hcop : q.Coprime q
      · have hqeq : q = 1 := by simpa [Nat.Coprime] using hcop
        subst hqeq
        rw [if_pos hcop, Finset.sum_insert (by simp)]
        have h0 : (Finset.range 1).filter (fun a => a.Coprime 1) = {0} := by decide
        rw [h0, Finset.sum_singleton, h11_eq_10]
        linarith
      · rw [if_neg hcop]
        have hnn : 0 ≤ ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∫ α in arcSet ⟨q, a⟩, f α :=
          Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_Icc fun x _ => hf_nn x
        linarith
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hq_split
  have hdyadic_q : (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ α in arcSet ⟨q, a⟩, f α) ≤
      ∑ r ∈ Finset.range (Nat.log 2 Q + 1), ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r),
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)), f ((a : ℝ) / (q : ℝ) + β) := by
    have hcov_q : Finset.Icc 1 Q ⊆ (Finset.range (Nat.log 2 Q + 1)).biUnion (fun r => Finset.Ico (2 ^ r) (2 * 2 ^ r)) := by
      intro q hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 q, Finset.mem_range.mpr (by
        have := Nat.log_mono_right (b := 2) hqQ; omega), Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
      · exact Nat.pow_log_le_self 2 (by omega)
      · rw [mul_comm, ← pow_succ]
        exact Nat.lt_pow_succ_log_self (by norm_num) q
    have hdisj_q : Set.PairwiseDisjoint (Finset.range (Nat.log 2 Q + 1) : Set ℕ)
        (fun r => Finset.Ico (2 ^ r) (2 * 2 ^ r)) := by
      intro r1 _ r2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨h1l, h1u⟩ := Finset.mem_Ico.mp hq1
      obtain ⟨h2l, h2u⟩ := Finset.mem_Ico.mp hq2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * 2 ^ r1 ≤ 2 ^ r2 := by
          rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have : 2 * 2 ^ r2 ≤ 2 ^ r1 := by
          rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hgt
        omega
    calc ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∫ α in arcSet ⟨q, a⟩, f α
        ≤ ∑ q ∈ (Finset.range (Nat.log 2 Q + 1)).biUnion (fun r => Finset.Ico (2 ^ r) (2 * 2 ^ r)),
            ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∫ α in arcSet ⟨q, a⟩, f α :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov_q (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_Icc fun x _ => hf_nn x)
      _ = ∑ r ∈ Finset.range (Nat.log 2 Q + 1), ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r),
            ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∫ α in arcSet ⟨q, a⟩, f α :=
          Finset.sum_biUnion hdisj_q
      _ ≤ _ := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a _ => ?_
          have hq_ge : 2 ^ r ≤ q := (Finset.mem_Ico.mp hq).1
          have hR_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hδ_le : (H₁ : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ ΔR (2 ^ r) := by
            dsimp [ΔR]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hR_pos hn_pos)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hq_ge) hn_pos.le)
          have hδ_nn : 0 ≤ (H₁ : ℝ) / ((q : ℝ) * (n : ℝ)) := by positivity
          have hΔR_nn : 0 ≤ ΔR (2 ^ r) := hδ_nn.trans hδ_le
          dsimp [arcSet]
          rw [harc_shift q a _ hδ_nn]
          rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
          refine setIntegral_mono_set
            ((hf_cont.comp (continuous_const.add continuous_id)).integrableOn_Ioc)
            (ae_of_all _ fun β => hf_nn _) ?_
          exact (Set.Ioc_subset_Ioc (by linarith) hδ_le).eventuallySubset
  exact hW_le.trans (hsplit_a.trans (mul_le_mul_of_nonneg_left hdyadic_q (by norm_num)))

end
end F2Ae58Assembly

-- === part7b_step2_parseval.lean ===
open scoped BigOperators ArithmeticFunction.Moebius Classical
open Finset MeasureTheory Complex

namespace F2Ae58Step2
open F2Ae58Common

noncomputable section

def ae_c (n d : ℕ) : ℂ :=
  ((∑ k ∈ d.divisors with ae_x2 n < k, (↑((ArithmeticFunction.moebius : ℕ → ℤ) k) : ℝ)) : ℂ)

def ae_b (θ : ℝ) (p : ℕ) : ℂ :=
  Ex ((p : ℝ) * θ) * ((Real.log (p : ℝ)) : ℂ)

def decoupledD (n j : ℕ) : Finset ℕ :=
  (Finset.Ioc (ae_x2 n) (ae_x3 n)).filter
    (fun d => d * ((j + 1) * ae_x5 n) ≤ n ∧ n < d * (j * ae_x5 n) * (Nat.log 2 (n + 2)) ^ 20)

lemma norm_ae_c_le (n d : ℕ) : ‖ae_c n d‖ ≤ (d.divisors.card : ℝ) := by
  dsimp [ae_c]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ d.divisors.filter (fun k => ae_x2 n < k), ‖((μ k : ℤ) : ℂ)‖
      ≤ ∑ _k ∈ d.divisors.filter (fun k => ae_x2 n < k), (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Complex.norm_intCast]
        have h : |μ k| ≤ 1 := ArithmeticFunction.abs_moebius_le_one (n := k)
        exact_mod_cast h
    _ = ((d.divisors.filter (fun k => ae_x2 n < k)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (d.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _

lemma norm_ae_b_le (θ : ℝ) {p n : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    ‖ae_b θ p‖ ≤ Real.log (n : ℝ) := by
  dsimp [ae_b]
  rw [norm_mul, Conjectures.Goldbach.AnalyticLargeSieve_aux.norm_Ex, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp1))]
  exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hpn)

/-- Injectivity of `(d, p) ↦ d * p` when `1 ≤ d ≤ n.sqrt < p` and `Nat.Prime p`. -/
lemma prod_dp_inj (n : ℕ) (hx3 : ae_x3 n ≤ n.sqrt) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      (((Finset.Ioc (ae_x2 n) (ae_x3 n)) ×ˢ (ae_x4 n) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro x1 hx1 x2 hx2 hEq
  obtain ⟨hd1, hp1⟩ := Finset.mem_product.mp hx1
  obtain ⟨hd2, hp2⟩ := Finset.mem_product.mp hx2
  have hd1_le : x1.1 ≤ n.sqrt := (Finset.mem_Ioc.mp hd1).2.trans hx3
  have hd2_le : x2.1 ≤ n.sqrt := (Finset.mem_Ioc.mp hd2).2.trans hx3
  have hd1_pos : 0 < x1.1 := by have := (Finset.mem_Ioc.mp hd1).1; omega
  have hd2_pos : 0 < x2.1 := by have := (Finset.mem_Ioc.mp hd2).1; omega
  have hp1_gt : n.sqrt < x1.2 := (Finset.mem_filter.mp hp1).2.1
  have hp1_pr : Nat.Prime x1.2 := (Finset.mem_filter.mp hp1).2.2
  have hp2_gt : n.sqrt < x2.2 := (Finset.mem_filter.mp hp2).2.1
  have hp2_pr : Nat.Prime x2.2 := (Finset.mem_filter.mp hp2).2.2
  dsimp only at hEq
  have hdvd : x1.2 ∣ x2.1 * x2.2 := hEq ▸ dvd_mul_left x1.2 x1.1
  rcases hp1_pr.dvd_mul.mp hdvd with h | h
  · have := Nat.le_of_dvd hd2_pos h; omega
  · have hp_eq : x1.2 = x2.2 := (hp2_pr.eq_one_or_self_of_dvd x1.2 h).resolve_left hp1_pr.ne_one
    have hd_eq : x1.1 = x2.1 := Nat.eq_of_mul_eq_mul_right hp2_pr.pos (by rwa [hp_eq] at hEq)
    exact Prod.ext hd_eq hp_eq

/-- Step 2: Decouple `d * p ≤ n` and trim `d * (j * H) ≤ n / L^20` using plain Parseval on `[0, 1]`. -/
theorem step2_decouple_parseval (n : ℕ) (hn : 16 ≤ n)
    (hH : 1 ≤ ae_x5 n) (hx2 : ae_x2 n ≤ n.sqrt) (hx3 : ae_x3 n ≤ n.sqrt)
    (hsum_tau_sq : ∑ d ∈ Finset.Icc 1 (ae_x3 n), ((d.divisors.card : ℝ) ^ 2) / (d : ℝ) ≤
      (∑ a ∈ Finset.Icc 1 (ae_x3 n), (1 : ℝ) / (a : ℝ)) ^ 4)
    (θ : ℝ) :
    let H := ae_x5 n
    let L := Nat.log 2 (n + 2)
    let J := Finset.range (n / H + 1)
    let W := Set.Icc (0 : ℝ) 1 ∩ ae_x11 n
    (∫ α in W, ∑ j ∈ J, ‖∑ p ∈ blockI n j, Ex ((p : ℝ) * θ) * ae_x7 n p α‖ ^ 2) ≤
      2 * (Real.log (n : ℝ)) ^ 2 *
        (((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) *
            (∑ a ∈ Finset.Icc 1 (ae_x3 n), (1 : ℝ) / (a : ℝ)) ^ 4 +
          ∑ d ∈ Finset.Icc 1 (ae_x3 n), (d.divisors.card : ℝ) ^ 2) +
      2 * ∫ α in W, ∑ j ∈ J,
        ‖∑ d ∈ decoupledD n j, ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * α)‖ ^ 2 := by
  intro H L J W
  have hL_pos : 0 < L := Nat.log_pos (by norm_num) (by omega)
  have hW_meas : MeasurableSet W :=
    measurableSet_Icc.inter (Conjectures.Goldbach.FrontierType2B1B1WidearcsMeasurable n)
  let S : ℕ → ℝ → ℂ := fun j α => ∑ p ∈ blockI n j, Ex ((p : ℝ) * θ) * ae_x7 n p α
  let St : ℕ → ℝ → ℂ := fun j α =>
    ∑ d ∈ decoupledD n j, ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * α)
  -- Express S j α cleanly as a double sum over (d, p) with d ∈ Ioc (ae_x2 n) (ae_x3 n), p ∈ blockI n j, d * p ≤ n
  have hS_eq : ∀ j α, S j α =
      ∑ p ∈ blockI n j, ∑ d ∈ (Finset.Ioc (ae_x2 n) (ae_x3 n)).filter (fun d => d * p ≤ n),
        (ae_c n d * ae_b θ p) * Ex (((d * p : ℕ) : ℝ) * α) := by
    intro j α
    dsimp [S, ae_x7]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp4 : p ∈ ae_x4 n := (Finset.mem_filter.mp hp).1
    have hp_gt_x2 : ae_x2 n < p := lt_of_le_of_lt hx2 (Finset.mem_filter.mp hp4).2.1
    rw [Finset.mul_sum]
    have hfilt_eq : (Finset.range (ae_x3 n + 1)).filter (fun d => ae_x2 n < d ∧ d * p ≤ n) =
        (Finset.Ioc (ae_x2 n) (ae_x3 n)).filter (fun d => d * p ≤ n) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega
    rw [← hfilt_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    dsimp [ae_x6, ae_c, ae_b, ae_x1, Ex, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex]
    have hmem_iff : (p, d) ∈ {x ∈ (ae_x4 n) ×ˢ (Finset.range (ae_x3 n + 1)) |
        ae_x2 n < x.2 ∧ ae_x2 n < x.1 ∧ x.2 * x.1 ≤ n} ↔ (ae_x2 n < d ∧ d * p ≤ n) := by
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun h => ⟨h.2.1, h.2.2.2⟩, fun h => ⟨⟨hp4, hd⟩, h.1, hp_gt_x2, h.2⟩⟩
    by_cases hcond : ae_x2 n < d ∧ d * p ≤ n
    · rw [if_pos (hmem_iff.mpr hcond), if_pos hcond]
      have hexp : Complex.exp ((((d : ℤ) : ℂ)) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I) * ↑((↑p : ℝ) * α)) =
          Complex.exp (((2 * Real.pi * (((d * p : ℕ) : ℝ) * α) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hexp]
      push_cast
      ring
    · rw [if_neg (fun h => hcond (hmem_iff.mp h)), if_neg hcond, zero_mul, mul_zero]
  have hSt_eq : ∀ j α, St j α =
      ∑ p ∈ blockI n j, ∑ d ∈ decoupledD n j,
        (ae_c n d * ae_b θ p) * Ex (((d * p : ℕ) : ℝ) * α) := by
    intro j α
    dsimp [St]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => by ring
  -- Difference S j α - St j α sums over R_j = {(d, p) : d ∈ Ioc (ae_x2 n) (ae_x3 n), p ∈ blockI n j, d*p ≤ n, d ∉ decoupledD n j}
  let Rset : ℕ → Finset (ℕ × ℕ) := fun j =>
    ((Finset.Ioc (ae_x2 n) (ae_x3 n)) ×ˢ (blockI n j)).filter (fun x => x.1 * x.2 ≤ n ∧ x.1 ∉ decoupledD n j)
  have hdiff_eq : ∀ j α, S j α - St j α =
      ∑ x ∈ Rset j, (ae_c n x.1 * ae_b θ x.2) * Ex (((x.1 * x.2 : ℕ) : ℝ) * α) := by
    intro j α
    rw [hS_eq j α, hSt_eq j α, ← Finset.sum_sub_distrib]
    have hinner : ∀ p ∈ blockI n j,
        (∑ d ∈ (Finset.Ioc (ae_x2 n) (ae_x3 n)).filter (fun d => d * p ≤ n),
            (ae_c n d * ae_b θ p) * Ex (((d * p : ℕ) : ℝ) * α)) -
        (∑ d ∈ decoupledD n j, (ae_c n d * ae_b θ p) * Ex (((d * p : ℕ) : ℝ) * α)) =
        ∑ d ∈ (Finset.Ioc (ae_x2 n) (ae_x3 n)).filter (fun d => d * p ≤ n ∧ d ∉ decoupledD n j),
          (ae_c n d * ae_b θ p) * Ex (((d * p : ℕ) : ℝ) * α) := by
      intro p hp
      have hsub : decoupledD n j ⊆ (Finset.Ioc (ae_x2 n) (ae_x3 n)).filter (fun d => d * p ≤ n) := by
        intro d hd
        obtain ⟨hdIoc, hdp1, _⟩ := Finset.mem_filter.mp hd
        have hple : p ≤ (j + 1) * H := (Finset.mem_filter.mp hp).2.2
        exact Finset.mem_filter.mpr ⟨hdIoc, (Nat.mul_le_mul_left d hple).trans hdp1⟩
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      congr 1; ext d
      simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [Finset.sum_congr rfl hinner]
    dsimp [Rset]
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_filter]
  -- Pointwise ‖S j α‖^2 ≤ 2 ‖S j α - St j α‖^2 + 2 ‖St j α‖^2
  have hpt : ∀ α : ℝ, (∑ j ∈ J, ‖S j α‖ ^ 2) ≤
      2 * (∑ j ∈ J, ‖S j α - St j α‖ ^ 2) + 2 * (∑ j ∈ J, ‖St j α‖ ^ 2) := by
    intro α
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have htri : ‖S j α‖ ≤ ‖S j α - St j α‖ + ‖St j α‖ := by
      have := norm_add_le (S j α - St j α) (St j α)
      simpa [sub_add_cancel] using this
    nlinarith [sq_nonneg (‖S j α - St j α‖ - ‖St j α‖), norm_nonneg (S j α)]
  have hcont_S : Continuous (fun α => ∑ j ∈ J, ‖S j α‖ ^ 2) := by
    refine continuous_finset_sum _ fun j _ => (Continuous.norm ?_).pow 2
    dsimp [S, ae_x7, ae_x1]; fun_prop
  have hcont_St : Continuous (fun α => ∑ j ∈ J, ‖St j α‖ ^ 2) := by
    refine continuous_finset_sum _ fun j _ => (Continuous.norm ?_).pow 2
    dsimp [St, Ex, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex]; fun_prop
  have hcont_diff : Continuous (fun α => ∑ j ∈ J, ‖S j α - St j α‖ ^ 2) := by
    refine continuous_finset_sum _ fun j _ => (Continuous.norm ?_).pow 2
    dsimp [S, St, ae_x7, ae_x1, Ex, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex]; fun_prop
  have hint_S : IntegrableOn (fun α => ∑ j ∈ J, ‖S j α‖ ^ 2) W :=
    hcont_S.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.inter_subset_left
  have hint_St : IntegrableOn (fun α => ∑ j ∈ J, ‖St j α‖ ^ 2) W :=
    hcont_St.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.inter_subset_left
  have hint_diff_W : IntegrableOn (fun α => ∑ j ∈ J, ‖S j α - St j α‖ ^ 2) W :=
    hcont_diff.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.inter_subset_left
  have hint_diff_Icc : IntegrableOn (fun α => ∑ j ∈ J, ‖S j α - St j α‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
    hcont_diff.continuousOn.integrableOn_compact isCompact_Icc
  have hsplit_int : ∫ α in W, ∑ j ∈ J, ‖S j α‖ ^ 2 ≤
      2 * (∫ α in (0 : ℝ)..1, ∑ j ∈ J, ‖S j α - St j α‖ ^ 2) +
      2 * ∫ α in W, ∑ j ∈ J, ‖St j α‖ ^ 2 := by
    have h1 : ∫ α in W, ∑ j ∈ J, ‖S j α‖ ^ 2 ≤
        2 * (∫ α in W, ∑ j ∈ J, ‖S j α - St j α‖ ^ 2) +
        2 * ∫ α in W, ∑ j ∈ J, ‖St j α‖ ^ 2 := by
      calc _ ≤ ∫ α in W, (2 * (∑ j ∈ J, ‖S j α - St j α‖ ^ 2) + 2 * (∑ j ∈ J, ‖St j α‖ ^ 2)) :=
            setIntegral_mono_on hint_S ((hint_diff_W.const_mul 2).add (hint_St.const_mul 2)) hW_meas (fun α _ => hpt α)
        _ = _ := by rw [integral_add (hint_diff_W.const_mul 2) (hint_St.const_mul 2), integral_const_mul, integral_const_mul]
    have h2 : ∫ α in W, ∑ j ∈ J, ‖S j α - St j α‖ ^ 2 ≤ ∫ α in (0 : ℝ)..1, ∑ j ∈ J, ‖S j α - St j α‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact setIntegral_mono_set hint_diff_Icc (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        Set.inter_subset_left.eventuallySubset
    linarith
  -- Apply Parseval to each j ∈ J using injectivity of (d, p) ↦ d * p
  have hparseval_j : ∀ j ∈ J,
      ∫ α in (0 : ℝ)..1, ‖S j α - St j α‖ ^ 2 = ∑ x ∈ Rset j, ‖ae_c n x.1 * ae_b θ x.2‖ ^ 2 := by
    intro j _
    have hsub_R : Rset j ⊆ (Finset.Ioc (ae_x2 n) (ae_x3 n)) ×ˢ (ae_x4 n) := by
      intro x hx
      obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨hd, hp⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_product.mpr ⟨hd, (Finset.mem_filter.mp hp).1⟩
    have hinj_j : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (Rset j : Set (ℕ × ℕ)) :=
      (prod_dp_inj n hx3).mono hsub_R
    let Mset := (Rset j).image (fun x => x.1 * x.2)
    let coeff : ℕ → ℂ := fun m => ∑ x ∈ (Rset j).filter (fun x => x.1 * x.2 = m), ae_c n x.1 * ae_b θ x.2
    have hsum_eq : ∀ α : ℝ, S j α - St j α = ∑ m ∈ Mset, coeff m * Ex ((m : ℝ) * α) := by
      intro α
      rw [hdiff_eq j α]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2) (t := Mset)
        (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [coeff]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    have hcoeff_eq : ∀ x ∈ Rset j, coeff (x.1 * x.2) = ae_c n x.1 * ae_b θ x.2 := by
      intro x hx
      dsimp [coeff]
      rw [Finset.sum_eq_single x]
      · intro y hy hne
        exfalso; exact hne (hinj_j (Finset.mem_filter.mp hy).1 hx (Finset.mem_filter.mp hy).2)
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨hx, rfl⟩)
    simp_rw [hsum_eq]
    have hp := Conjectures.Goldbach.AnalyticLargeSieve_aux.parseval Mset coeff 0
    simp only [zero_add] at hp
    rw [hp, Finset.sum_image hinj_j]
    exact Finset.sum_congr rfl fun x hx => by rw [hcoeff_eq x hx]
  have hpars_tot : ∫ α in (0 : ℝ)..1, ∑ j ∈ J, ‖S j α - St j α‖ ^ 2 ≤
      (Real.log (n : ℝ)) ^ 2 *
        (((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) *
            (∑ a ∈ Finset.Icc 1 (ae_x3 n), (1 : ℝ) / (a : ℝ)) ^ 4 +
          ∑ d ∈ Finset.Icc 1 (ae_x3 n), (d.divisors.card : ℝ) ^ 2) := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => ((by
      dsimp [S, St, ae_x7, ae_x1, Ex, Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex]; fun_prop : Continuous _).intervalIntegrable _ _))]
    rw [Finset.sum_congr rfl hparseval_j]
    -- Disjoint union of Rset j over j ∈ J embeds into BadPairs
    let BadPairs : Finset (ℕ × ℕ) :=
      ((Finset.Ioc (ae_x2 n) (ae_x3 n)) ×ˢ (ae_x4 n)).filter
        (fun x => x.1 * x.2 ≤ n / L ^ 20 + ae_x3 n * H ∨ (n - ae_x3 n * H < x.1 * x.2 ∧ x.1 * x.2 ≤ n))
    have hdisj_R : Set.PairwiseDisjoint (J : Set ℕ) Rset := by
      intro j1 _ j2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hp1 : j1 * H < x.2 ∧ x.2 ≤ (j1 + 1) * H :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx1).1).2).2
      have hp2 : j2 * H < x.2 ∧ x.2 ≤ (j2 + 1) * H :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx2).1).2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j1 + 1) * H ≤ j2 * H := Nat.mul_le_mul_right H hlt
        omega
      · have : (j2 + 1) * H ≤ j1 * H := Nat.mul_le_mul_right H hgt
        omega
    have hsub_Bad : J.biUnion Rset ⊆ BadPairs := by
      intro x hx
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hprod, hdp_le, hnotD⟩ := Finset.mem_filter.mp hxj
      obtain ⟨hdIoc, hp_blk⟩ := Finset.mem_product.mp hprod
      obtain ⟨hp4, hp_gt, hp_le⟩ := Finset.mem_filter.mp hp_blk
      have hd_le : x.1 ≤ ae_x3 n := (Finset.mem_Ioc.mp hdIoc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hdIoc, hp4⟩, ?_⟩
      -- Since x.1 ∉ decoupledD n j, either x.1 * ((j+1)*H) > n or x.1 * (j*H) * L^20 ≤ n
      have hfail : ¬ (x.1 * ((j + 1) * H) ≤ n ∧ n < x.1 * (j * H) * L ^ 20) := fun h =>
        hnotD (Finset.mem_filter.mpr ⟨hdIoc, h⟩)
      by_cases h1 : x.1 * ((j + 1) * H) ≤ n
      · left
        have h2 : x.1 * (j * H) * L ^ 20 ≤ n := by omega
        have h3 : x.1 * (j * H) ≤ n / L ^ 20 := (Nat.le_div_iff_mul_le (pow_pos hL_pos 20)).mpr h2
        have h4 : x.1 * x.2 ≤ x.1 * ((j + 1) * H) := Nat.mul_le_mul_left x.1 hp_le
        have h5 : x.1 * ((j + 1) * H) = x.1 * (j * H) + x.1 * H := by ring
        have h6 : x.1 * H ≤ ae_x3 n * H := Nat.mul_le_mul_right H hd_le
        omega
      · right
        refine ⟨?_, hdp_le⟩
        have hgt : n < x.1 * ((j + 1) * H) := by omega
        have h4 : x.1 * (j * H) < x.1 * x.2 := Nat.mul_lt_mul_of_pos_left hp_gt (by have := (Finset.mem_Ioc.mp hdIoc).1; omega)
        have h5 : x.1 * ((j + 1) * H) = x.1 * (j * H) + x.1 * H := by ring
        have h6 : x.1 * H ≤ ae_x3 n * H := Nat.mul_le_mul_right H hd_le
        omega
    have hsum_bad : ∑ j ∈ J, ∑ x ∈ Rset j, ‖ae_c n x.1 * ae_b θ x.2‖ ^ 2 ≤
        ∑ x ∈ BadPairs, ‖ae_c n x.1 * ae_b θ x.2‖ ^ 2 := by
      rw [← Finset.sum_biUnion hdisj_R]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Bad (fun _ _ _ => sq_nonneg _)
    -- Bound each term by (d.divisors.card)^2 * (log n)^2 and count p for each fixed d
    refine hsum_bad.trans ?_
    have hstep_d : ∑ x ∈ BadPairs, ‖ae_c n x.1 * ae_b θ x.2‖ ^ 2 ≤
        (Real.log (n : ℝ)) ^ 2 * ∑ d ∈ Finset.Icc 1 (ae_x3 n),
          (d.divisors.card : ℝ) ^ 2 *
            (((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) + 1) := by
      dsimp [BadPairs]
      rw [Finset.sum_filter, Finset.sum_product]
      have hsub_d : Finset.Ioc (ae_x2 n) (ae_x3 n) ⊆ Finset.Icc 1 (ae_x3 n) := fun d hd => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hd
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun d hd => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun _ _ _ => by positivity))
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hd_pos : 0 < d := by omega
      -- Count p ∈ ae_x4 n satisfying the bad condition
      let Pbad := (ae_x4 n).filter (fun p => d * p ≤ n / L ^ 20 + ae_x3 n * H ∨ (n - ae_x3 n * H < d * p ∧ d * p ≤ n))
      rw [← Finset.sum_filter]
      have hPbad_card : (Pbad.card : ℝ) ≤
          ((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) + 1 := by
        let S1 := Finset.Icc 1 ((n / L ^ 20 + ae_x3 n * H) / d)
        let S2 := Finset.Ioc ((n - ae_x3 n * H) / d) (n / d)
        have hPsub : Pbad ⊆ S1 ∪ S2 := by
          intro p hp
          obtain ⟨hp4, hor⟩ := Finset.mem_filter.mp hp
          have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp4).2.2.one_le
          rcases hor with hle | ⟨hgt, hle⟩
          · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hp1, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hle)⟩)
          · refine Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hle)⟩)
            exact Nat.div_lt_of_lt_mul hgt
        have hcard_nat : Pbad.card ≤ (n / L ^ 20 + ae_x3 n * H) / d + (n / d - (n - ae_x3 n * H) / d) := by
          calc Pbad.card ≤ (S1 ∪ S2).card := Finset.card_le_card hPsub
            _ ≤ S1.card + S2.card := Finset.card_union_le _ _
            _ = _ := by rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.card_Ioc]
        have hdiff_div : ((n / d - (n - ae_x3 n * H) / d : ℕ) : ℝ) ≤ ((ae_x3 n * H : ℕ) : ℝ) / (d : ℝ) + 1 := by
          have h1 : n / d ≤ (n - ae_x3 n * H) / d + ae_x3 n * H / d + 1 := by
            by_cases hle : ae_x3 n * H ≤ n
            · have hsum_n : n = (n - ae_x3 n * H) + ae_x3 n * H := (Nat.sub_add_cancel hle).symm
              have hdiv_add : ((n - ae_x3 n * H) + ae_x3 n * H) / d ≤ (n - ae_x3 n * H) / d + ae_x3 n * H / d + 1 := by
                have := Nat.div_add_mod (n - ae_x3 n * H) d
                have := Nat.div_add_mod (ae_x3 n * H) d
                have := Nat.mod_lt (n - ae_x3 n * H) hd_pos
                have := Nat.mod_lt (ae_x3 n * H) hd_pos
                have hmul : (n - ae_x3 n * H) + ae_x3 n * H < ((n - ae_x3 n * H) / d + ae_x3 n * H / d + 2) * d := by
                  nlinarith
                have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hmul)
                omega
              rwa [← hsum_n] at hdiv_add
            · have hsub0 : n - ae_x3 n * H = 0 := Nat.sub_eq_zero_of_le (by omega)
              rw [hsub0, Nat.zero_div, zero_add]
              have : n / d ≤ ae_x3 n * H / d := Nat.div_le_div_right (by omega)
              omega
          have h2 : n / d - (n - ae_x3 n * H) / d ≤ ae_x3 n * H / d + 1 :=
            Nat.sub_le_of_le_add (by omega)
          calc ((n / d - (n - ae_x3 n * H) / d : ℕ) : ℝ)
              ≤ ((ae_x3 n * H / d + 1 : ℕ) : ℝ) := by exact_mod_cast h2
            _ = ((ae_x3 n * H / d : ℕ) : ℝ) + 1 := by push_cast; rfl
            _ ≤ ((ae_x3 n * H : ℕ) : ℝ) / (d : ℝ) + 1 := by linarith [Nat.cast_div_le (m := ae_x3 n * H) (n := d) (α := ℝ)]
        have hdiv1 : (((n / L ^ 20 + ae_x3 n * H) / d : ℕ) : ℝ) ≤
            ((n : ℝ) / ((L : ℝ) ^ 20) + ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) := by
          calc (((n / L ^ 20 + ae_x3 n * H) / d : ℕ) : ℝ)
              ≤ ((n / L ^ 20 + ae_x3 n * H : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
            _ = (((n / L ^ 20 : ℕ) : ℝ) + ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) := by push_cast; rfl
            _ ≤ ((n : ℝ) / ((L : ℝ) ^ 20) + ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
                have h := Nat.cast_div_le (m := n) (n := L ^ 20) (α := ℝ)
                push_cast at h; linarith
        calc (Pbad.card : ℝ)
            ≤ (((n / L ^ 20 + ae_x3 n * H) / d : ℕ) : ℝ) + ((n / d - (n - ae_x3 n * H) / d : ℕ) : ℝ) := by exact_mod_cast hcard_nat
          _ ≤ ((n : ℝ) / ((L : ℝ) ^ 20) + ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) +
                (((ae_x3 n * H : ℕ) : ℝ) / (d : ℝ) + 1) := by linarith
          _ = ((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) + 1 := by push_cast; ring
      have hterm_p : ∀ p ∈ Pbad, ‖ae_c n d * ae_b θ p‖ ^ 2 ≤ (d.divisors.card : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        intro p hp
        have hp4 := (Finset.mem_filter.mp hp).1
        have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp4).2.2.one_le
        have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp4).1)
        rw [norm_mul, mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_ae_c_le n d) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_ae_b_le θ hp1 hpn) 2) (sq_nonneg _) (sq_nonneg _)
      calc ∑ p ∈ Pbad, ‖ae_c n d * ae_b θ p‖ ^ 2
          ≤ ∑ _p ∈ Pbad, ((d.divisors.card : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) := Finset.sum_le_sum hterm_p
        _ = (Pbad.card : ℝ) * ((d.divisors.card : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) + 1) *
              ((d.divisors.card : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hPbad_card (by positivity)
        _ = (Real.log (n : ℝ)) ^ 2 * ((d.divisors.card : ℝ) ^ 2 *
              (((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) + 1)) := by ring
    refine hstep_d.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hsplit_sum : ∑ d ∈ Finset.Icc 1 (ae_x3 n),
          (d.divisors.card : ℝ) ^ 2 *
            (((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) + 1) =
        ((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) *
            (∑ d ∈ Finset.Icc 1 (ae_x3 n), ((d.divisors.card : ℝ) ^ 2) / (d : ℝ)) +
          ∑ d ∈ Finset.Icc 1 (ae_x3 n), (d.divisors.card : ℝ) ^ 2 := by
      have hrew : ∀ d : ℕ, (d.divisors.card : ℝ) ^ 2 *
            (((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) / (d : ℝ) + 1) =
          ((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) * (((d.divisors.card : ℝ) ^ 2) / (d : ℝ)) +
            (d.divisors.card : ℝ) ^ 2 := fun d => by ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit_sum]
    have hcoeff_nn : (0 : ℝ) ≤ (n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ)) := by
      have : (0 : ℝ) ≤ (L : ℝ) ^ 20 := by positivity
      positivity
    exact add_le_add (mul_le_mul_of_nonneg_left hsum_tau_sq hcoeff_nn) le_rfl
  linarith

end
end F2Ae58Step2

-- === part8_final.lean ===
open scoped BigOperators ArithmeticFunction.Moebius Classical
open Finset MeasureTheory Complex

namespace F2Ae58Step45
open F2Ae58Common

noncomputable section

/-- Telescoping bound on tail of inverse squares: for `2 ≤ G₀`,
`∑ g ∈ Icc G₀ M, 1 / g^2 ≤ 2 / G₀`. -/
lemma sum_inv_sq_tail_le {G₀ M : ℕ} (hG₀ : 2 ≤ G₀) :
    ∑ g ∈ Finset.Icc G₀ M, (1 : ℝ) / ((g : ℝ) ^ 2) ≤ 2 / (G₀ : ℝ) := by
  by_cases hle : M < G₀
  · have hemp : Finset.Icc G₀ M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · push_neg at hle
    have hterm : ∀ g ∈ Finset.Icc G₀ M,
        (1 : ℝ) / ((g : ℝ) ^ 2) ≤ (1 : ℝ) / ((g - 1 : ℕ) : ℝ) - (1 : ℝ) / (g : ℝ) := by
      intro g hg
      have hg2 : 2 ≤ g := hG₀.trans (Finset.mem_Icc.mp hg).1
      have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
      have hgm1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < g - 1 by omega)
      have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hgm1_pos ⊢
      have hsub : 1 / ((g : ℝ) - 1) - 1 / (g : ℝ) = 1 / (((g : ℝ) - 1) * (g : ℝ)) := by
        field_simp [hgm1_pos.ne', hgpos.ne']; ring
      rw [hsub]
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos hgm1_pos hgpos) ?_
      nlinarith
    have htele : ∀ K : ℕ, G₀ ≤ K →
        ∑ g ∈ Finset.Icc G₀ K, ((1 : ℝ) / ((g - 1 : ℕ) : ℝ) - (1 : ℝ) / (g : ℝ)) =
          (1 : ℝ) / ((G₀ - 1 : ℕ) : ℝ) - (1 : ℝ) / (K : ℝ) := by
      intro K hK
      induction K with
      | zero => omega
      | succ m ih =>
        by_cases hm : G₀ ≤ m
        · rw [show Finset.Icc G₀ (m + 1) = insert (m + 1) (Finset.Icc G₀ m) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp), ih hm]
          simp only [Nat.add_sub_cancel]; ring
        · have heq : m + 1 = G₀ := by omega
          rw [heq, Finset.Icc_self, Finset.sum_singleton]
    have h1 := (Finset.sum_le_sum hterm).trans_eq (htele M hle)
    have hG₀_pos : (0 : ℝ) < (G₀ : ℝ) := by exact_mod_cast (show 0 < G₀ by omega)
    have hGm1_pos : (0 : ℝ) < ((G₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < G₀ - 1 by omega)
    have hhalf : (1 : ℝ) / ((G₀ - 1 : ℕ) : ℝ) ≤ 2 / (G₀ : ℝ) := by
      rw [div_le_div_iff₀ hGm1_pos hG₀_pos]
      have : G₀ ≤ 2 * (G₀ - 1) := by omega
      have hR : (G₀ : ℝ) ≤ 2 * ((G₀ - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hM_nn : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith

/-- Eventually, for all sufficiently large `n : ℕ`, any polylog divided by a positive power of `n`
is arbitrarily small. -/
lemma eventually_rpow_mul_log_pow_le {α : ℝ} (hα : 0 < α) (k : ℕ) {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-α) * (Real.log (n : ℝ)) ^ k ≤ ε := by
  have hlo := isLittleO_log_rpow_rpow_atTop (k : ℝ) hα
  have hlim : Filter.Tendsto (fun x : ℝ => x ^ (-α) * (Real.log x) ^ k) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h1 := (Asymptotics.isLittleO_iff.mp hlo) (half_pos hδ)
    filter_upwards [h1, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
        abs_of_nonneg (pow_nonneg hlog_nn k)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog_nn _),
        abs_of_pos (Real.rpow_pos_of_pos hx0 _), Real.rpow_natCast] at hx
    have hmul := mul_le_mul_of_nonneg_left hx (Real.rpow_pos_of_pos hx0 (-α)).le
    have hcancel : x ^ (-α) * (δ / 2 * x ^ α) = δ / 2 := by
      calc x ^ (-α) * (δ / 2 * x ^ α) = δ / 2 * (x ^ (-α) * x ^ α) := by ring
        _ = δ / 2 * x ^ (-α + α) := by rw [← Real.rpow_add hx0]
        _ = δ / 2 := by simp
    linarith
  have htot : Filter.Tendsto (fun x : ℝ => C * x ^ (-α) * (Real.log x) ^ k) Filter.atTop (nhds 0) := by
    simpa [mul_assoc] using hlim.const_mul C
  have hnat : Filter.Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-α) * (Real.log (n : ℝ)) ^ k) Filter.atTop (nhds 0) :=
    htot.comp tendsto_natCast_atTop_atTop
  have hev := (tendsto_order.mp hnat).2 ε hε
  filter_upwards [hev] with n hn
  exact hn.le

/-- Eventually, for all sufficiently large `n : ℕ`, `C / (Nat.log 2 (n + 2))^k ≤ ε`. -/
lemma eventually_div_natLog_pow_le (k : ℕ) (hk : 1 ≤ k) {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, C / ((Nat.log 2 (n + 2) : ℝ) ^ k) ≤ ε := by
  have hlog_tend : Filter.Tendsto (fun n : ℕ => (Nat.log 2 (n + 2) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨2 ^ (⌈max b 0⌉₊), fun n hn => ?_⟩
    have h1 : ⌈max b 0⌉₊ ≤ Nat.log 2 (n + 2) :=
      Nat.le_log_of_pow_le (by norm_num) (hn.trans (by omega))
    have h2 : b ≤ (⌈max b 0⌉₊ : ℝ) := (le_max_left b 0).trans (Nat.le_ceil _)
    exact h2.trans (by exact_mod_cast h1)
  have hpow_tend : Filter.Tendsto (fun n : ℕ => (Nat.log 2 (n + 2) : ℝ) ^ k) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by omega : k ≠ 0)).comp hlog_tend
  have hdiv_tend : Filter.Tendsto (fun n : ℕ => C / ((Nat.log 2 (n + 2) : ℝ) ^ k)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow_tend
  have hev := (tendsto_order.mp hdiv_tend).2 ε hε
  filter_upwards [hev] with n hn
  exact hn.le

/-- Asymptotic growth comparison for `Nat.log 2 (n + 2)` vs `Real.log n`. -/
lemma eventually_natLog_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) + 1 ≤ (Nat.log 2 (n + 2) : ℝ) ∧
      (Nat.log 2 (n + 2) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
  -- Use Real.log 2 ∈ (1/2, 3/4) (actually 0.6931 ∈ (0.6, 0.7))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    -- exp(3/4) > 1 + 3/4 + (3/4)^2/2 = 1 + 3/4 + 9/32 = 65/32 > 2
    have h1 : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have := Real.log_lt_log (by norm_num) h1
    rwa [Real.log_exp] at this
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    -- exp(1/2) < 2 since (exp(1/2))^2 = exp 1 < 4 (exp 1 < 2.72 < 4 via Real.exp_one_lt_d9)
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  filter_upwards [Filter.eventually_ge_atTop (1000 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_ge : (6 : ℝ) ≤ Real.log (n : ℝ) := by
    have hexp6 : Real.exp 6 < (1000 : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h6]
      calc Real.exp 1 ^ 6 < 3 ^ 6 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ = 729 := by norm_num
        _ < 1000 := by norm_num
    have h2 : Real.exp 6 < (n : ℝ) := lt_of_lt_of_le hexp6 (by exact_mod_cast hn)
    have h3 := Real.log_lt_log (Real.exp_pos 6) h2
    rw [Real.log_exp] at h3
    exact h3.le
  set L := Nat.log 2 (n + 2)
  constructor
  · have hlt : n + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
    have hltR : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
      have : (n : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact this.trans (by exact_mod_cast hlt)
    have hlog := Real.log_lt_log hn_pos hltR
    rw [Real.log_pow] at hlog
    push_cast at hlog
    nlinarith
  · have hle : 2 ^ L ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hleR : (2 : ℝ) ^ L ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith [show (1000 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
        have := Real.rpow_le_rpow (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hsq : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have h3 : 2 * (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right h2 hn_pos.le
      exact (show (2 : ℝ) ^ L ≤ ((n + 2 : ℕ) : ℝ) by exact_mod_cast hle).trans (h1.trans h3)
    have hlog := Real.log_le_log (by positivity) hleR
    rw [Real.log_pow, Real.log_rpow hn_pos] at hlog
    nlinarith

end
end F2Ae58Step45

-- === part8b_glue.lean ===
-- Section 8b: Step 4 (Dyadic cell assembly) and Step 5 (Final theorem)
-- Designed to sit inside the unified file after Parts 1-8 (sharing definitions & namespaces).

namespace F2Ae58Final
open F2Ae58Common

open scoped BigOperators ArithmeticFunction.Moebius Classical
open Finset MeasureTheory Complex
open F2Ae58Part1 F2Ae58Part2 F2Ae58Part3 F2Ae58Part4 F2Ae58Part5 F2Ae58Part5b F2Ae58Part5c F2Ae58Part6 F2Ae58Assembly F2Ae58Step2 F2Ae58Step45

noncomputable section

/-- Predicate collecting all elementary large-`n` inequalities needed for Step 4 and Step 5. -/
structure GoodN (n : ℕ) : Prop where
  hn_ge : 10 ^ 12 ≤ n
  hH_pos : 1 ≤ ae_x5 n
  hx2_le_sqrt : ae_x2 n ≤ n.sqrt
  hx3_le_sqrt : ae_x3 n ≤ n.sqrt
  hQ_pos : 1 ≤ ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  h2Q_lt_sqrt : 2 * ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < n.sqrt
  hx2_lb : (n : ℝ) ^ (1 / 16 : ℝ) / 2 ≤ (ae_x2 n : ℝ)
  hx2_ub : (ae_x2 n : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ)
  hx3_ub : (ae_x3 n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)
  hQ_ub : (⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ)
  hH_ub : (ae_x5 n : ℝ) ≤ (n : ℝ) ^ (5 / 8 : ℝ)
  hL_ge_log : Real.log (n : ℝ) + 1 ≤ (Nat.log 2 (n + 2) : ℝ)
  hL_le_3log : (Nat.log 2 (n + 2) : ℝ) ≤ 3 * Real.log (n : ℝ)
  hL_ge_30 : 30 ≤ Nat.log 2 (n + 2)
  hG0_ge2 : (2 : ℝ) ≤ ((n : ℝ) ^ (1 / 16 : ℝ) / 4) / (n : ℝ) ^ (1 / 30 : ℝ)

lemma eventually_GoodN : ∀ᶠ n : ℕ in Filter.atTop, GoodN n := by
  have hlog := eventually_natLog_bounds
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, (8 : ℝ) ≤ (n : ℝ) ^ (7 / 240 : ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (7 / 240 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop 8] with n hn using hn
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 16 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop 4] with n hn using hn
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, 3 * (n : ℝ) ^ (1 / 3 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 6 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_gt_atTop 3, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hmul : (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [hmul]
    exact mul_lt_mul_of_pos_right hn (Real.rpow_pos_of_pos hn_pos _)
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 12), hlog, h1, h2, h3] with n hn hL h7 h16 h13
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hsqrt_lb : (n : ℝ) ^ (1 / 2 : ℝ) - 1 < (n.sqrt : ℝ) := by
    have hlt := Nat.lt_succ_sqrt n
    have hltR : (n : ℝ) < ((n.sqrt + 1 : ℕ) : ℝ) ^ 2 := by
      have : n < (n.sqrt + 1) ^ 2 := by rw [sq]; exact hlt
      exact_mod_cast this
    have hsq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hns : (n : ℝ) ^ (1 / 2 : ℝ) < ((n.sqrt + 1 : ℕ) : ℝ) := by
      nlinarith [Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ), Nat.cast_nonneg (α := ℝ) (n.sqrt + 1)]
    push_cast at hns; linarith
  have hQ_ub : (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hx2_ub : (ae_x2 n : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  have hx3_ub : (ae_x3 n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hH_ub : (ae_x5 n : ℝ) ≤ (n : ℝ) ^ (5 / 8 : ℝ) := Nat.floor_le (by positivity)
  have h2Q_lt_sqrt : 2 * ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < n.sqrt := by
    have h1' : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hltR : ((2 * ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℕ) : ℝ) < (n.sqrt : ℝ) := by
      push_cast; linarith
    exact_mod_cast hltR
  have hx3_le_sqrt : ae_x3 n ≤ n.sqrt := by
    have hle : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hltR : (ae_x3 n : ℝ) < (n.sqrt : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      linarith
    exact le_of_lt (by exact_mod_cast hltR)
  have hx2_le_sqrt : ae_x2 n ≤ n.sqrt := by
    have hle : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hltR : (ae_x2 n : ℝ) ≤ (ae_x3 n : ℝ) + 1 := by
      have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 4 : ℝ))
      dsimp [ae_x3] at this ⊢; linarith
    have : ae_x2 n ≤ ae_x3 n := Nat.floor_mono hle
    exact this.trans hx3_le_sqrt
  have hx2_lb : (n : ℝ) ^ (1 / 16 : ℝ) / 2 ≤ (ae_x2 n : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 16 : ℝ))
    dsimp [ae_x2] at hlt ⊢; linarith
  have hG0 : (2 : ℝ) ≤ ((n : ℝ) ^ (1 / 16 : ℝ) / 4) / (n : ℝ) ^ (1 / 30 : ℝ) := by
    have hdiv : (n : ℝ) ^ (1 / 16 : ℝ) / (n : ℝ) ^ (1 / 30 : ℝ) = (n : ℝ) ^ (7 / 240 : ℝ) := by
      rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
    rw [div_div, mul_comm 4 _, ← div_div, hdiv]
    linarith
  have hH_pos : 1 ≤ ae_x5 n := by
    have h1' : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 8 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    exact Nat.le_floor h1'
  have hQ_pos : 1 ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := Nat.le_floor (Real.one_le_rpow hn_ge1 (by norm_num))
  have hL_ge_30 : 30 ≤ Nat.log 2 (n + 2) := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    have : 2 ^ 30 ≤ 10 ^ 12 := by norm_num
    omega
  exact ⟨hn, hH_pos, hx2_le_sqrt, hx3_le_sqrt, hQ_pos, h2Q_lt_sqrt, hx2_lb, hx2_ub, hx3_ub,
    hQ_ub, hH_ub, hL.1, hL.2, hL_ge_30, hG0⟩

private lemma step4_piece1_alg (n : ℕ) (hg : GoodN n)
    {Cdiv : ℝ} (hCdiv : 0 < Cdiv)
    {R D G₀ : ℕ}
    (hD_pos : (0 : ℝ) < (D : ℝ)) (hR_pos : (0 : ℝ) < (R : ℝ))
    (hD_lb_R : (n : ℝ) ^ (1 / 16 : ℝ) / 4 ≤ (D : ℝ))
    (hR_ub_R : (R : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (hG0_lb : (D : ℝ) / (2 * (n : ℝ) ^ (1 / 30 : ℝ)) ≤ (G₀ : ℝ))
    (h2D_div_G0_le : ((2 * D / G₀ : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 30 : ℝ))
    {ΔR : ℝ} (hΔR_pos : 0 < ΔR)
    (hΔR_ub : ΔR ≤ 256 * ((Nat.log 2 (n + 2) : ℝ) ^ 2) / ((R : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ))) :
    let H := ae_x5 n
    let L := Nat.log 2 (n + 2)
    let Cc : ℝ := Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ)
    (2 * ΔR) * (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
      ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
      (((n : ℝ) / (D : ℝ)) * (L : ℝ) ^ 2) ≤
      (10 ^ 6 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 4) := by
  intro H L Cc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hg.hn_ge])
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [hg.hn_ge])
  have hCc_pos : 0 < Cc := by dsimp [Cc]; positivity
  have hCc3 : Cc ^ 3 ≤ 2 * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (1 / 2000 : ℝ) := by
    dsimp [Cc]
    rw [mul_pow, Real.mul_rpow (by norm_num) hn_pos.le, mul_pow,
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 10000 : ℝ)),
        ← Real.rpow_natCast ((n : ℝ) ^ (1 / 10000 : ℝ)),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hn_pos.le]
    have hC3 : Cdiv ^ 3 ≤ (Cdiv + 1) ^ 80 := by
      have h1 : Cdiv ≤ Cdiv + 1 := by linarith
      have h2 : 1 ≤ Cdiv + 1 := by linarith
      calc Cdiv ^ 3 ≤ (Cdiv + 1) ^ 3 := pow_le_pow_left₀ hCdiv.le h1 3
        _ ≤ (Cdiv + 1) ^ 80 := pow_le_pow_right₀ h2 (by norm_num)
    have h2p : (2 : ℝ) ^ ((1 / 10000 : ℝ) * (3 : ℕ)) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 / 10000 : ℝ) * (3 : ℕ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hnp : (n : ℝ) ^ ((1 / 10000 : ℝ) * (3 : ℕ)) ≤ (n : ℝ) ^ (1 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    calc Cdiv ^ 3 * ((2 : ℝ) ^ ((1 / 10000 : ℝ) * (3 : ℕ)) * (n : ℝ) ^ ((1 / 10000 : ℝ) * (3 : ℕ)))
        ≤ (Cdiv + 1) ^ 80 * (2 * (n : ℝ) ^ (1 / 2000 : ℝ)) :=
          mul_le_mul hC3 (mul_le_mul h2p hnp (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 2 * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (1 / 2000 : ℝ) := by
          set C80 : ℝ := (Cdiv + 1) ^ 80; ring
  have hRG0 : (R : ℝ) / (G₀ : ℝ) ≤ 8 * (n : ℝ) ^ (5 / 8 : ℝ) := by
    have h1 : (R : ℝ) / (G₀ : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / (((n : ℝ) ^ (1 / 16 : ℝ) / 4) / (2 * (n : ℝ) ^ (1 / 30 : ℝ))) := by
      have hG0_lb' : ((n : ℝ) ^ (1 / 16 : ℝ) / 4) / (2 * (n : ℝ) ^ (1 / 30 : ℝ)) ≤ (G₀ : ℝ) :=
        (div_le_div_of_nonneg_right hD_lb_R (by positivity)).trans hG0_lb
      exact div_le_div₀ (by positivity) hR_ub_R (by positivity) hG0_lb'
    have h2 : (n : ℝ) ^ (1 / 3 : ℝ) / (((n : ℝ) ^ (1 / 16 : ℝ) / 4) / (2 * (n : ℝ) ^ (1 / 30 : ℝ))) =
        8 * (n : ℝ) ^ (73 / 240 : ℝ) := by
      have hmul : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 30 : ℝ) / (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (73 / 240 : ℝ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]; congr 1; norm_num
      rw [← hmul]
      field_simp [(Real.rpow_pos_of_pos hn_pos (1 / 16 : ℝ)).ne', (Real.rpow_pos_of_pos hn_pos (1 / 30 : ℝ)).ne']; norm_num
    have h3 : (n : ℝ) ^ (73 / 240 : ℝ) ≤ (n : ℝ) ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    linarith
  have hHR : 2 * Real.pi * (H : ℝ) + 8 * ((R : ℝ) / (G₀ : ℝ)) ≤ 72 * (n : ℝ) ^ (5 / 8 : ℝ) := by
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hH8 : 2 * Real.pi * (H : ℝ) ≤ 8 * (n : ℝ) ^ (5 / 8 : ℝ) :=
      mul_le_mul hpi hg.hH_ub (Nat.cast_nonneg _) (by norm_num)
    linarith
  have hexp_comb : (n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) =
      (n : ℝ) ^ (119 / 120 : ℝ) := by
    have hdiv : (n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 - 2 / 3 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      exact (Real.rpow_sub hn_pos 1 (2 / 3)).symm
    rw [hdiv, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1; norm_num
  have hsimp : (2 * ΔR) * (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
      ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
      (((n : ℝ) / (D : ℝ)) * (L : ℝ) ^ 2) ≤
      (512 * (L : ℝ) ^ 2 / ((R : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ))) *
      (Cc ^ 3 * (4 * (n : ℝ) ^ (1 / 30 : ℝ))) *
      (2 * (R : ℝ) * (n : ℝ) * (72 * (n : ℝ) ^ (5 / 8 : ℝ))) * (L : ℝ) ^ 2 := by
    have h1 : 2 * ΔR ≤ 512 * (L : ℝ) ^ 2 / ((R : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
      calc 2 * ΔR ≤ 2 * (256 * (L : ℝ) ^ 2 / ((R : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hΔR_ub (by norm_num)
        _ = _ := by ring
    have h2 : Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2 ≤ Cc ^ 3 * (4 * (n : ℝ) ^ (1 / 30 : ℝ)) := by
      have hCc_eq : Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2 = Cc ^ 3 * ((2 * D / G₀ : ℕ) : ℝ) := by ring
      rw [hCc_eq]
      exact mul_le_mul_of_nonneg_left h2D_div_G0_le (pow_nonneg hCc_pos.le 3)
    have h3 : ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) * ((n : ℝ) / (D : ℝ)) ≤
        2 * (R : ℝ) * (n : ℝ) * (72 * (n : ℝ) ^ (5 / 8 : ℝ)) := by
      have hDcancel : ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) * ((n : ℝ) / (D : ℝ)) =
          2 * (R : ℝ) * (n : ℝ) * (2 * Real.pi * (H : ℝ) + 8 * ((R : ℝ) / (G₀ : ℝ))) := by
        field_simp [hD_pos.ne']
      rw [hDcancel]
      exact mul_le_mul_of_nonneg_left hHR (by positivity)
    have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
    have h1234 := mul_le_mul_of_nonneg_right h123 (sq_nonneg (L : ℝ))
    simpa only [mul_assoc] using h1234
  refine hsimp.trans ?_
  have hcancel_R : (512 * (L : ℝ) ^ 2 / ((R : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ))) *
      (Cc ^ 3 * (4 * (n : ℝ) ^ (1 / 30 : ℝ))) *
      (2 * (R : ℝ) * (n : ℝ) * (72 * (n : ℝ) ^ (5 / 8 : ℝ))) * (L : ℝ) ^ 2 =
      294912 * Cc ^ 3 * ((n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 30 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ)) * (L : ℝ) ^ 4 := by
    field_simp [hR_pos.ne']; ring
  rw [hcancel_R, hexp_comb]
  have hexp_sum : (n : ℝ) ^ (1 / 2000 : ℝ) * (n : ℝ) ^ (119 / 120 : ℝ) = (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc 294912 * Cc ^ 3 * (n : ℝ) ^ (119 / 120 : ℝ) * (L : ℝ) ^ 4
      ≤ 294912 * (2 * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (1 / 2000 : ℝ)) * (n : ℝ) ^ (119 / 120 : ℝ) * (L : ℝ) ^ 4 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCc3 (by norm_num)) (by positivity)) (by positivity)
    _ = 589824 * (Cdiv + 1) ^ 80 * ((n : ℝ) ^ (1 / 2000 : ℝ) * (n : ℝ) ^ (119 / 120 : ℝ)) * (L : ℝ) ^ 4 := by
          set C80 : ℝ := (Cdiv + 1) ^ 80; ring
    _ = 589824 * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 4 := by rw [hexp_sum]
    _ ≤ (10 ^ 6 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 4 := by
        gcongr; norm_num

set_option maxHeartbeats 800000 in
private lemma step4_piece2_tail_j (n : ℕ) (hg : GoodN n)
    {Cdiv : ℝ} (hCdiv : 0 < Cdiv)
    (θ : ℝ)
    {R D G₀ j : ℕ} (hR1 : 1 ≤ R) (hD_pos_nat : 1 ≤ D) (hG0_ge1 : 1 ≤ G₀)
    (hD_pos : (0 : ℝ) < (D : ℝ)) (hR_pos : (0 : ℝ) < (R : ℝ))
    (hR_ub_R : (R : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    {ΔR M_j Δ' : ℝ}
    (hΔR_pos : 0 < ΔR)
    (hΔR_ub : ΔR ≤ 256 * ((Nat.log 2 (n + 2) : ℝ) ^ 2) / ((R : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)))
    (hΔR_lb : 256 * ((Nat.log 2 (n + 2) : ℝ) ^ 2) / (n : ℝ) ≤ ΔR)
    (hMj_pos : 0 < M_j)
    (hM_ge : (n : ℝ) / (2 * (Nat.log 2 (n + 2) : ℝ) ^ 20) ≤ M_j)
    (hΔ'_def : Δ' = max ΔR (4 / M_j))
    (hΔ'_ge : 4 / M_j ≤ Δ') (hΔ'_pos : 0 < Δ')
    (hCc_d : ∀ d ∈ (decoupledD n j).filter (fun d => D < d ∧ d ≤ 2 * D),
      ‖ae_c n d‖ ≤ Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ))
    (hCc_q : ∀ q ∈ Finset.Ico R (2 * R),
      (q.divisors.card : ℝ) ≤ Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ))
    (hg_sum_bd : ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
        (g : ℝ) * (Real.pi * (ae_x5 n : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) * ((2 * D / g : ℕ) : ℝ) ≤
      (2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (ae_x5 n : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ)))
    (hinj_dp : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      ((((decoupledD n j).filter (fun d => D < d ∧ d ≤ 2 * D)) ×ˢ blockI n j : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)))
    (hsj_bd : ∀ m : ℕ, m ∈ (((decoupledD n j).filter (fun d => D < d ∧ d ≤ 2 * D)) ×ˢ blockI n j).image (fun x : ℕ × ℕ => x.1 * x.2) →
      M_j ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * M_j) :
    let H := ae_x5 n
    let L := Nat.log 2 (n + 2)
    let Cc : ℝ := Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ)
    let J_grid : ℕ := L ^ 20
    let SD_j := (decoupledD n j).filter (fun d => D < d ∧ d ≤ 2 * D)
    let s_j : Finset ℕ := (SD_j ×ˢ blockI n j).image (fun x : ℕ × ℕ => x.1 * x.2)
    let I_qa : Finset (Σ q : ℕ, ℕ) := (Finset.Ico R (2 * R)).sigma (fun q => (Finset.range q).filter (fun a => a.Coprime q))
    let α_qa : (Σ q : ℕ, ℕ) → ℕ → ℂ := fun qa m =>
      ∑ x ∈ (SD_j ×ˢ blockI n j).filter (fun x => x.1 * x.2 = m ∧ Nat.gcd x.1 qa.1 < G₀),
        ae_c n x.1 * ae_b θ x.2 * Ex (((x.1 * x.2 : ℕ) : ℝ) * ((qa.2 : ℝ) / (qa.1 : ℝ)))
    let h' : ℝ := 1 / (2 * Real.pi * Δ')
    let T_j : ℝ := Real.pi * (J_grid : ℝ) * M_j * Δ'
    let v_tail : ℝ → ℝ := fun x =>
      Real.exp (Real.log x + (⌊T_j * (Real.log (x + h') - Real.log x)⌋₊ : ℝ) / T_j)
    (32 * Real.pi ^ 2 * Δ' ^ 2) *
      ∫ x in Set.Icc (M_j / 2) (4 * M_j),
        ∑ qa ∈ I_qa, ‖F2Ae58Common.addSeg s_j (α_qa qa) (v_tail x) (x + h')‖ ^ 2 ≤
    (((10 ^ 7 : ℝ) / ((L : ℝ) ^ 40) + (10 ^ 7 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ))) *
      (∑ d ∈ SD_j, ‖ae_c n d‖ ^ 2) * (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2)) +
    (2500 * ((2 * ΔR) * (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
      ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
      (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2))) := by
  intro H L Cc J_grid SD_j_loc s_j I_qa α_qa h' T_j v_tail
  let SD_j : ℕ → Finset ℕ := fun _ => SD_j_loc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hg.hn_ge])
  have hL_ge30 : (30 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg.hL_ge_30
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hCc_pos : 0 < Cc := by dsimp [Cc]; positivity
  have hJgrid1 : 1 ≤ J_grid := one_le_pow₀ (by have := hg.hL_ge_30; omega)
  have hTj_pos : 0 < T_j := by dsimp [T_j]; positivity
  have hCc_d_loc : ∀ j', j' = j → ∀ d ∈ SD_j j', ‖ae_c n d‖ ≤ Cc := fun _ _ => hCc_d
  set L_tail : ℝ := 10 / (Real.pi * (J_grid : ℝ) * Δ')
  have hLtail_pos : 0 < L_tail := by dsimp [L_tail]; positivity
  -- Define c_full m (all pairs in SD_j j × blockI n j) and split α_qa = c_full * Ex - c_large * Ex
  let c_full : ℕ → ℂ := fun m =>
    ∑ x ∈ (SD_j j ×ˢ blockI n j).filter (fun x => x.1 * x.2 = m), ae_c n x.1 * ae_b θ x.2
  have hcfull_sq : ∑ m ∈ s_j, ‖c_full m‖ ^ 2 = (∑ d ∈ SD_j j, ‖ae_c n d‖ ^ 2) * (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) := by
    dsimp [s_j]
    rw [Finset.sum_image hinj_dp]
    have hval : ∀ x ∈ SD_j j ×ˢ blockI n j, ‖c_full (x.1 * x.2)‖ ^ 2 = ‖ae_c n x.1‖ ^ 2 * ‖ae_b θ x.2‖ ^ 2 := by
      intro x hx
      dsimp [c_full]
      rw [Finset.sum_eq_single x]
      · rw [norm_mul, mul_pow]
      · intro y hy hne; exfalso; exact hne (hinj_dp (Finset.mem_filter.mp hy).1 hx (Finset.mem_filter.mp hy).2)
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨hx, rfl⟩)
    rw [Finset.sum_congr rfl hval, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
  -- Pointwise at x: split addSeg s_j (α_qa qa) into full (1) minus large (gcd ≥ G₀)
  let Tail1 : ℝ → ℝ := fun x =>
    ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖∑ m ∈ s_j.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
        c_full m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2
  let TailL : ℝ → ℝ := fun x =>
    ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖∑ d ∈ (SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q),
        ae_c n d * ∑ p ∈ blockI n j,
          (if v_tail x < ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ x + h' then ae_b θ p else 0) *
          Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2
  have hsplit_tail : ∀ x : ℝ,
      (∑ qa ∈ I_qa, ‖F2Ae58Common.addSeg s_j (α_qa qa) (v_tail x) (x + h')‖ ^ 2) ≤
      2 * Tail1 x + 2 * TailL x := by
    intro x; dsimp [I_qa, Tail1, TailL]; rw [Finset.sum_sigma, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    -- Show addSeg (α_qa) = (full sum) - (large sum)
    have hsub_eq : F2Ae58Common.addSeg s_j (α_qa ⟨q, a⟩) (v_tail x) (x + h') =
        (∑ m ∈ s_j.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
          c_full m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))) -
        (∑ d ∈ (SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q),
          ae_c n d * ∑ p ∈ blockI n j,
            (if v_tail x < ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ x + h' then ae_b θ p else 0) *
            Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))) := by
      -- Rewrite all 3 sums over (SD_j j × blockI n j).filter (v_tail x < x.1 * x.2 ≤ x + h')
      have hA : F2Ae58Common.addSeg s_j (α_qa ⟨q, a⟩) (v_tail x) (x + h') =
          ∑ z ∈ (SD_j j ×ˢ blockI n j).filter (fun z => v_tail x < ((z.1 * z.2 : ℕ) : ℝ) ∧ ((z.1 * z.2 : ℕ) : ℝ) ≤ x + h' ∧ Nat.gcd z.1 q < G₀),
            ae_c n z.1 * ae_b θ z.2 * Ex (((z.1 * z.2 : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) := by
        dsimp [F2Ae58Common.addSeg, α_qa]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ => z.1 * z.2)
          (t := s_j.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'))
          (fun z hz => by
            obtain ⟨hzp, h1, h2, _⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, hzp, rfl⟩, h1, h2⟩)]
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hm
        congr 1; ext z; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hzp, rfl, hlt⟩; exact ⟨⟨hzp, h1, h2, hlt⟩, rfl⟩
        · rintro ⟨⟨hzp, _, _, hlt⟩, rfl⟩; exact ⟨hzp, rfl, hlt⟩
      have hB : (∑ m ∈ s_j.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
            c_full m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))) =
          ∑ z ∈ (SD_j j ×ˢ blockI n j).filter (fun z => v_tail x < ((z.1 * z.2 : ℕ) : ℝ) ∧ ((z.1 * z.2 : ℕ) : ℝ) ≤ x + h'),
            ae_c n z.1 * ae_b θ z.2 * Ex (((z.1 * z.2 : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) := by
        dsimp [c_full]
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ => z.1 * z.2)
          (t := s_j.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'))
          (fun z hz => by
            obtain ⟨hzp, h1, h2⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, hzp, rfl⟩, h1, h2⟩)]
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hm
        have hfeq : (SD_j j ×ˢ blockI n j).filter (fun z => z.1 * z.2 = m) =
            ((SD_j j ×ˢ blockI n j).filter (fun z => v_tail x < ((z.1 * z.2 : ℕ) : ℝ) ∧ ((z.1 * z.2 : ℕ) : ℝ) ≤ x + h')).filter
              (fun z => z.1 * z.2 = m) := by
          ext z; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hzp, rfl⟩; exact ⟨⟨hzp, h1, h2⟩, rfl⟩
          · rintro ⟨⟨hzp, _, _⟩, rfl⟩; exact ⟨hzp, rfl⟩
        rw [hfeq]
        refine Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
      have hC : (∑ d ∈ (SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q),
            ae_c n d * ∑ p ∈ blockI n j,
              (if v_tail x < ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ x + h' then ae_b θ p else 0) *
              Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))) =
          ∑ z ∈ (SD_j j ×ˢ blockI n j).filter (fun z => v_tail x < ((z.1 * z.2 : ℕ) : ℝ) ∧ ((z.1 * z.2 : ℕ) : ℝ) ≤ x + h' ∧ G₀ ≤ Nat.gcd z.1 q),
            ae_c n z.1 * ae_b θ z.2 * Ex (((z.1 * z.2 : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) := by
        rw [Finset.sum_filter]
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hg : G₀ ≤ Nat.gcd d q
        · simp only [if_pos hg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by
            by_cases hw : v_tail x < ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ x + h'
            · have h1 : v_tail x < ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ x + h' ∧ G₀ ≤ Nat.gcd d q :=
                ⟨hw.1, hw.2, hg⟩
              rw [if_pos hw, if_pos h1]; ring
            · have h1 : ¬ (v_tail x < ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ x + h' ∧ G₀ ≤ Nat.gcd d q) :=
                fun h => hw ⟨h.1, h.2.1⟩
              rw [if_neg hw, if_neg h1, zero_mul, mul_zero]
        · simp only [if_neg hg, zero_mul, Finset.sum_const_zero]
          symm; refine Finset.sum_eq_zero fun p _ => by
            rw [if_neg (fun h => hg h.2.2)]
      rw [hA, hB, hC, eq_sub_iff_add_eq, ← Finset.sum_union]
      · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hz, h1, h2, _⟩ | ⟨hz, h1, h2, _⟩) <;> exact ⟨hz, h1, h2⟩
        · rintro ⟨hz, h1, h2⟩
          rcases lt_or_ge (Nat.gcd z.1 q) G₀ with hlt | hge
          · exact Or.inl ⟨hz, h1, h2, hlt⟩
          · exact Or.inr ⟨hz, h1, h2, hge⟩
      · rw [Finset.disjoint_filter]; intro z _ h1 h2; omega
    rw [hsub_eq]
    set U := ∑ m ∈ s_j.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'), c_full m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))
    set V := ∑ d ∈ (SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q), ae_c n d * ∑ p ∈ blockI n j,
      (if v_tail x < ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ x + h' then ae_b θ p else 0) *
      Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))
    have htri := norm_sub_le U V
    nlinarith [sq_nonneg (‖U‖ - ‖V‖), norm_nonneg (U - V)]
  -- Bound ∫ Tail1 via tail_one_large_sieve_bound
  have hsj_bd' : ∀ m ∈ s_j, M_j ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * M_j := hsj_bd
  have hTail1_int := tail_one_large_sieve_bound R hR1 s_j hMj_pos hsj_bd' hΔ'_ge J_grid hJgrid1 c_full
  rw [hcfull_sq] at hTail1_int
  -- Bound ∫ TailL via large_g_pointwise_bound + ∫_x 1_{x+h'-L_tail < m ≤ x+h'} dx = L_tail
  have hTailL_int : ∫ x in Set.Icc (M_j / 2) (4 * M_j), TailL x ≤
      L_tail * ((Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
        ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
        (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2)) := by
    -- Pointwise at x ∈ Icc (M_j/2) (4*M_j), (x+h') - v_tail x < L_tail
    have hdiff_x : ∀ x ∈ Set.Icc (M_j / 2) (4 * M_j), x + h' - L_tail < v_tail x := by
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hT_ge : 4 * Real.pi ≤ T_j := by
        dsimp [T_j]
        have hmul : 4 ≤ M_j * Δ' := by have := (div_le_iff₀ hMj_pos).mp hΔ'_ge; linarith
        have hJ1 : (1 : ℝ) ≤ (J_grid : ℝ) := by exact_mod_cast hJgrid1
        calc 4 * Real.pi = Real.pi * 1 * 4 := by ring
          _ ≤ Real.pi * (J_grid : ℝ) * (M_j * Δ') :=
              mul_le_mul (mul_le_mul_of_nonneg_left hJ1 Real.pi_pos.le) hmul (by norm_num) (by positivity)
          _ = Real.pi * (J_grid : ℝ) * M_j * Δ' := by ring
      have hexp_sub : Real.exp (1 / T_j) - 1 ≤ 2 / T_j := by
        have hz_le : 1 / T_j ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hTj_pos (by norm_num)]; linarith [Real.pi_gt_three]
        have h1 : 1 - 1 / T_j ≤ Real.exp (-(1 / T_j)) := by linarith [Real.add_one_le_exp (-(1 / T_j))]
        have h2 : 0 < 1 - 1 / T_j := by linarith
        have h3 : Real.exp (1 / T_j) ≤ (1 - 1 / T_j)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ h2]
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / T_j)).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          linarith
        have h4 : (1 - 1 / T_j)⁻¹ ≤ 1 + 2 / T_j := by
          rw [inv_le_iff_one_le_mul₀' h2]
          have hprod : (1 + 2 / T_j) * (1 - 1 / T_j) = 1 + (1 / T_j) * (1 - 2 * (1 / T_j)) := by ring
          have hnn : 0 ≤ (1 / T_j) * (1 - 2 * (1 / T_j)) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
        linarith
      have hh'_le : h' ≤ M_j / 2 := by
        dsimp [h']
        have hmul : 4 ≤ M_j * Δ' := by have := (div_le_iff₀ hMj_pos).mp hΔ'_ge; linarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (24 : ℝ) ≤ 2 * Real.pi * (M_j * Δ') := by
          calc (24 : ℝ) = 2 * 3 * 4 := by norm_num
            _ ≤ 2 * Real.pi * (M_j * Δ') :=
                mul_le_mul (by linarith [Real.pi_gt_three]) hmul (by norm_num) (by positivity)
        linarith
      have hv_le : v_tail x ≤ x + h' := by
        dsimp [v_tail]
        have hlog_ge : Real.log x ≤ Real.log (x + h') := Real.log_le_log hx_pos (by dsimp [h']; linarith [show 0 < 1 / (2 * Real.pi * Δ') by positivity])
        have hk := Nat.floor_le (mul_nonneg hTj_pos.le (sub_nonneg.mpr hlog_ge))
        have h1 : Real.log x + (⌊T_j * (Real.log (x + h') - Real.log x)⌋₊ : ℝ) / T_j ≤ Real.log (x + h') := by
          have := div_le_div_of_nonneg_right hk hTj_pos.le
          rw [mul_div_cancel_left₀ _ hTj_pos.ne'] at this; linarith
        have := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log (by dsimp [h']; positivity)] at this
      have hw_lt : x + h' < v_tail x * Real.exp (1 / T_j) := by
        dsimp [v_tail]; rw [← Real.exp_add]
        have hk := Nat.lt_floor_add_one (T_j * (Real.log (x + h') - Real.log x))
        have h1 : Real.log (x + h') < Real.log x + (⌊T_j * (Real.log (x + h') - Real.log x)⌋₊ : ℝ) / T_j + 1 / T_j := by
          have := div_lt_div_of_pos_right hk hTj_pos
          rw [mul_div_cancel_left₀ _ hTj_pos.ne', add_div] at this; linarith
        have := Real.exp_lt_exp.mpr h1
        rwa [Real.exp_log (by dsimp [h']; positivity)] at this
      have h1 : v_tail x * (Real.exp (1 / T_j) - 1) ≤ (5 * M_j) * (2 / T_j) :=
        mul_le_mul (by linarith [hx.2, hh'_le]) hexp_sub
          (by linarith [Real.add_one_le_exp (1 / T_j), show (0 : ℝ) ≤ 1 / T_j by positivity]) (by positivity)
      have h2 : (5 * M_j) * (2 / T_j) = L_tail := by
        dsimp [T_j, L_tail]; field_simp [Real.pi_pos.ne', (show (0 : ℝ) < J_grid by positivity).ne', hMj_pos.ne', hΔ'_pos.ne']; ring
      linarith
    have hSP_sub : blockI n j ⊆ Finset.Ico (j * H + 1) (j * H + 1 + H) := by
      intro p hp; obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
      dsimp only [H]
      exact Finset.mem_Ico.mpr ⟨by omega, by nlinarith⟩
    have hpt_L : ∀ x ∈ Set.Icc (M_j / 2) (4 * M_j),
        TailL x ≤ (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
          ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
            (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) *
              ∑ d₁ ∈ Finset.Icc 1 (2 * D / g), ∑ p ∈ blockI n j,
                (if x + h' - L_tail < (((g * d₁) * p : ℕ) : ℝ) ∧ (((g * d₁) * p : ℕ) : ℝ) ≤ x + h' then ‖ae_b θ p‖ ^ 2 else 0) := by
      intro x hx
      have hdx := hdiff_x x hx
      let wx : ℕ → ℕ → ℂ := fun d p =>
        if v_tail x < ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ x + h' then ae_b θ p else 0
      have hlg := large_g_pointwise_bound R D G₀ (j * H + 1) H hR1 hD_pos_nat hG0_ge1
        (SD_j j) (fun d hd => (Finset.mem_filter.mp hd).2) (blockI n j) hSP_sub
        (ae_c n) hCc_pos.le hCc_pos.le (hCc_d) hCc_q totient_mul_le wx
      refine hlg.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun p _ => ?_) (by positivity)) (by positivity))
      dsimp [wx]
      by_cases h1 : v_tail x < (((g * d₁) * p : ℕ) : ℝ) ∧ (((g * d₁) * p : ℕ) : ℝ) ≤ x + h'
      · rw [if_pos h1, if_pos ⟨by linarith [h1.1], h1.2⟩]
      · rw [if_neg h1, norm_zero, zero_pow two_ne_zero]; split_ifs <;> positivity
    -- Integrate hpt_L over x ∈ Icc (M_j/2) (4*M_j) ≤ ∫_ℝ
    have hint_ind : ∀ m : ℕ, ∀ c_r : ℝ,
        Integrable (fun x : ℝ => if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then c_r else 0) ∧
        (∫ x : ℝ, (if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then c_r else 0)) = L_tail * c_r := by
      intro m c_r
      have heq : (fun x : ℝ => if x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then c_r else 0) =
          (Set.Ico ((m : ℝ) - h') ((m : ℝ) - h' + L_tail)).indicator (fun _ => c_r) := by
        ext x; have hiff : (x + h' - L_tail < (m : ℝ) ∧ (m : ℝ) ≤ x + h') ↔
            x ∈ Set.Ico ((m : ℝ) - h') ((m : ℝ) - h' + L_tail) := by
          rw [Set.mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        simp [Set.indicator_apply, hiff]
      rw [heq]
      refine ⟨(integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (hs := measure_Ico_lt_top.ne)), ?_⟩
      rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
      ring
    have hint_TL : IntegrableOn TailL (Set.Icc (M_j / 2) (4 * M_j)) := by
      have hmeas_vt : Measurable v_tail := by
        dsimp [v_tail]
        have hlog1 : Measurable (fun x : ℝ => Real.log x) := Real.measurable_log
        have hlog2 : Measurable (fun x : ℝ => Real.log (x + h')) := Real.measurable_log.comp (measurable_id.add_const h')
        have hfl : Measurable (fun x : ℝ => (⌊T_j * (Real.log (x + h') - Real.log x)⌋₊ : ℝ)) :=
          measurable_from_top.comp (Nat.measurable_floor.comp (measurable_const.mul (hlog2.sub hlog1)))
        exact Real.measurable_exp.comp (hlog1.add (hfl.div_const T_j))
      refine integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => ?_
      have hmeas : Measurable (fun x => ‖∑ d ∈ (SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q),
          ae_c n d * ∑ p ∈ blockI n j,
            (if v_tail x < ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ x + h' then ae_b θ p else 0) *
            Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) := by
        refine ((Finset.measurable_sum _ fun d _ => measurable_const.mul (Finset.measurable_sum _ fun p _ =>
          (Measurable.ite ((measurableSet_lt hmeas_vt measurable_const).inter
            (measurableSet_le measurable_const (measurable_id.add_const h')))
            measurable_const measurable_const).mul measurable_const)).norm).pow_const 2
      set M_bd : ℝ := (∑ d ∈ SD_j j, ‖ae_c n d‖ * ∑ p ∈ blockI n j, ‖ae_b θ p‖) ^ 2
      refine (integrableOn_const (C := M_bd) (hs := measure_Icc_lt_top.ne)).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun d _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)))
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)) (norm_nonneg _)
      rw [norm_mul, Conjectures.Goldbach.AnalyticLargeSieve_aux.norm_Ex, mul_one]; split_ifs <;> simp
    have hint_RHS_L : Integrable (fun x : ℝ => (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
        ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
          (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) *
            ∑ d₁ ∈ Finset.Icc 1 (2 * D / g), ∑ p ∈ blockI n j,
              (if x + h' - L_tail < (((g * d₁) * p : ℕ) : ℝ) ∧ (((g * d₁) * p : ℕ) : ℝ) ≤ x + h' then ‖ae_b θ p‖ ^ 2 else 0)) :=
      (integrable_finsetSum _ fun g _ => (integrable_finsetSum _ fun d₁ _ =>
        integrable_finsetSum _ fun p _ => (hint_ind ((g * d₁) * p) (‖ae_b θ p‖ ^ 2)).1).const_mul _).const_mul _
    calc ∫ x in Set.Icc (M_j / 2) (4 * M_j), TailL x
        ≤ ∫ x in Set.Icc (M_j / 2) (4 * M_j), (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
            ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
              (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) *
                ∑ d₁ ∈ Finset.Icc 1 (2 * D / g), ∑ p ∈ blockI n j,
                  (if x + h' - L_tail < (((g * d₁) * p : ℕ) : ℝ) ∧ (((g * d₁) * p : ℕ) : ℝ) ≤ x + h' then ‖ae_b θ p‖ ^ 2 else 0) :=
          setIntegral_mono_on hint_TL hint_RHS_L.integrableOn measurableSet_Icc hpt_L
      _ ≤ ∫ x : ℝ, (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
            ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
              (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) *
                ∑ d₁ ∈ Finset.Icc 1 (2 * D / g), ∑ p ∈ blockI n j,
                  (if x + h' - L_tail < (((g * d₁) * p : ℕ) : ℝ) ∧ (((g * d₁) * p : ℕ) : ℝ) ≤ x + h' then ‖ae_b θ p‖ ^ 2 else 0) :=
          setIntegral_le_integral hint_RHS_L (ae_of_all _ fun x => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)))
      _ = L_tail * ((Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
            (∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
              (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) * ((2 * D / g : ℕ) : ℝ)) *
            (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2)) := by
          rw [integral_const_mul, integral_finsetSum _ (fun g _ => (integrable_finsetSum _ fun d₁ _ =>
            integrable_finsetSum _ fun p _ => (hint_ind ((g * d₁) * p) (‖ae_b θ p‖ ^ 2)).1).const_mul _)]
          have heval : ∀ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
              ∫ x : ℝ, (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) *
                ∑ d₁ ∈ Finset.Icc 1 (2 * D / g), ∑ p ∈ blockI n j,
                  (if x + h' - L_tail < (((g * d₁) * p : ℕ) : ℝ) ∧ (((g * d₁) * p : ℕ) : ℝ) ≤ x + h' then ‖ae_b θ p‖ ^ 2 else 0) =
              L_tail * ((g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) * ((2 * D / g : ℕ) : ℝ) *
                ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) := by
            intro g _
            rw [integral_const_mul, integral_finsetSum _ (fun d₁ _ => integrable_finsetSum _ fun p _ =>
              (hint_ind ((g * d₁) * p) (‖ae_b θ p‖ ^ 2)).1)]
            have hinner : ∀ d₁ ∈ Finset.Icc 1 (2 * D / g),
                ∫ x : ℝ, ∑ p ∈ blockI n j,
                  (if x + h' - L_tail < (((g * d₁) * p : ℕ) : ℝ) ∧ (((g * d₁) * p : ℕ) : ℝ) ≤ x + h' then ‖ae_b θ p‖ ^ 2 else 0) =
                L_tail * ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2 := by
              intro d₁ _
              rw [integral_finsetSum _ (fun p _ => (hint_ind ((g * d₁) * p) (‖ae_b θ p‖ ^ 2)).1)]
              simp_rw [(hint_ind _ _).2, ← Finset.mul_sum]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
          rw [Finset.sum_congr rfl heval, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ L_tail * ((Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
            ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
            (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hg_sum_bd (by positivity))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hLtail_pos.le
  -- Combine Tail1 and TailL bounds
  have hint_lhs_tail : IntegrableOn (fun x => ∑ qa ∈ I_qa, ‖F2Ae58Common.addSeg s_j (α_qa qa) (v_tail x) (x + h')‖ ^ 2)
      (Set.Icc (M_j / 2) (4 * M_j)) := by
    have hmeas_vt : Measurable v_tail := by
      dsimp [v_tail]
      have hlog1 : Measurable (fun x : ℝ => Real.log x) := Real.measurable_log
      have hlog2 : Measurable (fun x : ℝ => Real.log (x + h')) := Real.measurable_log.comp (measurable_id.add_const h')
      have hfl : Measurable (fun x : ℝ => (⌊T_j * (Real.log (x + h') - Real.log x)⌋₊ : ℝ)) :=
        measurable_from_top.comp (Nat.measurable_floor.comp (measurable_const.mul (hlog2.sub hlog1)))
      exact Real.measurable_exp.comp (hlog1.add (hfl.div_const T_j))
    refine integrable_finsetSum I_qa fun qa _ => ?_
    have hmeas : Measurable (fun x => ‖F2Ae58Common.addSeg s_j (α_qa qa) (v_tail x) (x + h')‖ ^ 2) := by
      have heq : (fun x => F2Ae58Common.addSeg s_j (α_qa qa) (v_tail x) (x + h')) =
          fun x => ∑ m ∈ s_j, (if v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then α_qa qa m else 0) := by
        ext x; dsimp [F2Ae58Common.addSeg]; rw [Finset.sum_filter]
      exact ((heq ▸ Finset.measurable_sum s_j fun m _ => Measurable.ite
        ((measurableSet_lt hmeas_vt measurable_const).inter (measurableSet_le measurable_const (measurable_id.add_const h')))
        measurable_const measurable_const).norm).pow_const 2
    refine (integrableOn_const (C := (∑ m ∈ s_j, ‖α_qa qa m‖) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    dsimp [F2Ae58Common.addSeg]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => norm_nonneg _))
  have hint_T1 : IntegrableOn Tail1 (Set.Icc (M_j / 2) (4 * M_j)) := by
    have hmeas_vt : Measurable v_tail := by
      dsimp [v_tail]
      have hlog1 : Measurable (fun x : ℝ => Real.log x) := Real.measurable_log
      have hlog2 : Measurable (fun x : ℝ => Real.log (x + h')) := Real.measurable_log.comp (measurable_id.add_const h')
      have hfl : Measurable (fun x : ℝ => (⌊T_j * (Real.log (x + h') - Real.log x)⌋₊ : ℝ)) :=
        measurable_from_top.comp (Nat.measurable_floor.comp (measurable_const.mul (hlog2.sub hlog1)))
      exact Real.measurable_exp.comp (hlog1.add (hfl.div_const T_j))
    refine integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => ?_
    have hmeas : Measurable (fun x => ‖∑ m ∈ s_j.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
        c_full m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) := by
      have heq : (fun x => ∑ m ∈ s_j.filter (fun m : ℕ => v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h'),
          c_full m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))) =
          fun x => ∑ m ∈ s_j, (if v_tail x < (m : ℝ) ∧ (m : ℝ) ≤ x + h' then c_full m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ))) else 0) := by
        ext x; rw [Finset.sum_filter]
      exact ((heq ▸ Finset.measurable_sum s_j fun m _ => Measurable.ite
        ((measurableSet_lt hmeas_vt measurable_const).inter (measurableSet_le measurable_const (measurable_id.add_const h')))
        measurable_const measurable_const).norm).pow_const 2
    refine (integrableOn_const (C := (∑ m ∈ s_j, ‖c_full m‖) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ s_j.filter _, ‖c_full m * Ex ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖
        = ∑ m ∈ s_j.filter _, ‖c_full m‖ := Finset.sum_congr rfl fun _ _ => by rw [norm_mul, Conjectures.Goldbach.AnalyticLargeSieve_aux.norm_Ex, mul_one]
      _ ≤ ∑ m ∈ s_j, ‖c_full m‖ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)
  have hint_TL2 : IntegrableOn TailL (Set.Icc (M_j / 2) (4 * M_j)) := by
    have hmeas_vt : Measurable v_tail := by
      dsimp [v_tail]
      have hlog1 : Measurable (fun x : ℝ => Real.log x) := Real.measurable_log
      have hlog2 : Measurable (fun x : ℝ => Real.log (x + h')) := Real.measurable_log.comp (measurable_id.add_const h')
      have hfl : Measurable (fun x : ℝ => (⌊T_j * (Real.log (x + h') - Real.log x)⌋₊ : ℝ)) :=
        measurable_from_top.comp (Nat.measurable_floor.comp (measurable_const.mul (hlog2.sub hlog1)))
      exact Real.measurable_exp.comp (hlog1.add (hfl.div_const T_j))
    refine integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => ?_
    have hmeas : Measurable (fun x => ‖∑ d ∈ (SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q),
        ae_c n d * ∑ p ∈ blockI n j,
          (if v_tail x < ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ x + h' then ae_b θ p else 0) *
          Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) := by
      refine ((Finset.measurable_sum _ fun d _ => measurable_const.mul (Finset.measurable_sum _ fun p _ =>
        (Measurable.ite ((measurableSet_lt hmeas_vt measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add_const h')))
          measurable_const measurable_const).mul measurable_const)).norm).pow_const 2
    set M_bd : ℝ := (∑ d ∈ SD_j j, ‖ae_c n d‖ * ∑ p ∈ blockI n j, ‖ae_b θ p‖) ^ 2
    refine (integrableOn_const (C := M_bd) (hs := measure_Icc_lt_top.ne)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun d _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)))
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)) (norm_nonneg _)
    rw [norm_mul, Conjectures.Goldbach.AnalyticLargeSieve_aux.norm_Ex, mul_one]; split_ifs <;> simp
  have hInt_split : (∫ x in Set.Icc (M_j / 2) (4 * M_j),
        ∑ qa ∈ I_qa, ‖F2Ae58Common.addSeg s_j (α_qa qa) (v_tail x) (x + h')‖ ^ 2) ≤
      2 * (∫ x in Set.Icc (M_j / 2) (4 * M_j), Tail1 x) +
      2 * (∫ x in Set.Icc (M_j / 2) (4 * M_j), TailL x) := by
    calc _ ≤ ∫ x in Set.Icc (M_j / 2) (4 * M_j), (2 * Tail1 x + 2 * TailL x) :=
          setIntegral_mono_on hint_lhs_tail ((hint_T1.const_mul 2).add (hint_TL2.const_mul 2))
            measurableSet_Icc (fun x _ => hsplit_tail x)
      _ = _ := by rw [integral_add (hint_T1.const_mul 2) (hint_TL2.const_mul 2), integral_const_mul, integral_const_mul]
  -- Algebraic simplification of 64 * π^2 * Δ'^2 * L_tail ≤ 2500 * (2 * ΔR) and Tail1 prefactor
  have hΔ'_ub : Δ' ≤ ΔR + 8 * ((L : ℝ) ^ 20) / (n : ℝ) := by
    rw [hΔ'_def]
    have h4M : 4 / M_j ≤ 8 * ((L : ℝ) ^ 20) / (n : ℝ) := by
      rw [div_le_div_iff₀ hMj_pos hn_pos]
      have := (div_le_iff₀ (show (0 : ℝ) < 2 * (L : ℝ) ^ 20 by positivity)).mp hM_ge
      linarith
    rcases max_choice ΔR (4 / M_j) with hmax | hmax <;> rw [hmax] <;> linarith [show 0 ≤ 8 * (L : ℝ) ^ 20 / (n : ℝ) by positivity]
  have hΔ'_div_J : Δ' / (J_grid : ℝ) ≤ 2 * ΔR := by
    have h1 : ΔR / (J_grid : ℝ) ≤ ΔR := div_le_self hΔR_pos.le (by exact_mod_cast hJgrid1)
    have h2 : (8 * ((L : ℝ) ^ 20) / (n : ℝ)) / (J_grid : ℝ) ≤ ΔR := by
      have hJeq : (J_grid : ℝ) = (L : ℝ) ^ 20 := by dsimp [J_grid]; push_cast; rfl
      rw [hJeq]
      have hsimp : (8 * (L : ℝ) ^ 20 / (n : ℝ)) / (L : ℝ) ^ 20 = 8 / (n : ℝ) := by
        field_simp [(pow_pos hL_pos 20).ne']
      rw [hsimp]
      have h8 : 8 / (n : ℝ) ≤ 256 * (L : ℝ) ^ 2 / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        nlinarith
      exact h8.trans hΔR_lb
    have h3 := div_le_div_of_nonneg_right hΔ'_ub (show (0 : ℝ) ≤ (J_grid : ℝ) by positivity)
    rw [add_div] at h3
    linarith
  have hTailL_pre : (32 * Real.pi ^ 2 * Δ' ^ 2) * (2 * L_tail) ≤ 2500 * (2 * ΔR) := by
    have heq : (32 * Real.pi ^ 2 * Δ' ^ 2) * (2 * L_tail) = 640 * Real.pi * (Δ' / (J_grid : ℝ)) := by
      dsimp [L_tail]; field_simp [Real.pi_pos.ne', (show (0 : ℝ) < (J_grid : ℝ) by positivity).ne', hΔ'_pos.ne']; ring
    rw [heq]
    have h640 : 640 * Real.pi ≤ 2500 := by linarith [Real.pi_lt_d2]
    exact mul_le_mul h640 hΔ'_div_J (by positivity) (by norm_num)
  have hTail1_pre : (32 * Real.pi ^ 2 * Δ' ^ 2) * (2 * ((Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) * L_tail)) ≤
      (10 ^ 7 : ℝ) / ((L : ℝ) ^ 40) + (10 ^ 7 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ)) := by
    have heq : (32 * Real.pi ^ 2 * Δ' ^ 2) * (2 * ((Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) * L_tail)) =
        6400 * Real.pi / ((J_grid : ℝ) ^ 2) + 640 * Real.pi ^ 2 * (Δ' / (J_grid : ℝ)) +
        2560 * Real.pi * ((R : ℝ) ^ 2 * (Δ' / (J_grid : ℝ))) := by
      dsimp [L_tail]; push_cast
      field_simp [Real.pi_pos.ne', (show (0 : ℝ) < (J_grid : ℝ) by positivity).ne', hΔ'_pos.ne']; ring
    rw [heq]
    have hJ40 : (J_grid : ℝ) ^ 2 = (L : ℝ) ^ 40 := by dsimp [J_grid]; push_cast; ring
    rw [hJ40]
    have hR2Δ : (R : ℝ) ^ 2 * (Δ' / (J_grid : ℝ)) ≤ 512 / ((n : ℝ) ^ (1 / 3 : ℝ)) := by
      have h1 : (R : ℝ) ^ 2 * ΔR ≤ 256 * (L : ℝ) ^ 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) := by
        calc (R : ℝ) ^ 2 * ΔR ≤ (R : ℝ) ^ 2 * (256 * (L : ℝ) ^ 2 / ((R : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hΔR_ub (sq_nonneg _)
          _ = 256 * (L : ℝ) ^ 2 * ((R : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) := by field_simp [hR_pos.ne']
          _ ≤ 256 * (L : ℝ) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hR_ub_R (by positivity)) (by positivity)
          _ = 256 * (L : ℝ) ^ 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) := by
              have hsub : (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) = 1 / (n : ℝ) ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_sub hn_pos]
                conv_rhs => rw [one_div, ← Real.rpow_neg hn_pos.le]
                congr 1; norm_num
              rw [hsub]; ring
      have h2 : (R : ℝ) ^ 2 * (ΔR / (J_grid : ℝ)) ≤ 256 / ((n : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [show (R : ℝ) ^ 2 * (ΔR / (J_grid : ℝ)) = ((R : ℝ) ^ 2 * ΔR) / (J_grid : ℝ) by ring]
        have hJge : (L : ℝ) ^ 2 ≤ (J_grid : ℝ) := by
          have hJeq : (J_grid : ℝ) = (L : ℝ) ^ 20 := by dsimp [J_grid]; push_cast; rfl
          rw [hJeq]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
        calc ((R : ℝ) ^ 2 * ΔR) / (J_grid : ℝ)
            ≤ (256 * (L : ℝ) ^ 2 / ((n : ℝ) ^ (1 / 3 : ℝ))) / ((L : ℝ) ^ 2) :=
              div_le_div₀ (by positivity) h1 (by positivity) hJge
          _ = 256 / ((n : ℝ) ^ (1 / 3 : ℝ)) := by field_simp [(pow_pos hL_pos 2).ne']
      have h3 : (R : ℝ) ^ 2 * ((8 * (L : ℝ) ^ 20 / (n : ℝ)) / (J_grid : ℝ)) ≤ 8 / ((n : ℝ) ^ (1 / 3 : ℝ)) := by
        have hJeq : (J_grid : ℝ) = (L : ℝ) ^ 20 := by dsimp [J_grid]; push_cast; rfl
        rw [hJeq]
        have hsimp : (R : ℝ) ^ 2 * ((8 * (L : ℝ) ^ 20 / (n : ℝ)) / (L : ℝ) ^ 20) = 8 * ((R : ℝ) ^ 2 / (n : ℝ)) := by
          field_simp [(pow_pos hL_pos 20).ne']
        rw [hsimp]
        have hR2 : (R : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
          calc (R : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_ub_R 2
            _ = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hdiv : (R : ℝ) ^ 2 / (n : ℝ) ≤ 1 / (n : ℝ) ^ (1 / 3 : ℝ) := by
          calc (R : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) :=
                div_le_div_of_nonneg_right hR2 hn_pos.le
            _ = 1 / (n : ℝ) ^ (1 / 3 : ℝ) := by
                conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_sub hn_pos]
                conv_rhs => rw [one_div, ← Real.rpow_neg hn_pos.le]
                congr 1; norm_num
        have hm8 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 8)
        rwa [mul_one_div] at hm8
      have h4 : (R : ℝ) ^ 2 * (Δ' / (J_grid : ℝ)) ≤
          (R : ℝ) ^ 2 * (ΔR / (J_grid : ℝ)) + (R : ℝ) ^ 2 * ((8 * (L : ℝ) ^ 20 / (n : ℝ)) / (J_grid : ℝ)) := by
        have := div_le_div_of_nonneg_right hΔ'_ub (show (0 : ℝ) ≤ (J_grid : ℝ) by positivity)
        rw [add_div] at this
        have hmul := mul_le_mul_of_nonneg_left this (sq_nonneg (R : ℝ))
        linarith
      exact h4.trans ((add_le_add h2 h3).trans (by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    have h1R : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      nlinarith
    have hΔ_div_J_n : Δ' / (J_grid : ℝ) ≤ 512 / ((n : ℝ) ^ (1 / 3 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h1R (show 0 ≤ Δ' / (J_grid : ℝ) by positivity)
      linarith
    have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    have ht1 : 6400 * Real.pi / ((L : ℝ) ^ 40) ≤ (10 ^ 7 : ℝ) / ((L : ℝ) ^ 40) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have ht2 : 640 * Real.pi ^ 2 * (Δ' / (J_grid : ℝ)) + 2560 * Real.pi * ((R : ℝ) ^ 2 * (Δ' / (J_grid : ℝ))) ≤
        (10 ^ 7 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ)) := by
      have ha : 640 * Real.pi ^ 2 * (Δ' / (J_grid : ℝ)) ≤ (640 * 10 * 512 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ)) :=
        calc 640 * Real.pi ^ 2 * (Δ' / (J_grid : ℝ))
            ≤ (640 * 10 : ℝ) * (512 / ((n : ℝ) ^ (1 / 3 : ℝ))) :=
              mul_le_mul (by linarith) hΔ_div_J_n (by positivity) (by norm_num)
          _ = (640 * 10 * 512 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ)) := by ring
      have hb : 2560 * Real.pi * ((R : ℝ) ^ 2 * (Δ' / (J_grid : ℝ))) ≤ (2560 * 3.15 * 512 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ)) :=
        calc 2560 * Real.pi * ((R : ℝ) ^ 2 * (Δ' / (J_grid : ℝ)))
            ≤ (2560 * 3.15 : ℝ) * (512 / ((n : ℝ) ^ (1 / 3 : ℝ))) :=
              mul_le_mul (by linarith) hR2Δ (by positivity) (by norm_num)
          _ = (2560 * 3.15 * 512 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ)) := by ring
      have hnum : (640 * 10 * 512 + 2560 * 3.15 * 512 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ)) ≤
          (10 ^ 7 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ)) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact (add_le_add ha hb).trans (by rw [← add_div]; exact hnum)
    linarith
  have h32_nn : (0 : ℝ) ≤ 32 * Real.pi ^ 2 * Δ' ^ 2 := by positivity
  have hstep1 := (mul_le_mul_of_nonneg_left hInt_split h32_nn).trans_eq (mul_add _ _ _)
  refine hstep1.trans (add_le_add ?_ ?_)
  · have h1 := mul_le_mul_of_nonneg_left hTail1_int (show 0 ≤ (32 * Real.pi ^ 2 * Δ' ^ 2) * 2 by positivity)
    have hS_nn : 0 ≤ (∑ d ∈ SD_j j, ‖ae_c n d‖ ^ 2) * (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hTail1_pre hS_nn
    have h1' : (32 * Real.pi ^ 2 * Δ' ^ 2) * (2 * ∫ x in Set.Icc (M_j / 2) (4 * M_j), Tail1 x) ≤
        (32 * Real.pi ^ 2 * Δ' ^ 2) * (2 * ((Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) * L_tail)) *
          ((∑ d ∈ SD_j j, ‖ae_c n d‖ ^ 2) * (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2)) := by
      have h1'' : ((32 * Real.pi ^ 2 * Δ' ^ 2) * 2) * (∫ x in Set.Icc (M_j / 2) (4 * M_j), Tail1 x) ≤
          ((32 * Real.pi ^ 2 * Δ' ^ 2) * 2) *
            ((Real.pi * (L_tail + 1) + ((2 * R : ℕ) : ℝ) ^ 2) * L_tail *
              ((∑ d ∈ SD_j j, ‖ae_c n d‖ ^ 2) * (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2))) := h1
      linarith
    exact (h1'.trans h2).trans_eq (by ring)
  · have h1 := mul_le_mul_of_nonneg_left hTailL_int (show 0 ≤ (32 * Real.pi ^ 2 * Δ' ^ 2) * 2 by positivity)
    have hL_nn : 0 ≤ (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
        ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
        (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hTailL_pre hL_nn
    have h1' : (32 * Real.pi ^ 2 * Δ' ^ 2) * (2 * ∫ x in Set.Icc (M_j / 2) (4 * M_j), TailL x) ≤
        (32 * Real.pi ^ 2 * Δ' ^ 2) * (2 * L_tail) *
          ((Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
            ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
            (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2)) := by
      linarith
    exact (h1'.trans h2).trans_eq (by ring)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
private lemma step4_piece2_mellin_j (n : ℕ) (hg : GoodN n)
    {Cdiv : ℝ} (hCdiv : 0 < Cdiv)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ Cdiv * (m : ℝ) ^ (1 / 10000 : ℝ))
    (θ : ℝ)
    {R D G₀ j : ℕ} (hR1 : 1 ≤ R) (hRQ : R ≤ ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊)
    (hD_pos_nat : 1 ≤ D) (hG0_ge1 : 1 ≤ G₀) (hj1 : 1 ≤ j)
    (hD_pos : (0 : ℝ) < (D : ℝ)) (hR_pos : (0 : ℝ) < (R : ℝ))
    (hD_div_G0_ge : (n : ℝ) ^ (1 / 30 : ℝ) ≤ (D : ℝ) / (G₀ : ℝ))
    {M_j Δ' T_j T_unif : ℝ}
    (hMj_def : M_j = (D : ℝ) * ((j * ae_x5 n : ℕ) : ℝ))
    (hMj_pos : 0 < M_j)
    (hM_ge : (n : ℝ) / (2 * (Nat.log 2 (n + 2) : ℝ) ^ 20) ≤ M_j)
    (hTj_pos : 0 < T_j) (hTj_le : T_j ≤ T_unif) (hT_unif_ge1 : 1 ≤ T_unif)
    (hCc_d : ∀ d ∈ (decoupledD n j).filter (fun d => D < d ∧ d ≤ 2 * D),
      ‖ae_c n d‖ ≤ Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ)) :
    let H := ae_x5 n
    let L := Nat.log 2 (n + 2)
    let Cc : ℝ := Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ)
    let SD_j := (decoupledD n j).filter (fun d => D < d ∧ d ≤ 2 * D)
    let s_j : Finset ℕ := (SD_j ×ˢ blockI n j).image (fun x => x.1 * x.2)
    let I_qa : Finset (Σ q : ℕ, ℕ) := (Finset.Ico R (2 * R)).sigma (fun q => (Finset.range q).filter (fun a => a.Coprime q))
    let α_qa : (Σ q : ℕ, ℕ) → ℕ → ℂ := fun qa m =>
      ∑ x ∈ (SD_j ×ˢ blockI n j).filter (fun x => x.1 * x.2 = m ∧ Nat.gcd x.1 qa.1 < G₀),
        ae_c n x.1 * ae_b θ x.2 * Ex (((x.1 * x.2 : ℕ) : ℝ) * ((qa.2 : ℝ) / (qa.1 : ℝ)))
    (576 / (Real.pi * M_j)) *
      ∫ t : ℝ, (T_j / (T_j + |t|)) ^ 2 * (∑ qa ∈ I_qa, ‖∑ m ∈ s_j, α_qa qa m * F2Ae58Common.mPhase t m‖ ^ 2) ≤
    ((10 ^ 7 : ℝ) * ((L : ℝ) ^ 7) *
      ((D : ℝ) / ((L : ℝ) ^ 100) * (12 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * ((L : ℝ) ^ 20) * (D : ℝ) / (n : ℝ) + 6) *
        (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2))) +
    ((10 ^ 7 : ℝ) * ((L : ℝ) ^ 7) * (2 * (L : ℝ) ^ 20 / (n : ℝ)) *
      (((H : ℝ) * (L : ℝ)) ^ 2 * ((L : ℝ) ^ 50) ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 *
        (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38 *
        (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3) * (D : ℝ) ^ 2)) := by
  intro H L Cc SD_j_loc s_j I_qa α_qa
  let SD_j : ℕ → Finset ℕ := fun _ => SD_j_loc
  let Q : ℕ := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hg.hn_ge])
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hg.hH_pos
  have hL_ge30 : (30 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg.hL_ge_30
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hCc_pos : 0 < Cc := by dsimp [Cc]; positivity
  -- Identify ∑ qa ∈ I_qa, ‖∑ m ∈ s_j, α_qa qa m * mPhase t m‖^2 with the bilinear sum F t of small_g_mellin_bound
  have hF_eq : ∀ t : ℝ, (∑ qa ∈ I_qa, ‖∑ m ∈ s_j, α_qa qa m * F2Ae58Common.mPhase t m‖ ^ 2) =
      ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ d ∈ (SD_j j).filter (fun d => Nat.gcd d q < G₀),
          ∑ p ∈ blockI n j, ae_c n d * ae_b θ p * F2Ae58Common.mPhase t (d * p) *
            Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
    intro t; dsimp [I_qa]; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
    congr 2; dsimp only [α_qa, SD_j]
    have hfilt_eq : ∀ m, ((SD_j_loc ×ˢ blockI n j).filter (fun x => Nat.gcd x.1 q < G₀)).filter (fun x => x.1 * x.2 = m) =
        (SD_j_loc ×ˢ blockI n j).filter (fun x => x.1 * x.2 = m ∧ Nat.gcd x.1 q < G₀) := by
      intro m; ext x; simp only [Finset.mem_filter]; tauto
    simp_rw [Finset.sum_mul, ← hfilt_eq]
    have hfib_m : ∀ m ∈ s_j,
        ∑ x ∈ ((SD_j_loc ×ˢ blockI n j).filter (fun x => Nat.gcd x.1 q < G₀)).filter (fun x => x.1 * x.2 = m),
          ae_c n x.1 * ae_b θ x.2 * Ex (((x.1 * x.2 : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) * F2Ae58Common.mPhase t m =
        ∑ x ∈ ((SD_j_loc ×ˢ blockI n j).filter (fun x => Nat.gcd x.1 q < G₀)).filter (fun x => x.1 * x.2 = m),
          ae_c n x.1 * ae_b θ x.2 * Ex (((x.1 * x.2 : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) * F2Ae58Common.mPhase t (x.1 * x.2) :=
      fun m _ => Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hfib_m]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2) (t := s_j)
      (f := fun x => ae_c n x.1 * ae_b θ x.2 * Ex (((x.1 * x.2 : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) * F2Ae58Common.mPhase t (x.1 * x.2))
      (s := (SD_j_loc ×ˢ blockI n j).filter (fun x => Nat.gcd x.1 q < G₀))
      (fun x hx => Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩)]
    rw [Finset.sum_filter, Finset.sum_product]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hg : Nat.gcd d q < G₀
    · simp only [if_pos hg]
      refine Finset.sum_congr rfl fun p _ => by
        change ae_c n d * ae_b θ p * Ex _ * F2Ae58Common.mPhase t (d * p) = _
        ring
    · simp only [if_neg hg, Finset.sum_const_zero]
  have hwt_mono : ∀ t : ℝ, (T_j / (T_j + |t|)) ^ 2 ≤ (T_unif / (T_unif + |t|)) ^ 2 := by
    intro t
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_div_iff₀ (by linarith [abs_nonneg t]) (by linarith [abs_nonneg t])]
    nlinarith [abs_nonneg t]
  have h2R_le_n : 2 * R ≤ n := by
    have : 2 * Q < n.sqrt := hg.h2Q_lt_sqrt
    have : n.sqrt ≤ n := Nat.sqrt_le_self n
    omega
  have hL_log : (Nat.log 2 (2 * R) : ℝ) + 1 ≤ 2 * (L : ℝ) := by
    have h1 : Nat.log 2 (2 * R) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    have h1R : (Nat.log 2 (2 * R) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
    linarith
  have hL_harm : ∑ a ∈ Finset.Icc 1 (2 * R), (1 : ℝ) / (a : ℝ) ≤ 2 * (L : ℝ) := by
    have h1 := sum_inv_le_log_add_one (N := 2 * R) (by omega)
    have h2 : Real.log ((2 * R : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2R_le_n)
    linarith [hg.hL_ge_log]
  have hSP_sub : blockI n j ⊆ Finset.Icc 1 ((j + 1) * H) := by
    intro p hp
    obtain ⟨hp4, _, hple⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp4).2.2.one_le, hple⟩
  have hSP_cop : ∀ p ∈ blockI n j, ∀ q ∈ Finset.Ico R (2 * R), p.Coprime q := by
    intro p hp q hq
    have hp4 := (Finset.mem_filter.mp hp).1
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp4).2.2
    have hp_gt : n.sqrt < p := (Finset.mem_filter.mp hp4).2.1
    have hq_pos : 0 < q := lt_of_lt_of_le (by omega) (Finset.mem_Ico.mp hq).1
    have hq_lt : q < p := by
      have := (Finset.mem_Ico.mp hq).2
      have := hg.h2Q_lt_sqrt
      omega
    exact hp_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq_pos hq_lt)
  have hb_sum : ∑ p ∈ blockI n j, ‖ae_b θ p‖ ≤ (H : ℝ) * (L : ℝ) := by
    have hcard : ((blockI n j).card : ℝ) ≤ (H : ℝ) := by
      have hsub : blockI n j ⊆ Finset.Ioc (j * H) ((j + 1) * H) := fun p hp =>
        Finset.mem_Ioc.mpr (Finset.mem_filter.mp hp).2
      have := Finset.card_le_card hsub
      rw [Nat.card_Ioc, show (j + 1) * H - j * H = H by rw [add_mul, one_mul, Nat.add_sub_cancel_left]] at this
      exact_mod_cast this
    calc ∑ p ∈ blockI n j, ‖ae_b θ p‖
        ≤ ∑ _p ∈ blockI n j, (L : ℝ) := Finset.sum_le_sum fun p hp => by
          have hp4 := (Finset.mem_filter.mp hp).1
          have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp4).2.2.one_le
          have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp4).1)
          exact (norm_ae_b_le θ hp1 hpn).trans (by linarith [hg.hL_ge_log])
      _ = ((blockI n j).card : ℝ) * (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hcard hL_pos.le
  have hprim := fun t : ℝ => prim_char_bilinear_bound R G₀ hR1 (SD_j j) (blockI n j)
    (fun d hd => by have := (Finset.mem_filter.mp hd).2.1; omega)
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.one_le)
    hSP_cop (ae_c n) (ae_b θ) t
    totient_mul_le totient_mul_ge divisor_card_mul_le
    units_parseval_sq (fun q _ f hf => sum_coprime_eq_sum_units q f hf)
    (fun {q q₁ qstar} _ _ _ hq₁ hqstar χstar hχstar {k} hk => fiber_character_sum_prim hq₁ hqstar χstar hχstar hk)
    (fun {r q} _ _ hr χ hχ => norm_induced_gaussSum_le hr χ hχ)
  have hsm := small_g_mellin_bound R D G₀ ((j + 1) * H) hR1 hD_pos_nat hG0_ge1 (Nat.mul_pos (by omega) hg.hH_pos)
    hT_unif_ge1 (by linarith) (one_le_pow₀ (by linarith) : (1 : ℝ) ≤ (L : ℝ) ^ 50)
    hCc_pos.le (by positivity : 0 ≤ (H : ℝ) * (L : ℝ)) hCdiv (by norm_num : (0 : ℝ) < 1 / 10000)
    hL_log hL_harm (SD_j j) (blockI n j) (fun d hd => (Finset.mem_filter.mp hd).2) hSP_sub
    (ae_c n) (ae_b θ) (hCc_d) hb_sum
    div_totient_le_log2_add_one div_totient_le_divisor_card
    (sum_divisor_card_div_le (2 * R)) (sum_divisor_card_sq_div_le (2 * R))
    (fun {F} hFc hFnn {A B} hA hB hbd => dyadic_t_integral_le hFc hFnn (by linarith) hA hB hbd)
    (fun Qs hQs T' hT' Dmax hDmax S hS a ha =>
      dirichlet_poly_pow_20_mean_square Qs hQs T' hT' Dmax hDmax S hS a hCc_pos.le hCdiv.le
        (by norm_num) ha hdiv (fun m hm => card_prod_eq_le_divisor_pow 20 (by norm_num) m hm))
    hprim
  have hint_T : Integrable (fun t : ℝ => (T_unif / (T_unif + |t|)) ^ 2 *
      ∑ qa ∈ I_qa, ‖∑ m ∈ s_j, α_qa qa m * F2Ae58Common.mPhase t m‖ ^ 2) := by
    have hcont : Continuous (fun t : ℝ => (T_unif / (T_unif + |t|)) ^ 2 *
        ∑ qa ∈ I_qa, ‖∑ m ∈ s_j, α_qa qa m * F2Ae58Common.mPhase t m‖ ^ 2) := by
      have hc1 : Continuous (fun t : ℝ => (T_unif / (T_unif + |t|)) ^ 2) :=
        (continuous_pow 2).comp (continuous_const.div (continuous_const.add continuous_abs)
          (fun t => (add_pos_of_pos_of_nonneg (by linarith : 0 < T_unif) (abs_nonneg t)).ne'))
      have hc2 : ∀ qa, Continuous (fun t : ℝ => ‖∑ m ∈ s_j, α_qa qa m * F2Ae58Common.mPhase t m‖ ^ 2) := fun qa =>
        (continuous_pow 2).comp (continuous_finset_sum _ fun m _ =>
          continuous_const.mul (by unfold F2Ae58Common.mPhase; fun_prop)).norm
      exact hc1.mul (continuous_finset_sum _ fun qa _ => hc2 qa)
    set M_tot : ℝ := ∑ qa ∈ I_qa, (∑ m ∈ s_j, ‖α_qa qa m‖) ^ 2
    refine (integrable_inv_one_add_sq.const_mul (T_unif ^ 2 * M_tot)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    have hsum_bd : ∑ qa ∈ I_qa, ‖∑ m ∈ s_j, α_qa qa m * F2Ae58Common.mPhase t m‖ ^ 2 ≤ M_tot := by
      refine Finset.sum_le_sum fun qa _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
      refine Finset.sum_congr rfl fun m _ => by
        rw [norm_mul, F2Ae58Common.mPhase, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hden : 1 + t ^ 2 ≤ (T_unif + |t|) ^ 2 := by
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      have hTsq : 1 ≤ T_unif ^ 2 := by
        have := mul_le_mul hT_unif_ge1 hT_unif_ge1 zero_le_one (by linarith)
        linarith [show T_unif ^ 2 = T_unif * T_unif from sq T_unif]
      have hmid : 0 ≤ 2 * T_unif * |t| := by positivity
      have hexp : (T_unif + |t|) ^ 2 = T_unif ^ 2 + 2 * T_unif * |t| + |t| ^ 2 := by ring
      linarith
    calc (T_unif / (T_unif + |t|)) ^ 2 * ∑ qa ∈ I_qa, ‖∑ m ∈ s_j, α_qa qa m * F2Ae58Common.mPhase t m‖ ^ 2
        ≤ (T_unif / (T_unif + |t|)) ^ 2 * M_tot := mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg _)
      _ = (T_unif ^ 2 * M_tot) / (T_unif + |t|) ^ 2 := by rw [div_pow]; ring
      _ ≤ (T_unif ^ 2 * M_tot) / (1 + t ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (T_unif ^ 2 * M_tot) * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hmono_int : (∫ t : ℝ, (T_j / (T_j + |t|)) ^ 2 * ∑ qa ∈ I_qa, ‖∑ m ∈ s_j, α_qa qa m * F2Ae58Common.mPhase t m‖ ^ 2) ≤
      ∫ t : ℝ, (T_unif / (T_unif + |t|)) ^ 2 * ∑ qa ∈ I_qa, ‖∑ m ∈ s_j, α_qa qa m * F2Ae58Common.mPhase t m‖ ^ 2 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      hint_T (ae_of_all _ fun t => mul_le_mul_of_nonneg_right (hwt_mono t) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hF_int : (∫ t : ℝ, (T_unif / (T_unif + |t|)) ^ 2 *
      ∑ qa ∈ I_qa, ‖∑ m ∈ s_j, α_qa qa m * F2Ae58Common.mPhase t m‖ ^ 2) =
    ∫ t : ℝ, (T_unif / (T_unif + |t|)) ^ 2 *
      ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ d ∈ (SD_j j).filter (fun d => Nat.gcd d q < G₀),
          ∑ p ∈ blockI n j, ae_c n d * ae_b θ p * F2Ae58Common.mPhase t (d * p) *
            Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
    simp_rw [hF_eq]
  have hcomb := mul_le_mul_of_nonneg_left ((hmono_int.trans_eq hF_int).trans hsm) (show 0 ≤ 576 / (Real.pi * M_j) by positivity)
  refine hcomb.trans ?_
  -- Simplify constant: (576 / π) * (8 * π) * (π + 1) * 2^7 ≤ 10^7
  have hconst_le : (576 / Real.pi) * ((8 * Real.pi) * (Real.pi + 1) * (2 : ℝ) ^ 7) ≤ (10 ^ 7 : ℝ) := by
    have h1 : (576 / Real.pi) * ((8 * Real.pi) * (Real.pi + 1) * (2 : ℝ) ^ 7) = 589824 * (Real.pi + 1) := by
      field_simp [Real.pi_pos.ne']; ring
    rw [h1]; linarith [Real.pi_lt_four]
  -- Bound 1 / M_j ≤ 2 * L^20 / n and ((j+1)*H) / M_j ≤ 2 / D and (D/G₀)^20 ≥ n^(2/3)
  have hinvMj : 1 / M_j ≤ 2 * (L : ℝ) ^ 20 / (n : ℝ) := by
    rw [div_le_div_iff₀ hMj_pos hn_pos]; have := (div_le_iff₀ (show (0 : ℝ) < 2 * (L : ℝ) ^ 20 by positivity)).mp hM_ge; linarith
  have hNP_div : (((j + 1) * H : ℕ) : ℝ) / M_j ≤ 2 / (D : ℝ) := by
    rw [div_le_div_iff₀ hMj_pos hD_pos]
    rw [hMj_def]
    have hnat : (j + 1) * H ≤ 2 * (j * H) := by
      rw [add_mul, one_mul]
      have : H ≤ j * H := Nat.le_mul_of_pos_left H (by omega)
      omega
    have hR : (((j + 1) * H : ℕ) : ℝ) ≤ 2 * ((j * H : ℕ) : ℝ) := by exact_mod_cast hnat
    calc (((j + 1) * H : ℕ) : ℝ) * (D : ℝ) = (D : ℝ) * (((j + 1) * H : ℕ) : ℝ) := mul_comm _ _
      _ ≤ (D : ℝ) * (2 * ((j * H : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hR hD_pos.le
      _ = 2 * ((D : ℝ) * ((j * H : ℕ) : ℝ)) := by ring
  have hD1_pow20 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((D : ℝ) / (G₀ : ℝ)) ^ 20 := by
    calc (n : ℝ) ^ (2 / 3 : ℝ) = ((n : ℝ) ^ (1 / 30 : ℝ)) ^ (20 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
      _ ≤ ((D : ℝ) / (G₀ : ℝ)) ^ 20 := pow_le_pow_left₀ (by positivity) hD_div_G0_ge 20
  have hrew_pre : (576 / (Real.pi * M_j)) * ((8 * Real.pi) * (Real.pi + 1) * (2 * (L : ℝ)) ^ 7) =
      ((576 / Real.pi) * ((8 * Real.pi) * (Real.pi + 1) * (2 : ℝ) ^ 7)) * ((L : ℝ) ^ 7) * (1 / M_j) := by
    rw [mul_pow]; ring
  have hrew_all : (576 / (Real.pi * M_j)) *
      ((8 * Real.pi) * (Real.pi + 1) * (2 * (L : ℝ)) ^ 7 *
        (((D : ℝ) ^ 2 / ((L : ℝ) ^ 50) ^ 2) * (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif + 3 * (((j + 1) * H : ℕ) : ℝ)) *
          (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) +
        (((H : ℝ) * (L : ℝ)) ^ 2 * ((L : ℝ) ^ 50) ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 *
          (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38) *
          (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 3) * (D : ℝ) ^ 2)) ≤
      (10 ^ 7 : ℝ) * ((L : ℝ) ^ 7) *
        (((D : ℝ) ^ 2 / (L : ℝ) ^ 100) * (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (1 / M_j) + 3 * ((((j + 1) * H : ℕ) : ℝ) / M_j)) *
          (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) +
        (1 / M_j) * (((H : ℝ) * (L : ℝ)) ^ 2 * ((L : ℝ) ^ 50) ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 *
          (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38 *
          (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3) * (D : ℝ) ^ 2)) := by
    rw [← mul_assoc, hrew_pre]
    have hbig_nn : 0 ≤ ((D : ℝ) ^ 2 / ((L : ℝ) ^ 50) ^ 2) *
        (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif + 3 * (((j + 1) * H : ℕ) : ℝ)) *
        (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) +
        (((H : ℝ) * (L : ℝ)) ^ 2 * ((L : ℝ) ^ 50) ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 *
          (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38) *
          (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 3) * (D : ℝ) ^ 2 := by
      refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst_le (show (0 : ℝ) ≤ (L : ℝ) ^ 7 by positivity))
      (show (0 : ℝ) ≤ 1 / M_j by positivity)) hbig_nn
    refine h1.trans ?_
    have hdiv20 : 6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / (((D : ℝ) / (G₀ : ℝ)) ^ 20) ≤
        6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hD1_pow20
    have hL100 : ((L : ℝ) ^ 50) ^ 2 = (L : ℝ) ^ 100 := by ring
    rw [hL100]
    have hdist : (10 ^ 7 : ℝ) * (L : ℝ) ^ 7 * (1 / M_j) *
        (((D : ℝ) ^ 2 / (L : ℝ) ^ 100) * (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif + 3 * (((j + 1) * H : ℕ) : ℝ)) *
          (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) +
        (((H : ℝ) * (L : ℝ)) ^ 2 * ((L : ℝ) ^ 50) ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 *
          (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38) *
          (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 3) * (D : ℝ) ^ 2) =
      (10 ^ 7 : ℝ) * (L : ℝ) ^ 7 *
        (((D : ℝ) ^ 2 / (L : ℝ) ^ 100) * (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (1 / M_j) + 3 * ((((j + 1) * H : ℕ) : ℝ) / M_j)) *
          (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) +
        (1 / M_j) * (((H : ℝ) * (L : ℝ)) ^ 2 * ((L : ℝ) ^ 50) ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 *
          (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38 *
          (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / (((D : ℝ) / (G₀ : ℝ)) ^ 20) + 3) * (D : ℝ) ^ 2)) := by ring
    rw [hdist]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hdiv20 le_rfl) (by positivity)) (by positivity)) (by positivity)
  refine hrew_all.trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (1 / M_j) + 3 * ((((j + 1) * H : ℕ) : ℝ) / M_j) ≤
        12 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (L : ℝ) ^ 20 / (n : ℝ) + 6 / (D : ℝ) := by
      have ha : 6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (1 / M_j) ≤
          12 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (L : ℝ) ^ 20 / (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hinvMj (show 0 ≤ 6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif by positivity)).trans_eq (by ring)
      have hb : 3 * ((((j + 1) * H : ℕ) : ℝ) / M_j) ≤ 6 / (D : ℝ) :=
        (mul_le_mul_of_nonneg_left hNP_div (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)
      exact add_le_add ha hb
    have h2 : ((D : ℝ) ^ 2 / (L : ℝ) ^ 100) *
          (12 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (L : ℝ) ^ 20 / (n : ℝ) + 6 / (D : ℝ)) =
        (D : ℝ) / (L : ℝ) ^ 100 * (12 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (L : ℝ) ^ 20 * (D : ℝ) / (n : ℝ) + 6) := by
      field_simp [hD_pos.ne']
    rw [← h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinvMj (by positivity)) (by positivity)

set_option maxHeartbeats 800000 in
private lemma step4_piece2_T1_sum (n : ℕ) (hg : GoodN n)
    {Cdiv : ℝ} (hCdiv : 0 < Cdiv) (θ : ℝ)
    {D : ℕ} (hD_pos_nat : 1 ≤ D) (hD_pos : (0 : ℝ) < (D : ℝ))
    (hD_ub_R : (D : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (J_act : Finset ℕ)
    (hsum_bp_sq : ∑ j ∈ J_act, ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2 ≤ ((n : ℝ) / (D : ℝ)) * (Nat.log 2 (n + 2) : ℝ) ^ 2) :
    let L := Nat.log 2 (n + 2)
    let SD_j : ℕ → Finset ℕ := fun j => (decoupledD n j).filter (fun d => D < d ∧ d ≤ 2 * D)
    ∑ j ∈ J_act,
      ((10 ^ 7 : ℝ) / ((L : ℝ) ^ 40) + (10 ^ 7 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ))) *
        (∑ d ∈ SD_j j, ‖ae_c n d‖ ^ 2) * (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) ≤
      (10 ^ 10 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30) +
      (10 ^ 10 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) := by
  intro L SD_j
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hg.hn_ge])
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [hg.hn_ge])
  have hL_ge30 : (30 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg.hL_ge_30
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hc_sum : ∀ j, ∑ d ∈ SD_j j, ‖ae_c n d‖ ^ 2 ≤ 32 * (D : ℝ) * (L : ℝ) ^ 4 := by
    intro j
    have hsub : SD_j j ⊆ Finset.Icc 1 (2 * D) := fun d hd => by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hharm2D : ∑ a ∈ Finset.Icc 1 (2 * D), (1 : ℝ) / (a : ℝ) ≤ 2 * (L : ℝ) := by
      have h1 := sum_inv_le_log_add_one (N := 2 * D) (by omega)
      have h2D_le : 2 * D ≤ n := by
        have h1' : (2 * D : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith [hD_ub_R]
        have h2' : 2 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
          have h3 : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
            have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 16 ≤ n by linarith [hg.hn_ge])
            have h4 := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 3 / 4)
            have h5 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
              rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith
          calc 2 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right h3 (by positivity)
            _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        exact_mod_cast (show ((2 * D : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith)
      have h2 : Real.log ((2 * D : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2D_le)
      linarith [hg.hL_ge_log]
    calc ∑ d ∈ SD_j j, ‖ae_c n d‖ ^ 2
        ≤ ∑ d ∈ Finset.Icc 1 (2 * D), (d.divisors.card : ℝ) ^ 2 :=
          (Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (norm_nonneg _) (norm_ae_c_le n d) 2).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
      _ ≤ (2 * (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (2 * D), ((d.divisors.card : ℝ) ^ 2) / (d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd2D : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
          rw [mul_div_assoc', le_div_iff₀ hd_pos]
          nlinarith [sq_nonneg (d.divisors.card : ℝ)]
      _ ≤ (2 * (D : ℝ)) * (∑ a ∈ Finset.Icc 1 (2 * D), (1 : ℝ) / (a : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left (sum_divisor_card_sq_div_le (2 * D)) (by positivity)
      _ ≤ (2 * (D : ℝ)) * (2 * (L : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharm2D 4) (by positivity)
      _ = 32 * (D : ℝ) * (L : ℝ) ^ 4 := by ring
  have h1 : ∑ j ∈ J_act,
      ((10 ^ 7 : ℝ) / ((L : ℝ) ^ 40) + (10 ^ 7 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ))) *
        (∑ d ∈ SD_j j, ‖ae_c n d‖ ^ 2) * (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) ≤
      ((10 ^ 7 : ℝ) / ((L : ℝ) ^ 40) + (10 ^ 7 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ))) *
        (32 * (D : ℝ) * (L : ℝ) ^ 4) * (((n : ℝ) / (D : ℝ)) * (L : ℝ) ^ 2) := by
    calc _ ≤ ∑ j ∈ J_act, ((10 ^ 7 : ℝ) / ((L : ℝ) ^ 40) + (10 ^ 7 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ))) *
            (32 * (D : ℝ) * (L : ℝ) ^ 4) * (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hc_sum j) (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ((10 ^ 7 : ℝ) / ((L : ℝ) ^ 40) + (10 ^ 7 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ))) *
            (32 * (D : ℝ) * (L : ℝ) ^ 4) * ∑ j ∈ J_act, ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_bp_sq (by positivity)
  refine h1.trans ?_
  have hcancelD : (32 * (D : ℝ) * (L : ℝ) ^ 4) * (((n : ℝ) / (D : ℝ)) * (L : ℝ) ^ 2) = 32 * (n : ℝ) * (L : ℝ) ^ 6 := by
    field_simp [hD_pos.ne']
  rw [mul_assoc, hcancelD, add_mul]
  refine add_le_add ?_ ?_
  · have hL34 : (10 ^ 7 : ℝ) / (L : ℝ) ^ 40 * (32 * (n : ℝ) * (L : ℝ) ^ 6) =
        (32 * 10 ^ 7 : ℝ) * (n : ℝ) / (L : ℝ) ^ 34 := by field_simp [hL_pos.ne']
    rw [hL34]
    have hL4 : (L : ℝ) ^ 30 ≤ (L : ℝ) ^ 34 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le) (by positivity) hL4
  · have hn23 : (10 ^ 7 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) * (32 * (n : ℝ) * (L : ℝ) ^ 6) =
        (32 * 10 ^ 7 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * (L : ℝ) ^ 6 := by
      have hdiv : (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
      rw [← hdiv]; ring
    rw [hn23]
    have hC80 : (1 : ℝ) ≤ (Cdiv + 1) ^ 80 := one_le_pow₀ (by linarith)
    have hnp : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have hLp : (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 2100 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 : (32 * 10 ^ 7 : ℝ) * 1 ≤ (10 ^ 10 : ℝ) * (Cdiv + 1) ^ 80 := by linarith
    have h2 := mul_le_mul h1 hnp (by positivity) (by positivity)
    have h3 := mul_le_mul h2 hLp (by positivity) (by positivity)
    linarith

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
private lemma step4_piece2_T4_sum (n : ℕ) (hg : GoodN n)
    {Cdiv : ℝ} (hCdiv : 0 < Cdiv)
    {R D : ℕ} (hD_pos : (0 : ℝ) < (D : ℝ))
    (hD_ub_R : (D : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    {T_unif : ℝ} (hT_unif_nn : 0 ≤ T_unif)
    (hR2T : ((2 * R : ℕ) : ℝ) ^ 2 * T_unif ≤ 4200 * (n : ℝ) ^ (2 / 3 : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 22)
    (J_act : Finset ℕ)
    (hJact_card : (J_act.card : ℝ) ≤ (n : ℝ) / ((D : ℝ) * (ae_x5 n : ℝ))) :
    let H := ae_x5 n
    let L := Nat.log 2 (n + 2)
    let Cc : ℝ := Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ)
    ∑ _j ∈ J_act,
      (10 ^ 7 : ℝ) * ((L : ℝ) ^ 7) * (2 * (L : ℝ) ^ 20 / (n : ℝ)) *
        (((H : ℝ) * (L : ℝ)) ^ 2 * ((L : ℝ) ^ 50) ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 *
          (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38 *
          (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3) * (D : ℝ) ^ 2) ≤
      (10 ^ 30 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) := by
  intro H L Cc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hg.hn_ge])
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [hg.hn_ge])
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hg.hH_pos
  have hL_ge30 : (30 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg.hL_ge_30
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hCc_nn : 0 ≤ Cc := by dsimp [Cc]; positivity
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_right hJact_card (show 0 ≤ (10 ^ 7 : ℝ) * ((L : ℝ) ^ 7) * (2 * (L : ℝ) ^ 20 / (n : ℝ)) *
      (((H : ℝ) * (L : ℝ)) ^ 2 * ((L : ℝ) ^ 50) ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 *
        (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38 *
        (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3) * (D : ℝ) ^ 2) by positivity)
  refine h1.trans ?_
  have hcancel : ((n : ℝ) / ((D : ℝ) * (H : ℝ))) *
      ((10 ^ 7 : ℝ) * ((L : ℝ) ^ 7) * (2 * (L : ℝ) ^ 20 / (n : ℝ)) *
        (((H : ℝ) * (L : ℝ)) ^ 2 * ((L : ℝ) ^ 50) ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 *
          (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38 *
          (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3) * (D : ℝ) ^ 2)) =
    (2 * 10 ^ 7 * (2 : ℝ) ^ 40) * ((H : ℝ) * (D : ℝ)) * (L : ℝ) ^ 1929 *
      (Cc ^ 40 * (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38) *
      (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3) := by
    set K_c1 : ℝ := Cc ^ 40
    set K_c2 : ℝ := (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38
    set K_t : ℝ := 6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3
    set K_2 : ℝ := (2 : ℝ) ^ 40
    have hL50 : ((L : ℝ) ^ 50) ^ 38 = (L : ℝ) ^ 1900 := by rw [← pow_mul]
    rw [hL50]
    set L1900 : ℝ := (L : ℝ) ^ 1900
    have hL1929 : (L : ℝ) ^ 1929 = (L : ℝ) ^ 7 * (L : ℝ) ^ 20 * (L : ℝ) ^ 2 * L1900 := by
      dsimp [L1900]; rw [← pow_add, ← pow_add, ← pow_add]
    rw [hL1929]
    field_simp [hD_pos.ne', hH_pos.ne', hn_pos.ne'] <;> ring
  rw [hcancel]
  have hHD : (H : ℝ) * (D : ℝ) ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
    calc (H : ℝ) * (D : ℝ) ≤ (n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul hg.hH_ub hD_ub_R (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (7 / 8 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hdiv_T : 6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3 ≤ 30000 * (L : ℝ) ^ 22 := by
    have h1' : 6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) ≤ 25200 * (L : ℝ) ^ 22 := by
      calc 6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ))
          = 6 * (((2 * R : ℕ) : ℝ) ^ 2 * T_unif) / ((n : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ 6 * (4200 * (n : ℝ) ^ (2 / 3 : ℝ) * (L : ℝ) ^ 22) / ((n : ℝ) ^ (2 / 3 : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR2T (by norm_num)) (by positivity)
        _ = 25200 * (L : ℝ) ^ 22 := by field_simp [(Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).ne'] <;> ring
    have hL22 : (1 : ℝ) ≤ (L : ℝ) ^ 22 := one_le_pow₀ (by linarith)
    linarith
  have hC_fac : Cc ^ 40 * (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38 ≤
      4 * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (1 / 10 : ℝ) := by
    have h2D20 : ((((2 * D) ^ 20 : ℕ) : ℝ)) ≤ (2 * (n : ℝ)) ^ (20 : ℕ) := by
      have h2D : (2 * D : ℝ) ≤ 2 * (n : ℝ) := by
        have h1' : (D : ℝ) ≤ (n : ℝ) := hD_ub_R.trans ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]))
        linarith
      rw [Nat.cast_pow]; push_cast
      exact pow_le_pow_left₀ (by positivity) h2D 20
    have hK38 : (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38 ≤
        Cdiv ^ 38 * ((2 * (n : ℝ)) ^ (760 / 10000 : ℝ)) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ((((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ (38 : ℕ))
          ≤ ((((2 * (n : ℝ)) ^ (20 : ℕ)) ^ (1 / 10000 : ℝ)) ^ (38 : ℕ)) :=
            pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (Nat.cast_nonneg _) h2D20 (by norm_num)) 38
        _ = (2 * (n : ℝ)) ^ (760 / 10000 : ℝ) := by
            rw [← Real.rpow_natCast (2 * (n : ℝ)) 20, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast _ 38, ← Real.rpow_mul (by positivity)]
            congr 1; norm_num
    have hCc40 : Cc ^ 40 = Cdiv ^ 40 * ((2 * (n : ℝ)) ^ (40 / 10000 : ℝ)) := by
      dsimp [Cc]
      rw [mul_pow, ← Real.rpow_natCast ((2 * (n : ℝ)) ^ (1 / 10000 : ℝ)) 40,
          ← Real.rpow_mul (by positivity)]
      congr 2; norm_num
    rw [hCc40]
    have hC78 : Cdiv ^ 40 * Cdiv ^ 38 ≤ (Cdiv + 1) ^ 80 := by
      rw [← pow_add]
      calc Cdiv ^ 78 ≤ (Cdiv + 1) ^ 78 := pow_le_pow_left₀ hCdiv.le (by linarith) 78
        _ ≤ (Cdiv + 1) ^ 80 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2n : (2 * (n : ℝ)) ^ (40 / 10000 : ℝ) * (2 * (n : ℝ)) ^ (760 / 10000 : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add (by positivity), show (40 / 10000 + 760 / 10000 : ℝ) = 8 / 100 by norm_num]
      rw [Real.mul_rpow (by norm_num) hn_pos.le]
      have h2p : (2 : ℝ) ^ (8 / 100 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (8 / 100 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by rw [Real.rpow_natCast]; norm_num
      have hnp : (n : ℝ) ^ (8 / 100 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      exact mul_le_mul h2p hnp (by positivity) (by norm_num)
    calc Cdiv ^ 40 * (2 * (n : ℝ)) ^ (40 / 10000 : ℝ) * (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38
        ≤ Cdiv ^ 40 * (2 * (n : ℝ)) ^ (40 / 10000 : ℝ) * (Cdiv ^ 38 * (2 * (n : ℝ)) ^ (760 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hK38 (by positivity)
      _ = (Cdiv ^ 40 * Cdiv ^ 38) * ((2 * (n : ℝ)) ^ (40 / 10000 : ℝ) * (2 * (n : ℝ)) ^ (760 / 10000 : ℝ)) := by ring
      _ ≤ (Cdiv + 1) ^ 80 * (4 * (n : ℝ) ^ (1 / 10 : ℝ)) :=
          mul_le_mul hC78 h2n (by positivity) (by positivity)
      _ = 4 * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (1 / 10 : ℝ) := by
          set C80 : ℝ := (Cdiv + 1) ^ 80; ring
  have hnp_tot : (n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hLp_tot : (L : ℝ) ^ 1929 * (L : ℝ) ^ 22 ≤ (L : ℝ) ^ 2100 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hconst_num : (2 * 10 ^ 7 * (2 : ℝ) ^ 40) * 4 * 30000 ≤ (10 ^ 30 : ℝ) := by norm_num
  have hstepA : (2 * 10 ^ 7 * (2 : ℝ) ^ 40) * ((H : ℝ) * (D : ℝ)) * (L : ℝ) ^ 1929 *
        (Cc ^ 40 * (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38) *
        (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3) ≤
      ((2 * 10 ^ 7 * (2 : ℝ) ^ 40) * 4 * 30000) * (Cdiv + 1) ^ 80 *
        ((n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)) * ((L : ℝ) ^ 1929 * (L : ℝ) ^ 22) := by
    have hA_nn : 0 ≤ (2 * 10 ^ 7 * (2 : ℝ) ^ 40) := by positivity
    have hL1929_nn : 0 ≤ (L : ℝ) ^ 1929 := pow_nonneg hL_pos.le _
    have hCfac_nn : 0 ≤ Cc ^ 40 * (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38 :=
      mul_nonneg (pow_nonneg hCc_nn _) (pow_nonneg (mul_nonneg hCdiv.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _)
    have hdivT_nn : 0 ≤ 6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3 := by positivity
    have hstep1 := mul_le_mul_of_nonneg_left hHD hA_nn
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 hL1929_nn
    have hstep3 := mul_le_mul hstep2 hC_fac hCfac_nn (mul_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg hn_pos.le _)) hL1929_nn)
    have hstep4 := mul_le_mul hstep3 hdiv_T hdivT_nn
      (mul_nonneg (mul_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg hn_pos.le _)) hL1929_nn)
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) (Real.rpow_nonneg hn_pos.le _)))
    refine hstep4.trans_eq ?_
    set K0 : ℝ := 2 * 10 ^ 7 * (2 : ℝ) ^ 40
    set K1 : ℝ := (Cdiv + 1) ^ 80
    set L1 : ℝ := (L : ℝ) ^ 1929
    set L2 : ℝ := (L : ℝ) ^ 22
    set N1 : ℝ := (n : ℝ) ^ (7 / 8 : ℝ)
    set N2 : ℝ := (n : ℝ) ^ (1 / 10 : ℝ)
    ring
  have hstepB : ((2 * 10 ^ 7 * (2 : ℝ) ^ 40) * 4 * 30000) * (Cdiv + 1) ^ 80 *
        ((n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)) * ((L : ℝ) ^ 1929 * (L : ℝ) ^ 22) ≤
      (10 ^ 30 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 2100 := by
    have hC80_nn : 0 ≤ (Cdiv + 1) ^ 80 := pow_nonneg (by linarith) 80
    have hN_nn : 0 ≤ (n : ℝ) ^ (7 / 8 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)
    have hL_nn : 0 ≤ (L : ℝ) ^ 1929 * (L : ℝ) ^ 22 :=
      mul_nonneg (pow_nonneg hL_pos.le _) (pow_nonneg hL_pos.le _)
    have h1_nn : 0 ≤ (10 ^ 30 : ℝ) * (Cdiv + 1) ^ 80 := mul_nonneg (by norm_num) hC80_nn
    have h2_nn : 0 ≤ (10 ^ 30 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) :=
      mul_nonneg h1_nn (Real.rpow_nonneg hn_pos.le _)
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hconst_num hC80_nn)
      hnp_tot hN_nn h1_nn) hLp_tot hL_nn h2_nn
  exact hstepA.trans hstepB

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2000 in
private lemma step4_piece2_bound (n : ℕ) (hg : GoodN n)
    {Cdiv : ℝ} (hCdiv : 0 < Cdiv)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ Cdiv * (m : ℝ) ^ (1 / 10000 : ℝ))
    (θ : ℝ)
    {R D G₀ : ℕ} (hR1 : 1 ≤ R) (hRQ : R ≤ ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊)
    (hD_pos_nat : 1 ≤ D) (hG0_ge1 : 1 ≤ G₀)
    (hD_pos : (0 : ℝ) < (D : ℝ)) (hR_pos : (0 : ℝ) < (R : ℝ))
    (hD_ub_R : (D : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hR_ub_R : (R : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (hD_div_G0_ge : (n : ℝ) ^ (1 / 30 : ℝ) ≤ (D : ℝ) / (G₀ : ℝ))
    (hΔR_pos : 0 < ((256 * ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ * Nat.log 2 (n + 2) ^ 2 : ℕ) : ℝ) / ((R : ℝ) * (n : ℝ)))
    (hΔR_ub : ((256 * ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ * Nat.log 2 (n + 2) ^ 2 : ℕ) : ℝ) / ((R : ℝ) * (n : ℝ)) ≤
      256 * ((Nat.log 2 (n + 2) : ℝ) ^ 2) / ((R : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)))
    (hΔR_lb : 256 * ((Nat.log 2 (n + 2) : ℝ) ^ 2) / (n : ℝ) ≤
      ((256 * ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ * Nat.log 2 (n + 2) ^ 2 : ℕ) : ℝ) / ((R : ℝ) * (n : ℝ)))
    (hCc_d : ∀ j, ∀ d ∈ (decoupledD n j).filter (fun d => D < d ∧ d ≤ 2 * D),
      ‖ae_c n d‖ ≤ Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ))
    (hCc_q : ∀ q ∈ Finset.Ico R (2 * R),
      (q.divisors.card : ℝ) ≤ Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ))
    (J_act : Finset ℕ)
    (hact_prop : ∀ j ∈ J_act,
      1 ≤ j ∧ D * ((j + 1) * ae_x5 n) ≤ n ∧
      (n : ℝ) / (2 * (Nat.log 2 (n + 2) : ℝ) ^ 20) ≤ (D : ℝ) * ((j * ae_x5 n : ℕ) : ℝ) ∧
      (D : ℝ) * ((j * ae_x5 n : ℕ) : ℝ) ≤ (n : ℝ))
    (hJact_card : (J_act.card : ℝ) ≤ (n : ℝ) / ((D : ℝ) * (ae_x5 n : ℝ)))
    (hsum_bp_sq : ∑ j ∈ J_act, ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2 ≤ ((n : ℝ) / (D : ℝ)) * (Nat.log 2 (n + 2) : ℝ) ^ 2)
    (hg_sum_bd : ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
        (g : ℝ) * (Real.pi * (ae_x5 n : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) * ((2 * D / g : ℕ) : ℝ) ≤
      (2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (ae_x5 n : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ)))
    (hPiece1_alg :
      (2 * (((256 * ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ * Nat.log 2 (n + 2) ^ 2 : ℕ) : ℝ) / ((R : ℝ) * (n : ℝ)))) *
        ((Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ)) * ((2 * D / G₀ : ℕ) : ℝ) * (Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ)) ^ 2) *
        ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (ae_x5 n : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
        (((n : ℝ) / (D : ℝ)) * (Nat.log 2 (n + 2) : ℝ) ^ 2) ≤
      (10 ^ 6 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) ^ 4)) :
    let H := ae_x5 n
    let Q := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let L := Nat.log 2 (n + 2)
    let ΔR : ℝ := ((256 * Q * L ^ 2 : ℕ) : ℝ) / ((R : ℝ) * (n : ℝ))
    let SD_j : ℕ → Finset ℕ := fun j => (decoupledD n j).filter (fun d => D < d ∧ d ≤ 2 * D)
    let S_small : ℕ → ℕ → ℕ → ℝ → ℂ := fun j q a β =>
      ∑ d ∈ (SD_j j).filter (fun d => Nat.gcd d q < G₀),
        ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))
    (∑ j ∈ J_act, ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ∫ β in (-ΔR)..ΔR, ‖S_small j q a β‖ ^ 2) ≤
    ((10 ^ 31 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30)) +
    ((10 ^ 31 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100)) := by
  intro H Q L ΔR SD_j S_small
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hg.hn_ge])
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [hg.hn_ge])
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hg.hH_pos
  have hL_ge30 : (30 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg.hL_ge_30
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  set Cc : ℝ := Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ)
  have hCc_pos : 0 < Cc := by dsimp [Cc]; positivity
  set J_grid : ℕ := L ^ 20
  have hJgrid1 : 1 ≤ J_grid := one_le_pow₀ (by have := hg.hL_ge_30; omega)
  set T_unif : ℝ := 260 * Real.pi * (J_grid : ℝ) * (Q : ℝ) * ((L : ℝ) ^ 2) / (R : ℝ)
  have hT_unif_ge1 : 1 ≤ T_unif := by
    dsimp [T_unif]
    have h1 : (1 : ℝ) ≤ (Q : ℝ) / (R : ℝ) := (one_le_div hR_pos).mpr (by exact_mod_cast hRQ)
    have h2 : (1 : ℝ) ≤ (J_grid : ℝ) := by exact_mod_cast hJgrid1
    have h3 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have hrew : 260 * Real.pi * (J_grid : ℝ) * (Q : ℝ) * (L : ℝ) ^ 2 / (R : ℝ) =
        (260 * Real.pi) * ((J_grid : ℝ) * (L : ℝ) ^ 2 * ((Q : ℝ) / (R : ℝ))) := by ring
    rw [hrew]
    have h260 : (1 : ℝ) ≤ 260 * Real.pi := by linarith [Real.pi_gt_three]
    exact one_le_mul_of_one_le_of_one_le h260
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h3) h1)
  -- Per-j bound for each j ∈ J_act
  have hper_j2 : ∀ j ∈ J_act,
      (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ β in (-ΔR)..ΔR, ‖S_small j q a β‖ ^ 2) ≤
      (((10 ^ 7 : ℝ) / ((L : ℝ) ^ 40) + (10 ^ 7 : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ))) *
        (∑ d ∈ SD_j j, ‖ae_c n d‖ ^ 2) * (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2)) +
      (2500 * ((2 * ΔR) * (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
        ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
        (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2))) +
      ((10 ^ 7 : ℝ) * ((L : ℝ) ^ 7) *
        ((D : ℝ) / ((L : ℝ) ^ 100) * (12 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * ((L : ℝ) ^ 20) * (D : ℝ) / (n : ℝ) + 6) *
          (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2))) +
      ((10 ^ 7 : ℝ) * ((L : ℝ) ^ 7) * (2 * (L : ℝ) ^ 20 / (n : ℝ)) *
        (((H : ℝ) * (L : ℝ)) ^ 2 * ((L : ℝ) ^ 50) ^ 38 * (2 : ℝ) ^ 40 * Cc ^ 40 *
          (Cdiv * ((((2 * D) ^ 20 : ℕ) : ℝ)) ^ (1 / 10000 : ℝ)) ^ 38 *
          (6 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif / ((n : ℝ) ^ (2 / 3 : ℝ)) + 3) * (D : ℝ) ^ 2)) := by
    intro j hj
    obtain ⟨hj1, hD_mul, hM_ge, hM_le⟩ := hact_prop j hj
    set M_j : ℝ := (D : ℝ) * ((j * H : ℕ) : ℝ)
    have hMj_pos : 0 < M_j := lt_of_lt_of_le (by positivity) hM_ge
    set Δ' : ℝ := max ΔR (4 / M_j)
    have hΔ'_ge : 4 / M_j ≤ Δ' := le_max_right _ _
    have hΔR_le_Δ' : ΔR ≤ Δ' := le_max_left _ _
    have hΔ'_pos : 0 < Δ' := lt_of_lt_of_le hΔR_pos hΔR_le_Δ'
    -- Step A: enlarge [-ΔR, ΔR] to [-Δ', Δ'] and rewrite S_small as ∑ m ∈ s_j, α(q, a, m) * Ex(m * β)
    let s_j : Finset ℕ := (SD_j j ×ˢ blockI n j).image (fun x => x.1 * x.2)
    have hsub_dp : SD_j j ×ˢ blockI n j ⊆ (Finset.Ioc (ae_x2 n) (ae_x3 n)) ×ˢ (ae_x4 n) := by
      intro x hx
      obtain ⟨hd, hp⟩ := Finset.mem_product.mp hx
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1, (Finset.mem_filter.mp hp).1⟩
    have hinj_dp : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((SD_j j ×ˢ blockI n j : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
      (prod_dp_inj n hg.hx3_le_sqrt).mono hsub_dp
    have hsj_bd : ∀ m ∈ s_j, M_j ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * M_j := by
      intro m hm
      obtain ⟨⟨d, p⟩, hdp, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hd, hp⟩ := Finset.mem_product.mp hdp
      obtain ⟨hd_gt, hd_le⟩ := (Finset.mem_filter.mp hd).2
      obtain ⟨_, hp_gt, hp_le⟩ := Finset.mem_filter.mp hp
      have hp_le2 : p ≤ 2 * (j * H) := by
        dsimp only [H] at hp_le ⊢
        have h1 : (j + 1) * ae_x5 n ≤ 2 * (j * ae_x5 n) := by
          rw [add_mul, one_mul]
          have := Nat.le_mul_of_pos_left (ae_x5 n) (by omega : 0 < j)
          omega
        omega
      have hlo : D * (j * H) ≤ d * p := Nat.mul_le_mul hd_gt.le hp_gt.le
      have hhi : d * p ≤ (2 * D) * (2 * (j * H)) := Nat.mul_le_mul hd_le hp_le2
      dsimp only [M_j]
      refine ⟨?_, ?_⟩
      · have hloR : ((D * (j * H) : ℕ) : ℝ) ≤ ((d * p : ℕ) : ℝ) := by exact_mod_cast hlo
        simpa only [Nat.cast_mul] using hloR
      · have hhiR : ((d * p : ℕ) : ℝ) ≤ (((2 * D) * (2 * (j * H)) : ℕ) : ℝ) := by exact_mod_cast hhi
        have hhiR' : ((d * p : ℕ) : ℝ) ≤ 4 * ((D : ℝ) * ((j * H : ℕ) : ℝ)) := by
          refine hhiR.trans_eq ?_; push_cast; ring
        exact hhiR'
    -- Define index set I_qa = {(q, a) : q ∈ Ico R (2*R), a < q, a.Coprime q}
    let I_qa : Finset (Σ q : ℕ, ℕ) := (Finset.Ico R (2 * R)).sigma (fun q => (Finset.range q).filter (fun a => a.Coprime q))
    let α_qa : (Σ q : ℕ, ℕ) → ℕ → ℂ := fun qa m =>
      ∑ x ∈ (SD_j j ×ˢ blockI n j).filter (fun x => x.1 * x.2 = m ∧ Nat.gcd x.1 qa.1 < G₀),
        ae_c n x.1 * ae_b θ x.2 * Ex (((x.1 * x.2 : ℕ) : ℝ) * ((qa.2 : ℝ) / (qa.1 : ℝ)))
    have hSsmall_eq : ∀ qa ∈ I_qa, ∀ β : ℝ,
        S_small j qa.1 qa.2 β = ∑ m ∈ s_j, α_qa qa m * Ex ((m : ℝ) * β) := by
      intro qa _ β
      dsimp [S_small, α_qa]
      have h1 : (∑ d ∈ (SD_j j).filter (fun d => Nat.gcd d qa.1 < G₀),
            ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((qa.2 : ℝ) / (qa.1 : ℝ) + β))) =
          ∑ x ∈ (SD_j j ×ˢ blockI n j).filter (fun x => Nat.gcd x.1 qa.1 < G₀),
            (ae_c n x.1 * ae_b θ x.2 * Ex (((x.1 * x.2 : ℕ) : ℝ) * ((qa.2 : ℝ) / (qa.1 : ℝ)))) *
              Ex (((x.1 * x.2 : ℕ) : ℝ) * β) := by
        rw [Finset.sum_filter]
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hg : Nat.gcd d qa.1 < G₀
        · simp only [if_pos hg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_add, Ex_add]; ring
        · simp only [if_neg hg, zero_mul, Finset.sum_const_zero]
      rw [h1]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2) (t := s_j)
        (fun x hx => Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr ?_ fun x hx => ?_
      · ext x; simp only [Finset.mem_filter]; tauto
      · rw [(Finset.mem_filter.mp hx).2.1]
    -- Apply arc_to_mellin_and_tail
    have hsj_pos : ∀ m ∈ s_j, 0 < m := fun m hm => by
      have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hMj_pos (hsj_bd m hm).1
      exact_mod_cast this
    have hgrid : ∀ (c : ℕ → ℂ) (T : ℝ) (hT : 0 < T) (u w : ℝ),
        Real.exp u ≤ w → w < Real.exp (u + (J_grid : ℝ) / T) →
        let k : ℕ := ⌊T * (Real.log w - u)⌋₊
        let vk : ℝ := Real.exp (u + (k : ℝ) / T)
        ‖F2Ae58Common.addSeg s_j c (Real.exp u) w‖ ^ 2 ≤
          2 * (J_grid : ℝ) * (∑ i ∈ Finset.range J_grid, ‖F2Ae58Common.logWin s_j c T (u + (i : ℝ) / T)‖ ^ 2) +
          2 * ‖F2Ae58Common.addSeg s_j c vk w‖ ^ 2 := fun c T hT u w hl hw =>
      (norm_addSeg_sq_le_grid_tail s_j hsj_pos c hT J_grid u w hl hw).2.2.2
    have htransfer := arc_to_mellin_and_tail I_qa s_j hMj_pos hsj_bd hΔ'_ge J_grid hJgrid1 α_qa hgrid
    set h' : ℝ := 1 / (2 * Real.pi * Δ')
    set T_j : ℝ := Real.pi * (J_grid : ℝ) * M_j * Δ'
    set v_tail : ℝ → ℝ := fun x =>
      Real.exp (Real.log x + (⌊T_j * (Real.log (x + h') - Real.log x)⌋₊ : ℝ) / T_j)
    -- Enlarge [-ΔR, ΔR] to [-Δ', Δ']
    have henl : (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∫ β in (-ΔR)..ΔR, ‖S_small j q a β‖ ^ 2) ≤
        ∑ qa ∈ I_qa, ∫ β in (-Δ')..Δ', ‖∑ m ∈ s_j, α_qa qa m * Ex ((m : ℝ) * β)‖ ^ 2 := by
      dsimp [I_qa]; rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a ha => ?_
      have hmem : (⟨q, a⟩ : Σ q : ℕ, ℕ) ∈ I_qa := Finset.mem_sigma.mpr ⟨hq, ha⟩
      simp_rw [← hSsmall_eq ⟨q, a⟩ hmem]
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_set
        ((continuous_double_sum_Ex ((SD_j j).filter (fun d => Nat.gcd d q < G₀)) (blockI n j) (ae_c n) (ae_b θ) ((a : ℝ) / (q : ℝ))).integrableOn_Ioc)
        (ae_of_all _ fun _ => sq_nonneg _)
        ((Set.Ioc_subset_Ioc (by linarith) hΔR_le_Δ').eventuallySubset)
    refine (henl.trans htransfer).trans ?_
    -- Split into Mellin bound + Tail bound
    -- (1) Mellin bound: T_j ≤ T_unif so (T_j / (T_j + |t|))^2 ≤ (T_unif / (T_unif + |t|))^2
    have hTj_pos : 0 < T_j := by dsimp [T_j]; positivity
    have hTj_le : T_j ≤ T_unif := by
      dsimp [T_j, T_unif, Δ']
      rcases max_choice ΔR (4 / M_j) with hmax | hmax <;> rw [hmax]
      · dsimp [ΔR]; push_cast
        have h1 : M_j / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hM_le
        have h2 : Real.pi * (J_grid : ℝ) * M_j * (256 * (Q : ℝ) * (L : ℝ) ^ 2 / ((R : ℝ) * (n : ℝ))) =
            256 * Real.pi * (J_grid : ℝ) * (Q : ℝ) * (L : ℝ) ^ 2 / (R : ℝ) * (M_j / (n : ℝ)) := by ring
        rw [h2]
        have h3 : 256 * Real.pi * (J_grid : ℝ) * (Q : ℝ) * (L : ℝ) ^ 2 / (R : ℝ) * (M_j / (n : ℝ)) ≤
            256 * Real.pi * (J_grid : ℝ) * (Q : ℝ) * (L : ℝ) ^ 2 / (R : ℝ) :=
          mul_le_of_le_one_right (by positivity) h1
        have h4 : (0 : ℝ) ≤ 4 * Real.pi * (J_grid : ℝ) * (Q : ℝ) * (L : ℝ) ^ 2 / (R : ℝ) := by positivity
        have h5 : 260 * Real.pi * (J_grid : ℝ) * (Q : ℝ) * (L : ℝ) ^ 2 / (R : ℝ) =
            256 * Real.pi * (J_grid : ℝ) * (Q : ℝ) * (L : ℝ) ^ 2 / (R : ℝ) +
            4 * Real.pi * (J_grid : ℝ) * (Q : ℝ) * (L : ℝ) ^ 2 / (R : ℝ) := by ring
        linarith
      · have h1 : Real.pi * (J_grid : ℝ) * M_j * (4 / M_j) = 4 * Real.pi * (J_grid : ℝ) := by
          field_simp [hMj_pos.ne']
        rw [h1]
        have hQR : (1 : ℝ) ≤ (Q : ℝ) / (R : ℝ) := (one_le_div hR_pos).mpr (by exact_mod_cast hRQ)
        have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by linarith)
        have h2 : 260 * Real.pi * (J_grid : ℝ) * (Q : ℝ) * (L : ℝ) ^ 2 / (R : ℝ) =
            (260 * Real.pi * (J_grid : ℝ)) * (((Q : ℝ) / (R : ℝ)) * (L : ℝ) ^ 2) := by ring
        rw [h2]
        have h3 : (1 : ℝ) ≤ ((Q : ℝ) / (R : ℝ)) * (L : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hQR hL2
        have h4 : 4 * Real.pi * (J_grid : ℝ) ≤ 260 * Real.pi * (J_grid : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) Real.pi_pos.le) (Nat.cast_nonneg _)
        exact h4.trans (le_mul_of_one_le_right (by positivity) h3)
    have hMellin_bd := step4_piece2_mellin_j n hg hCdiv hdiv θ hR1 hRQ hD_pos_nat hG0_ge1 hj1
      hD_pos hR_pos hD_div_G0_ge (Δ' := Δ') rfl hMj_pos hM_ge hTj_pos hTj_le hT_unif_ge1 (hCc_d j)
    have hTail_bd := step4_piece2_tail_j n hg hCdiv θ hR1 hD_pos_nat hG0_ge1 hD_pos hR_pos hR_ub_R
      hΔR_pos hΔR_ub hΔR_lb hMj_pos hM_ge rfl hΔ'_ge hΔ'_pos (hCc_d j) hCc_q hg_sum_bd hinj_dp hsj_bd
    linarith
  -- Sum hper_j2 over j ∈ J_act and bound all 4 sums cleanly!
  refine (Finset.sum_le_sum hper_j2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Term 1: ∑_j (∑ d ∈ SD_j j, ‖ae_c n d‖^2) * (∑ p ∈ blockI n j, ‖ae_b θ p‖^2) ≤ 32 * n * L^6
  have hT1_sum := step4_piece2_T1_sum n hg hCdiv θ hD_pos_nat hD_pos hD_ub_R J_act hsum_bp_sq
  -- Term 2: 2500 * Piece 1 bound
  have hT2_sum : ∑ j ∈ J_act,
      2500 * ((2 * ΔR) * (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
        ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
        (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2)) ≤
      (2500 * 10 ^ 6 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := (mul_le_mul_of_nonneg_left hsum_bp_sq (by positivity)).trans hPiece1_alg
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2500)
    have hLp : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 2100 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc _ ≤ 2500 * ((10 ^ 6 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 4) := h2
      _ ≤ (2500 * 10 ^ 6 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 2100 := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hLp (by positivity)
  -- Term 3: Mellin small-set summed over J_act
  have hR2T : ((2 * R : ℕ) : ℝ) ^ 2 * T_unif ≤ 4200 * (n : ℝ) ^ (2 / 3 : ℝ) * (L : ℝ) ^ 22 := by
    dsimp [T_unif, J_grid]; push_cast
    have h1 : (2 * (R : ℝ)) ^ 2 * (260 * Real.pi * (L : ℝ) ^ 20 * (Q : ℝ) * (L : ℝ) ^ 2 / (R : ℝ)) =
        1040 * Real.pi * ((R : ℝ) * (Q : ℝ)) * (L : ℝ) ^ 22 := by
      field_simp [hR_pos.ne'] <;> ring
    rw [h1]
    have hRQ_bd : (R : ℝ) * (Q : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      calc (R : ℝ) * (Q : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul hR_ub_R hg.hQ_ub (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have hpi : 1040 * Real.pi ≤ 4200 := by linarith [Real.pi_lt_four]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hpi hRQ_bd (by positivity) (by norm_num)) (by positivity)
  have hT3_sum : ∑ j ∈ J_act,
      (10 ^ 7 : ℝ) * ((L : ℝ) ^ 7) *
        ((D : ℝ) / ((L : ℝ) ^ 100) * (12 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * ((L : ℝ) ^ 20) * (D : ℝ) / (n : ℝ) + 6) *
          (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2)) ≤
      (10 ^ 12 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30) +
      (10 ^ 12 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left hsum_bp_sq (show 0 ≤ (10 ^ 7 : ℝ) * ((L : ℝ) ^ 7) *
      ((D : ℝ) / ((L : ℝ) ^ 100) * (12 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * ((L : ℝ) ^ 20) * (D : ℝ) / (n : ℝ) + 6)) by positivity)
    refine h1.trans ?_
    have hcancelD : (10 ^ 7 : ℝ) * (L : ℝ) ^ 7 *
        ((D : ℝ) / (L : ℝ) ^ 100 * (12 * ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (L : ℝ) ^ 20 * (D : ℝ) / (n : ℝ) + 6)) *
        ((n : ℝ) / (D : ℝ) * (L : ℝ) ^ 2) =
      (12 * 10 ^ 7 : ℝ) * (((2 * R : ℕ) : ℝ) ^ 2 * T_unif) * (D : ℝ) / (L : ℝ) ^ 71 +
      (6 * 10 ^ 7 : ℝ) * (n : ℝ) / (L : ℝ) ^ 91 := by
      field_simp [hD_pos.ne', hL_pos.ne', hn_pos.ne'] <;> ring
    rw [hcancelD, add_comm]
    refine add_le_add ?_ ?_
    · have hL61 : (L : ℝ) ^ 30 ≤ (L : ℝ) ^ 91 := pow_le_pow_right₀ (by linarith) (by norm_num)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le) (by positivity) hL61
    · have h1' : (12 * 10 ^ 7 : ℝ) * (((2 * R : ℕ) : ℝ) ^ 2 * T_unif) * (D : ℝ) / (L : ℝ) ^ 71 ≤
          (12 * 10 ^ 7 * 4200 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        have ha : ((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (D : ℝ) ≤ (4200 * (n : ℝ) ^ (2 / 3 : ℝ) * (L : ℝ) ^ 22) * (n : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul hR2T hD_ub_R (Nat.cast_nonneg _) (by positivity)
        have hb : (L : ℝ) ^ 22 / (L : ℝ) ^ 71 ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by linarith) (by norm_num))
        calc (12 * 10 ^ 7 : ℝ) * (((2 * R : ℕ) : ℝ) ^ 2 * T_unif) * (D : ℝ) / (L : ℝ) ^ 71
            = (12 * 10 ^ 7 : ℝ) * (((2 * R : ℕ) : ℝ) ^ 2 * T_unif * (D : ℝ)) / (L : ℝ) ^ 71 := by ring
          _ ≤ (12 * 10 ^ 7 : ℝ) * ((4200 * (n : ℝ) ^ (2 / 3 : ℝ) * (L : ℝ) ^ 22) * (n : ℝ) ^ (1 / 4 : ℝ)) / (L : ℝ) ^ 71 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
          _ = ((12 * 10 ^ 7 * 4200 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) * ((L : ℝ) ^ 22 / (L : ℝ) ^ 71) := by ring
          _ ≤ (12 * 10 ^ 7 * 4200 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_of_le_one_right (by positivity) hb
      have h1112 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (11 / 12 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      rw [h1112] at h1'
      have hnp : (n : ℝ) ^ (11 / 12 : ℝ) ≤ (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have hC80 : (1 : ℝ) ≤ (Cdiv + 1) ^ 80 := one_le_pow₀ (by linarith)
      have hLp : (1 : ℝ) ≤ (L : ℝ) ^ 2100 := one_le_pow₀ (by linarith)
      refine h1'.trans ?_
      have hconst : (12 * 10 ^ 7 * 4200 : ℝ) ≤ (10 ^ 12 : ℝ) * (Cdiv + 1) ^ 80 := by linarith
      calc (12 * 10 ^ 7 * 4200 : ℝ) * (n : ℝ) ^ (11 / 12 : ℝ)
          ≤ ((10 ^ 12 : ℝ) * (Cdiv + 1) ^ 80) * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) :=
            mul_le_mul hconst hnp (by positivity) (by positivity)
        _ ≤ ((10 ^ 12 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ)) * (L : ℝ) ^ 2100 :=
            le_mul_of_one_le_right (by positivity) hLp
  -- Term 4: Mellin large-set summed over J_act (card J_act ≤ n / (D * H))
  have hT4_sum := step4_piece2_T4_sum n hg hCdiv hD_pos hD_ub_R (by linarith [hT_unif_ge1]) hR2T J_act hJact_card
  have hcomb1234 := add_le_add (add_le_add (add_le_add hT1_sum hT2_sum) hT3_sum) hT4_sum
  refine hcomb1234.trans ?_
  have h1 : (10 ^ 10 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30) + (10 ^ 12 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30) ≤
      (10 ^ 31 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30) := by
    rw [← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le) (by positivity)
  have h2 : (10 ^ 10 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) +
      (2500 * 10 ^ 6 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) +
      (10 ^ 12 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) +
      (10 ^ 30 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) ≤
      (10 ^ 31 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) := by
    set C80 : ℝ := (Cdiv + 1) ^ 80
    set Np : ℝ := (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ)
    set Lp : ℝ := (L : ℝ) ^ 2100
    have hnn : 0 ≤ C80 * Np * Lp := by dsimp [C80, Np, Lp]; positivity
    have hrew1 : (10 ^ 10 : ℝ) * C80 * Np * Lp +
        (2500 * 10 ^ 6 : ℝ) * C80 * Np * Lp +
        (10 ^ 12 : ℝ) * C80 * Np * Lp +
        (10 ^ 30 : ℝ) * C80 * Np * Lp =
        (10 ^ 10 + 2500 * 10 ^ 6 + 10 ^ 12 + 10 ^ 30 : ℝ) * (C80 * Np * Lp) := by ring
    have hrew2 : (10 ^ 31 : ℝ) * C80 * Np * Lp = (10 ^ 31 : ℝ) * (C80 * Np * Lp) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right (by norm_num) hnn
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2000 in
/-- Step 4: For fixed `GoodN n`, dyadic `R = 2^r ≤ Q`, dyadic `D = 2^k` covering `Ioc (ae_x2 n) (ae_x3 n)`,
and arbitrary `θ : ℝ`, bound the total wide-arc `L²` mass of the `(R, D)` dyadic cell across all blocks `j`. -/
theorem step4_dyadic_cell_bound (n : ℕ) (hg : GoodN n)
    {Cdiv : ℝ} (hCdiv : 0 < Cdiv)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ Cdiv * (m : ℝ) ^ (1 / 10000 : ℝ))
    (θ : ℝ)
    {R D : ℕ} (hR1 : 1 ≤ R) (hRQ : R ≤ ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊)
    (hD_lb : ae_x2 n < 2 * D) (hD_ub : D ≤ ae_x3 n) :
    let H := ae_x5 n
    let Q := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let L := Nat.log 2 (n + 2)
    let ΔR : ℝ := ((256 * Q * L ^ 2 : ℕ) : ℝ) / ((R : ℝ) * (n : ℝ))
    let J_blk := Finset.range (n / H + 1)
    let SD_j : ℕ → Finset ℕ := fun j => (decoupledD n j).filter (fun d => D < d ∧ d ≤ 2 * D)
    (∑ j ∈ J_blk,
      ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ β in (-ΔR)..ΔR,
          ‖∑ d ∈ SD_j j, ae_c n d * ∑ p ∈ blockI n j, ae_b θ p *
            Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2) ≤
    ((10 ^ 32 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30)) +
    ((10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100)) := by
  intro H Q L ΔR J_blk SD_j
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hg.hn_ge])
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [hg.hn_ge])
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hg.hH_pos
  have hL_ge30 : (30 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg.hL_ge_30
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hD_pos_nat : 1 ≤ D := by
    have : 2 ≤ ae_x2 n := by
      have h1 : (2 : ℝ) ≤ (ae_x2 n : ℝ) := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
          have : (2 ^ 32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ^ 32 ≤ n by linarith [hg.hn_ge])
          have h := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 16)
          have hpow : ((2 : ℝ) ^ (32 : ℝ)) ^ (1 / 16 : ℝ) = 4 := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
          rw [show (2 ^ 32 : ℝ) = (2 : ℝ) ^ (32 : ℝ) by norm_num] at h
          linarith
        linarith [hg.hx2_lb]
      exact_mod_cast h1
    omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_lb_R : (n : ℝ) ^ (1 / 16 : ℝ) / 4 ≤ (D : ℝ) := by
    have : (ae_x2 n : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hD_lb.le
    linarith [hg.hx2_lb]
  have hD_ub_R : (D : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    (show (D : ℝ) ≤ (ae_x3 n : ℝ) by exact_mod_cast hD_ub).trans hg.hx3_ub
  have hR_ub_R : (R : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    (show (R : ℝ) ≤ (Q : ℝ) by exact_mod_cast hRQ).trans hg.hQ_ub
  have hΔR_pos : 0 < ΔR := by
    dsimp [ΔR]; push_cast
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hg.hQ_pos
    positivity
  have hΔR_ub : ΔR ≤ 256 * ((L : ℝ) ^ 2) / ((R : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    dsimp [ΔR]
    push_cast
    have h1 : (Q : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
      calc (Q : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)
          ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hg.hQ_ub (by positivity)
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    calc 256 * (Q : ℝ) * (L : ℝ) ^ 2 / ((R : ℝ) * (n : ℝ))
        = (256 * (L : ℝ) ^ 2 / (R : ℝ)) * ((Q : ℝ) / (n : ℝ)) := by ring
      _ ≤ (256 * (L : ℝ) ^ 2 / (R : ℝ)) * (1 / (n : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 256 * (L : ℝ) ^ 2 / ((R : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
  have hΔR_lb : 256 * ((L : ℝ) ^ 2) / (n : ℝ) ≤ ΔR := by
    dsimp [ΔR]; push_cast
    have hRQ_R : (R : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hRQ
    rw [div_le_div_iff₀ hn_pos (mul_pos hR_pos hn_pos)]
    have hRn : (R : ℝ) * (n : ℝ) ≤ (Q : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hRQ_R hn_pos.le
    have hL2 : (0 : ℝ) ≤ 256 * (L : ℝ) ^ 2 := by positivity
    calc 256 * (L : ℝ) ^ 2 * ((R : ℝ) * (n : ℝ))
        ≤ 256 * (L : ℝ) ^ 2 * ((Q : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left hRn hL2
      _ = 256 * (Q : ℝ) * (L : ℝ) ^ 2 * (n : ℝ) := by ring
  -- Define G₀ = ⌊D / n^(1/30)⌋₊
  set G₀ : ℕ := ⌊(D : ℝ) / (n : ℝ) ^ (1 / 30 : ℝ)⌋₊
  have hG0_ge2_R : (2 : ℝ) ≤ (D : ℝ) / (n : ℝ) ^ (1 / 30 : ℝ) :=
    hg.hG0_ge2.trans (div_le_div_of_nonneg_right hD_lb_R (by positivity))
  have hG0_ge2 : 2 ≤ G₀ := Nat.le_floor hG0_ge2_R
  have hG0_ge1 : 1 ≤ G₀ := by omega
  have hG0_ub : (G₀ : ℝ) ≤ (D : ℝ) / (n : ℝ) ^ (1 / 30 : ℝ) := Nat.floor_le (by positivity)
  have hG0_lb : (D : ℝ) / (2 * (n : ℝ) ^ (1 / 30 : ℝ)) ≤ (G₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((D : ℝ) / (n : ℝ) ^ (1 / 30 : ℝ))
    have hhalf : (D : ℝ) / (2 * (n : ℝ) ^ (1 / 30 : ℝ)) = ((D : ℝ) / (n : ℝ) ^ (1 / 30 : ℝ)) / 2 := by ring
    dsimp [G₀] at hlt ⊢; linarith [hG0_ge2_R, hlt, hhalf]
  have hD_div_G0_ge : (n : ℝ) ^ (1 / 30 : ℝ) ≤ (D : ℝ) / (G₀ : ℝ) := by
    have hG0_pos : (0 : ℝ) < (G₀ : ℝ) := by exact_mod_cast (show 0 < G₀ by omega)
    rw [le_div_iff₀ hG0_pos]
    have := (le_div_iff₀ (show 0 < (n : ℝ) ^ (1 / 30 : ℝ) by positivity)).mp hG0_ub
    linarith
  have h2D_div_G0_le : ((2 * D / G₀ : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 30 : ℝ) := by
    have hG0_pos : (0 : ℝ) < (G₀ : ℝ) := by exact_mod_cast (show 0 < G₀ by omega)
    calc ((2 * D / G₀ : ℕ) : ℝ) ≤ ((2 * D : ℕ) : ℝ) / (G₀ : ℝ) := Nat.cast_div_le
      _ = 2 * (D : ℝ) / (G₀ : ℝ) := by push_cast; ring
      _ ≤ 2 * (D : ℝ) / ((D : ℝ) / (2 * (n : ℝ) ^ (1 / 30 : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hG0_lb
      _ = 4 * (n : ℝ) ^ (1 / 30 : ℝ) := by field_simp [hD_pos.ne']; norm_num
  -- Common divisor bound Cc = Cdiv * (2 * n)^(1/10000)
  set Cc : ℝ := Cdiv * (2 * (n : ℝ)) ^ (1 / 10000 : ℝ)
  have hCc_pos : 0 < Cc := by dsimp [Cc]; positivity
  have hCc_d : ∀ j, ∀ d ∈ SD_j j, ‖ae_c n d‖ ≤ Cc := by
    intro j d hd
    have hd1 : 1 ≤ d := by
      have := (Finset.mem_filter.mp hd).2.1; omega
    have hd_le2n : (d : ℝ) ≤ 2 * (n : ℝ) := by
      have hle : d ≤ 2 * D := (Finset.mem_filter.mp hd).2.2
      have h1 : (D : ℝ) ≤ (n : ℝ) := hD_ub_R.trans ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]))
      have : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hle
      linarith
    exact (norm_ae_c_le n d).trans ((hdiv d hd1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le2n (by norm_num)) hCdiv.le))
  have hCc_q : ∀ q ∈ Finset.Ico R (2 * R), (q.divisors.card : ℝ) ≤ Cc := by
    intro q hq
    have hq1 : 1 ≤ q := hR1.trans (Finset.mem_Ico.mp hq).1
    have hq_le2n : (q : ℝ) ≤ 2 * (n : ℝ) := by
      have hlt : q < 2 * R := (Finset.mem_Ico.mp hq).2
      have h1 : (R : ℝ) ≤ (n : ℝ) := hR_ub_R.trans ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]))
      have : (q : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hlt.le
      linarith
    exact (hdiv q hq1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hq_le2n (by norm_num)) hCdiv.le)
  -- Active block indices: J_act = {j ∈ J_blk | (SD_j j).Nonempty}
  let J_act := J_blk.filter (fun j => (SD_j j).Nonempty)
  -- Sum over J_blk equals sum over J_act
  have hsum_act : (∑ j ∈ J_blk,
      ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ β in (-ΔR)..ΔR,
          ‖∑ d ∈ SD_j j, ae_c n d * ∑ p ∈ blockI n j, ae_b θ p *
            Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2) =
      ∑ j ∈ J_act,
        ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∫ β in (-ΔR)..ΔR,
            ‖∑ d ∈ SD_j j, ae_c n d * ∑ p ∈ blockI n j, ae_b θ p *
              Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    have hemp : SD_j j = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hne => hnot (Finset.mem_filter.mpr ⟨hj, hne⟩))
    simp [hemp]
  rw [hsum_act]
  -- Properties of j ∈ J_act
  have hact_prop : ∀ j ∈ J_act,
      1 ≤ j ∧ D * ((j + 1) * H) ≤ n ∧
      (n : ℝ) / (2 * (L : ℝ) ^ 20) ≤ (D : ℝ) * ((j * H : ℕ) : ℝ) ∧
      (D : ℝ) * ((j * H : ℕ) : ℝ) ≤ (n : ℝ) := by
    intro j hj
    obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hd_dec, hd_gt, hd_le⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hdp1, hdp2⟩ := Finset.mem_filter.mp hd_dec
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      subst hj0; simp at hdp2
    have hD_mul : D * ((j + 1) * H) ≤ n := (Nat.mul_le_mul_right _ hd_gt.le).trans hdp1
    have hM_le : (D : ℝ) * ((j * H : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : D * (j * H) ≤ n := (Nat.mul_le_mul_left D (Nat.mul_le_mul_right H (Nat.le_succ j))).trans hD_mul
      exact_mod_cast this
    have hM_ge : (n : ℝ) / (2 * (L : ℝ) ^ 20) ≤ (D : ℝ) * ((j * H : ℕ) : ℝ) := by
      have h1 : n < (2 * D) * (j * H) * L ^ 20 := lt_of_lt_of_le hdp2
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd_le))
      have h1R : (n : ℝ) ≤ 2 * ((D : ℝ) * ((j * H : ℕ) : ℝ)) * (L : ℝ) ^ 20 := by
        have : (n : ℝ) ≤ (((2 * D) * (j * H) * L ^ 20 : ℕ) : ℝ) := by exact_mod_cast h1.le
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at this
        push_cast at this ⊢; linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact ⟨hj1, hD_mul, hM_ge, hM_le⟩
  -- Key sum bounds over J_act
  have hJact_card : (J_act.card : ℝ) ≤ (n : ℝ) / ((D : ℝ) * (H : ℝ)) := by
    have hsub : J_act ⊆ Finset.Icc 1 (n / (D * H)) := by
      intro j hj
      obtain ⟨hj1, hmul, _, _⟩ := hact_prop j hj
      refine Finset.mem_Icc.mpr ⟨hj1, (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hg.hH_pos)).mpr ?_⟩
      calc j * (D * H) ≤ D * ((j + 1) * H) := by nlinarith
        _ ≤ n := hmul
    calc (J_act.card : ℝ) ≤ ((Finset.Icc 1 (n / (D * H))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = ((n / (D * H) : ℕ) : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ (n : ℝ) / ((D * H : ℕ) : ℝ) := Nat.cast_div_le
      _ = (n : ℝ) / ((D : ℝ) * (H : ℝ)) := by push_cast; rfl
  have hsum_bp_sq : ∑ j ∈ J_act, ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2 ≤ ((n : ℝ) / (D : ℝ)) * (L : ℝ) ^ 2 := by
    have hdisj : Set.PairwiseDisjoint (J_act : Set ℕ) (blockI n) := by
      intro j1 _ j2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : j1 * H < p ∧ p ≤ (j1 + 1) * H := (Finset.mem_filter.mp hp1).2
      have h2 : j2 * H < p ∧ p ≤ (j2 + 1) * H := (Finset.mem_filter.mp hp2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j1 + 1) * H ≤ j2 * H := Nat.mul_le_mul_right H hlt; omega
      · have : (j2 + 1) * H ≤ j1 * H := Nat.mul_le_mul_right H hgt; omega
    have hsub_p : J_act.biUnion (blockI n) ⊆ Finset.Icc 1 (n / D) := by
      intro p hp
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨_, hmul, _, _⟩ := hact_prop j hj
      obtain ⟨hp4, _, hple⟩ := Finset.mem_filter.mp hpj
      have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp4).2.2.one_le
      refine Finset.mem_Icc.mpr ⟨hp1, (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr ?_⟩
      calc p * D = D * p := mul_comm p D
        _ ≤ D * ((j + 1) * H) := Nat.mul_le_mul_left D hple
        _ ≤ n := hmul
    rw [← Finset.sum_biUnion hdisj]
    have hterm : ∀ p ∈ J_act.biUnion (blockI n), ‖ae_b θ p‖ ^ 2 ≤ (L : ℝ) ^ 2 := by
      intro p hp
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      have hp4 := (Finset.mem_filter.mp hpj).1
      have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp4).2.2.one_le
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp4).1)
      have h1 : ‖ae_b θ p‖ ≤ (L : ℝ) := (norm_ae_b_le θ hp1 hpn).trans (by linarith [hg.hL_ge_log])
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc _ ≤ ∑ _p ∈ J_act.biUnion (blockI n), (L : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = ((J_act.biUnion (blockI n)).card : ℝ) * (L : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Icc 1 (n / D)).card : ℝ) * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_p) (sq_nonneg _)
      _ = ((n / D : ℕ) : ℝ) * (L : ℝ) ^ 2 := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ ((n : ℝ) / (D : ℝ)) * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right Nat.cast_div_le (sq_nonneg _)
  -- Helper: bound the Piece 1 g-sum factor `∑ g ∈ Icc G₀ (min (2*D) (2*R)), g * (π*H + (2*R/g)^2) * (2*D/g)`
  have hg_sum_bd : ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
        (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) * ((2 * D / g : ℕ) : ℝ) ≤
      (2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ)) := by
    have hterm_g : ∀ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
        (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) * ((2 * D / g : ℕ) : ℝ) ≤
        (2 * (D : ℝ)) * (Real.pi * (H : ℝ) + 4 * (R : ℝ) ^ 2 * ((1 : ℝ) / ((g : ℝ) ^ 2))) := by
      intro g hg
      have hg1 : 1 ≤ g := hG0_ge1.trans (Finset.mem_Icc.mp hg).1
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
      have h1 : (g : ℝ) * ((2 * D / g : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
        have := Nat.mul_div_le (2 * D) g
        have : ((g * (2 * D / g) : ℕ) : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; exact this
      have h2 : ((2 * R / g : ℕ) : ℝ) ^ 2 ≤ 4 * (R : ℝ) ^ 2 * ((1 : ℝ) / ((g : ℝ) ^ 2)) := by
        have hle : ((2 * R / g : ℕ) : ℝ) ≤ ((2 * R : ℕ) : ℝ) / (g : ℝ) := Nat.cast_div_le
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
        refine hsq.trans_eq ?_; push_cast; ring
      calc (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) * ((2 * D / g : ℕ) : ℝ)
          = ((g : ℝ) * ((2 * D / g : ℕ) : ℝ)) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (2 * (D : ℝ)) * (Real.pi * (H : ℝ) + 4 * (R : ℝ) ^ 2 * ((1 : ℝ) / ((g : ℝ) ^ 2))) :=
            mul_le_mul h1 (add_le_add le_rfl h2) (by positivity) (by positivity)
    calc _ ≤ ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
            (2 * (D : ℝ)) * (Real.pi * (H : ℝ) + 4 * (R : ℝ) ^ 2 * ((1 : ℝ) / ((g : ℝ) ^ 2))) :=
          Finset.sum_le_sum hterm_g
      _ = (2 * (D : ℝ)) * ((∑ _g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)), (Real.pi * (H : ℝ))) +
            4 * (R : ℝ) ^ 2 * ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)), (1 : ℝ) / ((g : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1; congr 1; rw [← Finset.mul_sum]
      _ ≤ (2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Icc G₀ (min (2 * D) (2 * R))).card : ℝ) ≤ 2 * (R : ℝ) := by
              have hsub : Finset.Icc G₀ (min (2 * D) (2 * R)) ⊆ Finset.Icc 1 (2 * R) :=
                Finset.Icc_subset_Icc hG0_ge1 (min_le_right _ _)
              calc _ ≤ ((Finset.Icc 1 (2 * R)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
                _ = 2 * (R : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]; push_cast; rfl
            calc ((Finset.Icc G₀ (min (2 * D) (2 * R))).card : ℝ) * (Real.pi * (H : ℝ))
                ≤ (2 * (R : ℝ)) * (Real.pi * (H : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = 2 * Real.pi * (R : ℝ) * (H : ℝ) := by ring
          · have htail := sum_inv_sq_tail_le (M := min (2 * D) (2 * R)) hG0_ge2
            calc 4 * (R : ℝ) ^ 2 * ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)), (1 : ℝ) / ((g : ℝ) ^ 2)
                ≤ 4 * (R : ℝ) ^ 2 * (2 / (G₀ : ℝ)) := mul_le_mul_of_nonneg_left htail (by positivity)
              _ = 8 * (R : ℝ) ^ 2 / (G₀ : ℝ) := by ring
  -- Split each integrand at gcd d q ≥ G₀ vs gcd d q < G₀: ‖A + B‖^2 ≤ 2‖A‖^2 + 2‖B‖^2
  let S_large : ℕ → ℕ → ℕ → ℝ → ℂ := fun j q a β =>
    ∑ d ∈ (SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q),
      ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))
  let S_small : ℕ → ℕ → ℕ → ℝ → ℂ := fun j q a β =>
    ∑ d ∈ (SD_j j).filter (fun d => Nat.gcd d q < G₀),
      ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))
  have hsplit_g : (∑ j ∈ J_act, ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ β in (-ΔR)..ΔR, ‖∑ d ∈ SD_j j, ae_c n d * ∑ p ∈ blockI n j, ae_b θ p *
          Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2) ≤
      2 * (∑ j ∈ J_act, ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            ∫ β in (-ΔR)..ΔR, ‖S_large j q a β‖ ^ 2) +
      2 * (∑ j ∈ J_act, ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            ∫ β in (-ΔR)..ΔR, ‖S_small j q a β‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hcL : Continuous (fun β => ‖S_large j q a β‖ ^ 2) :=
      continuous_double_sum_Ex ((SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q)) (blockI n j) (ae_c n) (ae_b θ) ((a : ℝ) / (q : ℝ))
    have hcS : Continuous (fun β => ‖S_small j q a β‖ ^ 2) :=
      continuous_double_sum_Ex ((SD_j j).filter (fun d => Nat.gcd d q < G₀)) (blockI n j) (ae_c n) (ae_b θ) ((a : ℝ) / (q : ℝ))
    have hcT : Continuous (fun β => ‖∑ d ∈ SD_j j, ae_c n d * ∑ p ∈ blockI n j, ae_b θ p *
        Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2) :=
      continuous_double_sum_Ex (SD_j j) (blockI n j) (ae_c n) (ae_b θ) ((a : ℝ) / (q : ℝ))
    have hc2L : Continuous (fun β => 2 * ‖S_large j q a β‖ ^ 2) := continuous_const.mul hcL
    have hc2S : Continuous (fun β => 2 * ‖S_small j q a β‖ ^ 2) := continuous_const.mul hcS
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hc2L.intervalIntegrable _ _) (hc2S.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on (by linarith) (hcT.intervalIntegrable _ _)
      (((continuous_const.mul hcL).add (continuous_const.mul hcS)).intervalIntegrable _ _) fun β _ => ?_
    have hadd : (∑ d ∈ SD_j j, ae_c n d * ∑ p ∈ blockI n j, ae_b θ p *
          Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))) = S_large j q a β + S_small j q a β := by
      dsimp [S_large, S_small]
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun d _ h1 h2 => by omega)]
      congr 1; ext d; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        rcases le_or_gt G₀ (Nat.gcd d q) with h | h
        · exact Or.inl ⟨hd, h⟩
        · exact Or.inr ⟨hd, h⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    rw [hadd]
    have htri := norm_add_le (S_large j q a β) (S_small j q a β)
    nlinarith [sq_nonneg (‖S_large j q a β‖ - ‖S_small j q a β‖), norm_nonneg (S_large j q a β + S_small j q a β)]
  have hPiece1_alg := step4_piece1_alg n hg hCdiv hD_pos hR_pos hD_lb_R hR_ub_R hG0_lb h2D_div_G0_le hΔR_pos hΔR_ub
  -- Bound Piece 1 via large_g_pointwise_bound
  have hPiece1 : (∑ j ∈ J_act, ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ β in (-ΔR)..ΔR, ‖S_large j q a β‖ ^ 2) ≤
      (10 ^ 6 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 4) := by
    have hper_j : ∀ j ∈ J_act,
        (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∫ β in (-ΔR)..ΔR, ‖S_large j q a β‖ ^ 2) ≤
        (2 * ΔR) * (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
          ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
          (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) := by
      intro j _
      -- Pull ∫ β outside ∑ q, ∑ a
      have hSL_q : ∀ q, Continuous (fun β => ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖S_large j q a β‖ ^ 2) := fun q =>
        continuous_finset_sum _ fun a _ =>
          continuous_double_sum_Ex ((SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q)) (blockI n j) (ae_c n) (ae_b θ) ((a : ℝ) / (q : ℝ))
      have hSL_qa : ∀ q a, Continuous (fun β => ‖S_large j q a β‖ ^ 2) := fun q a =>
        continuous_double_sum_Ex ((SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q)) (blockI n j) (ae_c n) (ae_b θ) ((a : ℝ) / (q : ℝ))
      have hswap : (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            ∫ β in (-ΔR)..ΔR, ‖S_large j q a β‖ ^ 2) =
          ∫ β in (-ΔR)..ΔR, ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            ‖S_large j q a β‖ ^ 2 := by
        symm
        rw [intervalIntegral.integral_finsetSum (fun q _ => (hSL_q q).intervalIntegrable _ _)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [intervalIntegral.integral_finsetSum (fun a _ => (hSL_qa q a).intervalIntegrable _ _)]
      rw [hswap]
      have hpt_β : ∀ β : ℝ,
          (∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            ‖S_large j q a β‖ ^ 2) ≤
          (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
            ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
            (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) := by
        intro β
        have hSP_sub : blockI n j ⊆ Finset.Ico (j * H + 1) (j * H + 1 + H) := by
          intro p hp
          have h1 : j * H < p := (Finset.mem_filter.mp hp).2.1
          have h2 : p ≤ (j + 1) * H := (Finset.mem_filter.mp hp).2.2
          rw [add_mul, one_mul] at h2
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hSD_bd : ∀ d ∈ SD_j j, D < d ∧ d ≤ 2 * D := fun d hd => (Finset.mem_filter.mp hd).2
        let w : ℕ → ℕ → ℂ := fun d p => ae_b θ p * Ex (((d * p : ℕ) : ℝ) * β)
        have hS_eq : ∀ q a, S_large j q a β =
            ∑ d ∈ (SD_j j).filter (fun d => G₀ ≤ Nat.gcd d q),
              ae_c n d * ∑ p ∈ blockI n j, w d p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) := by
          intro q a; dsimp [S_large, w]
          refine Finset.sum_congr rfl fun d _ => ?_
          refine congrArg (ae_c n d * ·) (Finset.sum_congr rfl fun p _ => ?_)
          rw [mul_assoc, ← Ex_add]
          exact congrArg (ae_b θ p * ·) (congrArg Ex (by ring))
        simp_rw [hS_eq]
        have hlg := large_g_pointwise_bound R D G₀ (j * H + 1) H hR1 hD_pos_nat hG0_ge1
          (SD_j j) hSD_bd (blockI n j) hSP_sub (ae_c n) hCc_pos.le hCc_pos.le (hCc_d j) hCc_q totient_mul_le w
        refine hlg.trans ?_
        have hw_norm : ∀ g d₁, ∑ p ∈ blockI n j, ‖w (g * d₁) p‖ ^ 2 = ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2 := by
          intro g d₁; refine Finset.sum_congr rfl fun p _ => by
            dsimp [w]; rw [norm_mul, Conjectures.Goldbach.AnalyticLargeSieve_aux.norm_Ex, mul_one]
        simp_rw [hw_norm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hpull : ∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
              (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) *
                (((2 * D / g : ℕ) : ℝ) * ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) =
            (∑ g ∈ Finset.Icc G₀ (min (2 * D) (2 * R)),
              (g : ℝ) * (Real.pi * (H : ℝ) + ((2 * R / g : ℕ) : ℝ) ^ 2) * ((2 * D / g : ℕ) : ℝ)) *
              ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => by ring
        rw [hpull]
        calc _ ≤ (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
              (((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
                ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg_sum_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                (by positivity)
          _ = _ := by ring
      calc ∫ β in (-ΔR)..ΔR, ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
              ‖S_large j q a β‖ ^ 2
          ≤ ∫ _β in (-ΔR)..ΔR, ((Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
              ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
              (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2)) :=
            intervalIntegral.integral_mono_on (by linarith)
              ((continuous_finset_sum (Finset.Ico R (2 * R)) fun q _ => hSL_q q).intervalIntegrable _ _)
              intervalIntegrable_const (fun β _ => hpt_β β)
        _ = (2 * ΔR) * (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
              ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
              (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc _ ≤ ∑ j ∈ J_act, (2 * ΔR) * (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
              ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
              (∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) := Finset.sum_le_sum hper_j
      _ = (2 * ΔR) * (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
            ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
            (∑ j ∈ J_act, ∑ p ∈ blockI n j, ‖ae_b θ p‖ ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ (2 * ΔR) * (Cc * ((2 * D / G₀ : ℕ) : ℝ) * Cc ^ 2) *
            ((2 * (D : ℝ)) * (2 * Real.pi * (R : ℝ) * (H : ℝ) + 8 * (R : ℝ) ^ 2 / (G₀ : ℝ))) *
            (((n : ℝ) / (D : ℝ)) * (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bp_sq (by positivity)
      _ ≤ _ := hPiece1_alg
  -- Piece 2: via helper step4_piece2_bound
  have hPiece2 : (∑ j ∈ J_act, ∑ q ∈ Finset.Ico R (2 * R), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ β in (-ΔR)..ΔR, ‖S_small j q a β‖ ^ 2) ≤
      ((10 ^ 31 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30)) +
      ((10 ^ 31 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100)) :=
    step4_piece2_bound n hg hCdiv hdiv θ hR1 hRQ hD_pos_nat hG0_ge1 hD_pos hR_pos hD_ub_R hR_ub_R
      hD_div_G0_ge hΔR_pos hΔR_ub hΔR_lb hCc_d hCc_q J_act hact_prop hJact_card hsum_bp_sq hg_sum_bd hPiece1_alg
  have hP1_lift : 2 * ((10 ^ 6 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 4)) ≤
      (10 ^ 10 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) := by
    have hLp : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 2100 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 : (2 * 10 ^ 6 : ℝ) ≤ (10 ^ 10 : ℝ) := by norm_num
    calc 2 * ((10 ^ 6 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 4)
        = (2 * 10 ^ 6 : ℝ) * ((Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ)) * (L : ℝ) ^ 4 := by ring
      _ ≤ (10 ^ 10 : ℝ) * ((Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ)) * (L : ℝ) ^ 2100 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hLp (by positivity) (by positivity)
      _ = _ := by ring
  have h1 : 2 * ((10 ^ 31 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30)) ≤ (10 ^ 32 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30) := by
    rw [mul_div_assoc', ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le) (by positivity)
  have h2 : (10 ^ 10 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) +
      2 * ((10 ^ 31 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100)) ≤
      (10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) := by
    have hnn : 0 ≤ (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) := by positivity
    have hrew1 : (10 ^ 10 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) +
        2 * ((10 ^ 31 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100)) =
        (10 ^ 10 + 2 * 10 ^ 31 : ℝ) * ((Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100)) := by ring
    have hrew2 : (10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100) =
        (10 ^ 32 : ℝ) * ((Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right (by norm_num) hnn
  linarith [hsplit_g, hPiece1, hPiece2, hP1_lift, h1, h2]

private lemma uniform_pars_bound (n : ℕ) (hg : GoodN n)
    {Cdiv : ℝ} (hCdiv : 0 < Cdiv)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ Cdiv * (m : ℝ) ^ (1 / 10000 : ℝ)) :
    let H := ae_x5 n
    let L := Nat.log 2 (n + 2)
    2 * (Real.log (n : ℝ)) ^ 2 *
      (((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) *
          (∑ a ∈ Finset.Icc 1 (ae_x3 n), (1 : ℝ) / (a : ℝ)) ^ 4 +
        ∑ d ∈ Finset.Icc 1 (ae_x3 n), (d.divisors.card : ℝ) ^ 2) ≤
      (10 ^ 5 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 14) +
      (10 ^ 5 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2104) := by
  intro H L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hg.hn_ge])
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [hg.hn_ge])
  have hL_ge30 : (30 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg.hL_ge_30
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlog_le : Real.log (n : ℝ) ≤ (L : ℝ) := by linarith [hg.hL_ge_log]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hx3_ge1 : 1 ≤ ae_x3 n := Nat.le_floor (Real.one_le_rpow hn_ge1 (by norm_num))
  have hharm : ∑ a ∈ Finset.Icc 1 (ae_x3 n), (1 : ℝ) / (a : ℝ) ≤ (L : ℝ) := by
    have h1 := sum_inv_le_log_add_one hx3_ge1
    have h2 : Real.log (ae_x3 n : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hx3_ge1)
        (hg.hx3_ub.trans ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])))
    linarith [hg.hL_ge_log]
  have hx3H : (ae_x3 n : ℝ) * (H : ℝ) ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
    calc (ae_x3 n : ℝ) * (H : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) :=
          mul_le_mul hg.hx3_ub hg.hH_ub (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (7 / 8 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hsum_d : ∑ d ∈ Finset.Icc 1 (ae_x3 n), (d.divisors.card : ℝ) ^ 2 ≤
      (n : ℝ) ^ (1 / 4 : ℝ) * (Cdiv + 1) ^ 2 * (n : ℝ) ^ (1 / 2000 : ℝ) := by
    have hterm : ∀ d ∈ Finset.Icc 1 (ae_x3 n), (d.divisors.card : ℝ) ^ 2 ≤ (Cdiv + 1) ^ 2 * (n : ℝ) ^ (1 / 2000 : ℝ) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdn : (d : ℝ) ≤ (n : ℝ) :=
        (show (d : ℝ) ≤ (ae_x3 n : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hd).2).trans
          (hg.hx3_ub.trans ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])))
      have h1 : (d.divisors.card : ℝ) ≤ (Cdiv + 1) * (n : ℝ) ^ (1 / 10000 : ℝ) :=
        (hdiv d hd1).trans (mul_le_mul (by linarith) (Real.rpow_le_rpow (Nat.cast_nonneg _) hdn (by norm_num))
          (by positivity) (by linarith))
      calc (d.divisors.card : ℝ) ^ 2 ≤ ((Cdiv + 1) * (n : ℝ) ^ (1 / 10000 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = (Cdiv + 1) ^ 2 * (n : ℝ) ^ (2 / 10000 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 10000 : ℝ)) 2,
                ← Real.rpow_mul hn_pos.le]; congr 2; norm_num
        _ ≤ (Cdiv + 1) ^ 2 * (n : ℝ) ^ (1 / 2000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) (by positivity)
    calc _ ≤ ∑ _d ∈ Finset.Icc 1 (ae_x3 n), ((Cdiv + 1) ^ 2 * (n : ℝ) ^ (1 / 2000 : ℝ)) := Finset.sum_le_sum hterm
      _ = (ae_x3 n : ℝ) * ((Cdiv + 1) ^ 2 * (n : ℝ) ^ (1 / 2000 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * ((Cdiv + 1) ^ 2 * (n : ℝ) ^ (1 / 2000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hg.hx3_ub (by positivity)
      _ = _ := by ring
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
  have hharm4 : (∑ a ∈ Finset.Icc 1 (ae_x3 n), (1 : ℝ) / (a : ℝ)) ^ 4 ≤ (L : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharm 4
  have h1 : 2 * (Real.log (n : ℝ)) ^ 2 *
      (((n : ℝ) / ((L : ℝ) ^ 20) + 2 * ((ae_x3 n : ℝ) * (H : ℝ))) *
          (∑ a ∈ Finset.Icc 1 (ae_x3 n), (1 : ℝ) / (a : ℝ)) ^ 4 +
        ∑ d ∈ Finset.Icc 1 (ae_x3 n), (d.divisors.card : ℝ) ^ 2) ≤
      2 * (L : ℝ) ^ 2 * (((n : ℝ) / (L : ℝ) ^ 20 + 2 * (n : ℝ) ^ (7 / 8 : ℝ)) * (L : ℝ) ^ 4 +
        (n : ℝ) ^ (1 / 4 : ℝ) * (Cdiv + 1) ^ 2 * (n : ℝ) ^ (1 / 2000 : ℝ)) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hlog2 (by norm_num))
      (add_le_add (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx3H (by norm_num)))
        hharm4 (by positivity) (by positivity)) hsum_d)
      (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  refine h1.trans ?_
  have hexp1 : (n : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hexp2 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2000 : ℝ) ≤ (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hC80_1 : (1 : ℝ) ≤ (Cdiv + 1) ^ 80 := one_le_pow₀ (by linarith)
  have hC80_2 : (Cdiv + 1) ^ 2 ≤ (Cdiv + 1) ^ 80 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL6 : (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 2104 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 2104 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hrew : 2 * (L : ℝ) ^ 2 * (((n : ℝ) / (L : ℝ) ^ 20 + 2 * (n : ℝ) ^ (7 / 8 : ℝ)) * (L : ℝ) ^ 4 +
        (n : ℝ) ^ (1 / 4 : ℝ) * (Cdiv + 1) ^ 2 * (n : ℝ) ^ (1 / 2000 : ℝ)) =
      2 * (n : ℝ) / (L : ℝ) ^ 14 + 4 * (n : ℝ) ^ (7 / 8 : ℝ) * (L : ℝ) ^ 6 +
      2 * (Cdiv + 1) ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2000 : ℝ)) * (L : ℝ) ^ 2 := by
    field_simp [hL_pos.ne']; ring
  rw [hrew]
  have ha : 2 * (n : ℝ) / (L : ℝ) ^ 14 ≤ (10 ^ 5 : ℝ) * (n : ℝ) / (L : ℝ) ^ 14 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le) (by positivity)
  have hb : 4 * (n : ℝ) ^ (7 / 8 : ℝ) * (L : ℝ) ^ 6 ≤
      4 * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 2104 := by
    have h1' : 4 * (n : ℝ) ^ (7 / 8 : ℝ) ≤ (4 * (Cdiv + 1) ^ 80) * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) :=
      mul_le_mul (by linarith) hexp1 (by positivity) (by positivity)
    have h2' := mul_le_mul h1' hL6 (by positivity) (by positivity)
    linarith
  have hc : 2 * (Cdiv + 1) ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2000 : ℝ)) * (L : ℝ) ^ 2 ≤
      2 * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 2104 := by
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC80_2 (by norm_num)) hexp2 (by positivity) (by positivity))
      hL2 (by positivity) (by positivity)
  have hbig_nn : 0 ≤ (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 2104 := by positivity
  linarith

set_option maxHeartbeats 1200000 in
/-- Uniform block `L²` bound on `[0, 1] ∩ ae_x11 n` for all `GoodN n` and all `θ : ℝ`. -/
theorem uniform_block_L2_bound (n : ℕ) (hg : GoodN n)
    {Cdiv : ℝ} (hCdiv : 0 < Cdiv)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ Cdiv * (m : ℝ) ^ (1 / 10000 : ℝ))
    (θ : ℝ) :
    let H := ae_x5 n
    let L := Nat.log 2 (n + 2)
    (∫ α in Set.Icc (0 : ℝ) 1 ∩ ae_x11 n,
      ∑ j ∈ Finset.range (n / H + 1),
        ‖∑ p ∈ blockI n j, Ex ((p : ℝ) * θ) * ae_x7 n p α‖ ^ 2) ≤
    (10 ^ 34 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 14) +
    (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2104) := by
  intro H L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hg.hn_ge])
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [hg.hn_ge])
  have hL_ge30 : (30 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg.hL_ge_30
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  -- Apply Step 2 (decouple + trim via Parseval)
  have hstep2 := step2_decouple_parseval n (by linarith [hg.hn_ge]) hg.hH_pos hg.hx2_le_sqrt hg.hx3_le_sqrt
    (sum_divisor_card_sq_div_le (ae_x3 n)) θ
  have hPars_bd := uniform_pars_bound n hg hCdiv hdiv
  -- Apply Step 3 (dyadic wide arcs) + dyadic D shells + Step 4!
  let f : ℝ → ℝ := fun α =>
    ∑ j ∈ Finset.range (n / H + 1),
      ‖∑ d ∈ decoupledD n j, ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * α)‖ ^ 2
  have hf_cont : Continuous f :=
    continuous_finset_sum _ fun j _ => by
      simpa only [zero_add] using continuous_double_sum_Ex (decoupledD n j) (blockI n j) (ae_c n) (ae_b θ) 0
  have hf_nn : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hf_per : ∀ x, f (x + 1) = f x := by
    intro x; dsimp [f]
    refine Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (congrArg norm
      (Finset.sum_congr rfl fun d _ => congrArg _ (Finset.sum_congr rfl fun p _ => ?_)))
    congr 1
    rw [mul_add, mul_one, Ex_add,
        show ((d * p : ℕ) : ℝ) = (((d * p : ℕ) : ℤ) : ℝ) by push_cast; rfl,
        Ex_int, mul_one]
  have hstep3 := step3_wide_arcs_dyadic n (by linarith [hg.hn_ge]) f hf_cont hf_nn hf_per
  -- Partition decoupledD n j into dyadic D = 2^k shells for k ∈ K_shells = Icc (Nat.log 2 (ae_x2 n)) (Nat.log 2 (ae_x3 n))
  let K_shells := Finset.Icc (Nat.log 2 (ae_x2 n)) (Nat.log 2 (ae_x3 n))
  have hK_card : (K_shells.card : ℝ) ≤ (L : ℝ) := by
    have hsub : K_shells ⊆ Finset.range L := by
      intro k hk
      have hle : k ≤ Nat.log 2 (ae_x3 n) := (Finset.mem_Icc.mp hk).2
      have hlt : Nat.log 2 (ae_x3 n) < L := by
        have hx3_lt : ae_x3 n < (n + 2) / 2 := by
          have h1 : (ae_x3 n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := hg.hx3_ub
          have h2 : 2 * (n : ℝ) ^ (1 / 4 : ℝ) < (n : ℝ) := by
            have h3 : (2 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) := by
              have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 16 ≤ n by linarith [hg.hn_ge])
              have h4 := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 3 / 4)
              have h5 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
                rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
              linarith
            calc 2 * (n : ℝ) ^ (1 / 4 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
                  mul_lt_mul_of_pos_right h3 (by positivity)
              _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
          have h3 : 2 * ae_x3 n < n := by exact_mod_cast (show ((2 * ae_x3 n : ℕ) : ℝ) < (n : ℝ) by push_cast; linarith)
          omega
        have h1 : 2 ^ (Nat.log 2 (ae_x3 n) + 1) ≤ n + 2 := by
          rw [pow_succ, mul_comm]
          have h2 := Nat.pow_log_le_self 2 (show ae_x3 n ≠ 0 by
            have : 1 ≤ ae_x3 n := Nat.le_floor (Real.one_le_rpow hn_ge1 (by norm_num)); omega)
          omega
        have := Nat.le_log_of_pow_le (by norm_num) h1
        omega
      exact Finset.mem_range.mpr (by omega)
    calc (K_shells.card : ℝ) ≤ ((Finset.range L).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (L : ℝ) := by rw [Finset.card_range]
  have hf_dyadic : ∀ α : ℝ, f α ≤
      (L : ℝ) * ∑ k ∈ K_shells, ∑ j ∈ Finset.range (n / H + 1),
        ‖∑ d ∈ (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k),
          ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * α)‖ ^ 2 := by
    intro α
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpart : decoupledD n j = K_shells.biUnion (fun k => (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k)) := by
      ext d; simp only [Finset.mem_biUnion, Finset.mem_filter, K_shells, Finset.mem_Icc]
      constructor
      · intro hd
        have hdIoc := (Finset.mem_filter.mp hd).1
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hdIoc
        refine ⟨Nat.log 2 (d - 1), ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩, hd, ?_, ?_⟩
        · have h1 := Nat.pow_log_le_self 2 (show d - 1 ≠ 0 by
            have h2 : 1 ≤ ae_x2 n := Nat.le_floor (Real.one_le_rpow hn_ge1 (by norm_num)); omega)
          omega
        · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (d - 1)
          rw [pow_succ, mul_comm] at h1; omega
      · rintro ⟨_, _, hd, _, _⟩; exact hd
    have hdisj : Set.PairwiseDisjoint (K_shells : Set ℕ)
        (fun k => (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k)) := by
      intro k1 _ k2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]; intro d hd1 hd2
      obtain ⟨_, h1l, h1u⟩ := Finset.mem_filter.mp hd1
      obtain ⟨_, h2l, h2u⟩ := Finset.mem_filter.mp hd2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * 2 ^ k1 ≤ 2 ^ k2 := by rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have : 2 * 2 ^ k2 ≤ 2 ^ k1 := by rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hgt
        omega
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    have hcs := sq_sum_le_card_mul_sum_sq (s := K_shells)
      (f := fun k => ‖∑ d ∈ (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k),
        ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * α)‖)
    calc _ ≤ (K_shells.card : ℝ) * _ :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le K_shells
            (fun k => ∑ d ∈ (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k),
              ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * α))) 2).trans hcs
      _ ≤ (L : ℝ) * _ := mul_le_mul_of_nonneg_right hK_card (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Combine Step 3 + hf_dyadic + Step 4!
  set Q := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  set ΔR : ℕ → ℝ := fun R => ((256 * Q * L ^ 2 : ℕ) : ℝ) / ((R : ℝ) * (n : ℝ))
  have hr_card : ((Finset.range (Nat.log 2 Q + 1)).card : ℝ) ≤ (L : ℝ) := by
    rw [Finset.card_range]
    have hQ_lt : Q < (n + 2) / 2 := by
      have h1 := hg.h2Q_lt_sqrt
      have h2 := Nat.sqrt_le_self n
      omega
    have h1 : 2 ^ (Nat.log 2 Q + 1) ≤ n + 2 := by
      rw [pow_succ, mul_comm]
      have := Nat.pow_log_le_self 2 (by linarith [hg.hQ_pos])
      omega
    exact_mod_cast Nat.le_log_of_pow_le (by norm_num) h1
  have hwide_bd : ∫ α in Set.Icc (0 : ℝ) 1 ∩ ae_x11 n, f α ≤
      2 * (L : ℝ) ^ 3 * (((10 ^ 32 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30)) +
        ((10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100))) := by
    refine hstep3.trans ?_
    have hper_r : ∀ r ∈ Finset.range (Nat.log 2 Q + 1),
        (∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)), f ((a : ℝ) / (q : ℝ) + β)) ≤
        (L : ℝ) ^ 2 * (((10 ^ 32 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30)) +
          ((10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100))) := by
      intro r hr
      have hr_le : r ≤ Nat.log 2 Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hR1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      have hRQ : 2 ^ r ≤ Q := (Nat.pow_le_pow_right (by norm_num) hr_le).trans (Nat.pow_log_le_self 2 (by linarith [hg.hQ_pos]))
      have hΔR_nn : 0 ≤ ΔR (2 ^ r) := by dsimp [ΔR]; positivity
      have h1 : (∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            ∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)), f ((a : ℝ) / (q : ℝ) + β)) ≤
          (L : ℝ) * ∑ k ∈ K_shells, ∑ j ∈ Finset.range (n / H + 1),
            ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
              ∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)),
                ‖∑ d ∈ (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k),
                  ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2 := by
        have hstep_qa : ∀ q a, (∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)), f ((a : ℝ) / (q : ℝ) + β)) ≤
            (L : ℝ) * ∑ k ∈ K_shells, ∑ j ∈ Finset.range (n / H + 1),
              ∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)),
                ‖∑ d ∈ (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k),
                  ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2 := by
          intro q a
          have hcell_cont : ∀ k j, Continuous (fun β : ℝ =>
              ‖∑ d ∈ (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k),
                ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2) :=
            fun k j => continuous_double_sum_Ex ((decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k))
              (blockI n j) (ae_c n) (ae_b θ) ((a : ℝ) / (q : ℝ))
          have hmono : (∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)), f ((a : ℝ) / (q : ℝ) + β)) ≤
              ∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)),
                (L : ℝ) * ∑ k ∈ K_shells, ∑ j ∈ Finset.range (n / H + 1),
                  ‖∑ d ∈ (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k),
                    ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2 :=
            intervalIntegral.integral_mono_on (by linarith)
              ((hf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
              ((continuous_const.mul (continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun j _ =>
                hcell_cont k j)).intervalIntegrable _ _)
              (fun β _ => hf_dyadic ((a : ℝ) / (q : ℝ) + β))
          refine hmono.trans_eq ?_
          rw [intervalIntegral.integral_const_mul]
          congr 1
          rw [intervalIntegral.integral_finsetSum (fun k _ =>
            (continuous_finset_sum _ fun j _ => hcell_cont k j).intervalIntegrable _ _)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_finsetSum (fun j _ => (hcell_cont k j).intervalIntegrable _ _)]
        calc _ ≤ ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
                (L : ℝ) * ∑ k ∈ K_shells, ∑ j ∈ Finset.range (n / H + 1),
                  ∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)),
                    ‖∑ d ∈ (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k),
                      ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2 :=
              Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ => hstep_qa q a
          _ = _ := by
              let g_cell : ℕ → ℕ → ℕ → ℕ → ℝ := fun k j q a =>
                ∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)),
                  ‖∑ d ∈ (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k),
                    ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2
              change (∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r),
                ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
                  (L : ℝ) * ∑ k ∈ K_shells, ∑ j ∈ Finset.range (n / H + 1), g_cell k j q a) =
                (L : ℝ) * ∑ k ∈ K_shells, ∑ j ∈ Finset.range (n / H + 1),
                  ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
                    g_cell k j q a
              simp_rw [← Finset.mul_sum]
              refine congrArg ((L : ℝ) * ·) ?_
              have hswap2 : ∀ k ∈ K_shells,
                  (∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r),
                    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
                      ∑ j ∈ Finset.range (n / H + 1), g_cell k j q a) =
                  ∑ j ∈ Finset.range (n / H + 1),
                    ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r),
                      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), g_cell k j q a := by
                intro k _
                calc _ = ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r),
                        ∑ j ∈ Finset.range (n / H + 1),
                          ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), g_cell k j q a :=
                      Finset.sum_congr rfl fun q _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm
              calc _ = ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r), ∑ k ∈ K_shells,
                      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
                        ∑ j ∈ Finset.range (n / H + 1), g_cell k j q a :=
                    Finset.sum_congr rfl fun q _ => Finset.sum_comm
                _ = ∑ k ∈ K_shells, ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r),
                      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
                        ∑ j ∈ Finset.range (n / H + 1), g_cell k j q a :=
                    Finset.sum_comm
                _ = _ := Finset.sum_congr rfl hswap2
      refine h1.trans ?_
      have hper_k : ∀ k ∈ K_shells,
          (∑ j ∈ Finset.range (n / H + 1),
            ∑ q ∈ Finset.Ico (2 ^ r) (2 * 2 ^ r), ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
              ∫ β in (-ΔR (2 ^ r))..(ΔR (2 ^ r)),
                ‖∑ d ∈ (decoupledD n j).filter (fun d => 2 ^ k < d ∧ d ≤ 2 * 2 ^ k),
                  ae_c n d * ∑ p ∈ blockI n j, ae_b θ p * Ex (((d * p : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ^ 2) ≤
          ((10 ^ 32 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30)) +
          ((10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100)) := by
        intro k hk
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
        have hD_lb : ae_x2 n < 2 * 2 ^ k := by
          have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (ae_x2 n)
          rw [pow_succ, mul_comm] at h1
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hk_lo))
        have hD_ub : 2 ^ k ≤ ae_x3 n :=
          (Nat.pow_le_pow_right (by norm_num) hk_hi).trans
            (Nat.pow_log_le_self 2 (show ae_x3 n ≠ 0 by
              have : 1 ≤ ae_x3 n := Nat.le_floor (Real.one_le_rpow hn_ge1 (by norm_num)); omega))
        exact step4_dyadic_cell_bound n hg hCdiv hdiv θ hR1 hRQ hD_lb hD_ub
      calc (L : ℝ) * _ ≤ (L : ℝ) * ∑ _k ∈ K_shells,
              (((10 ^ 32 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30)) +
                ((10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_k) hL_pos.le
        _ = (L : ℝ) * ((K_shells.card : ℝ) * _) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * ((L : ℝ) * _) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_card (by positivity)) hL_pos.le
        _ = (L : ℝ) ^ 2 * _ := by ring
    calc 2 * ∑ r ∈ Finset.range (Nat.log 2 Q + 1), _
        ≤ 2 * ∑ _r ∈ Finset.range (Nat.log 2 Q + 1), ((L : ℝ) ^ 2 * _) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_r) (by norm_num)
      _ = 2 * (((Finset.range (Nat.log 2 Q + 1)).card : ℝ) * ((L : ℝ) ^ 2 * _)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((L : ℝ) * ((L : ℝ) ^ 2 * _)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_card (by positivity)) (by norm_num)
      _ = 2 * (L : ℝ) ^ 3 * _ := by ring
  -- Combine hstep2, hPars_bd, and hwide_bd!
  have hwide_simp : 2 * (2 * (L : ℝ) ^ 3 * (((10 ^ 32 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30)) +
        ((10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100)))) ≤
      (4 * 10 ^ 32 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 14) +
      (4 * 10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2104) := by
    have hrew : 2 * (2 * (L : ℝ) ^ 3 * (((10 ^ 32 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 30)) +
          ((10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2100)))) =
        (4 * 10 ^ 32 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 27) +
        (4 * 10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2103) := by
      rw [mul_add, mul_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · have hL30 : (L : ℝ) ^ 30 = (L : ℝ) ^ 3 * (L : ℝ) ^ 27 := by rw [← pow_add]
        rw [hL30]
        field_simp [hL_pos.ne']
        ring
      · have hLpow : (L : ℝ) ^ 3 * (L : ℝ) ^ 2100 = (L : ℝ) ^ 2103 := by rw [← pow_add]
        calc 2 * (2 * (L : ℝ) ^ 3 * ((10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 2100))
            = (4 * 10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 3 * (L : ℝ) ^ 2100) := by ring
          _ = _ := by rw [hLpow]
    rw [hrew]
    refine add_le_add ?_ ?_
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
  dsimp only at hstep2 hPars_bd
  dsimp only [f] at hwide_bd
  dsimp only [H, L] at hwide_bd hwide_simp ⊢
  have h1 : (10 ^ 5 : ℝ) * (n : ℝ) / ((Nat.log 2 (n + 2) : ℝ) ^ 14) +
      (4 * 10 ^ 32 : ℝ) * (n : ℝ) / ((Nat.log 2 (n + 2) : ℝ) ^ 14) ≤
      (10 ^ 34 : ℝ) * (n : ℝ) / ((Nat.log 2 (n + 2) : ℝ) ^ 14) := by
    rw [← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le) (by positivity)
  have h2 : (10 ^ 5 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) ^ 2104) +
      (4 * 10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) ^ 2104) ≤
      (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) ^ 2104) := by
    have hnn : 0 ≤ (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) ^ 2104) := by positivity
    have hrew1 : (10 ^ 5 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) ^ 2104) +
        (4 * 10 ^ 32 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) ^ 2104) =
        (10 ^ 5 + 4 * 10 ^ 32 : ℝ) * ((Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) ^ 2104)) := by ring
    have hrew2 : (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) ^ 2104) =
        (10 ^ 34 : ℝ) * ((Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) ^ 2104)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right (by norm_num) hnn
  linarith [hstep2, hPars_bd, hwide_bd, hwide_simp, h1, h2]

end
end F2Ae58Final

/-- Final target theorem for `L-goldbach-cut-ae58e6d69fd066004e1eae62` (299 pts). -/
theorem Conjectures.Cuts.Taskae58e6d69fd066004e1eae62 :
    have x1 : ℤ → ℝ → ℂ := fun (x1 : ℤ) (x2 : ℝ) => Complex.exp ((↑x1 : ℂ) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I) * (↑x2 : ℂ));
    have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 16 : ℝ)⌋₊;
    have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 4 : ℝ)⌋₊;
    have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | x4.sqrt < x5 ∧ Nat.Prime x5};
    have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (5 / 8 : ℝ)⌋₊;
    have x6 : ℕ → ℕ → ℕ → ℂ := fun (x6 x7 x8 : ℕ) => if (x7, x8) ∈ {x9 ∈ (x4 x6).product (Finset.range (x3 x6 + (1 : ℕ))) | x2 x6 < x9.2 ∧ x2 x6 < x9.1 ∧ x9.2 * x9.1 ≤ x6} then (↑((∑ x9 ∈ x8.divisors with x2 x6 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * Real.log (↑x7 : ℝ)) : ℂ) else (0 : ℂ);
    have x7 : ℕ → ℕ → ℝ → ℂ := fun (x7 x8 : ℕ) (x9 : ℝ) => ∑ x10 ∈ Finset.range (x3 x7 + (1 : ℕ)), x6 x7 x8 x10 * x1 (↑x10 : ℤ) ((↑x8 : ℝ) * x9);
    have x8 : ℕ → Finset (ℕ × ℕ) := fun (x8 : ℕ) => (x4 x8).product (x4 x8);
    have x9 : ℕ → Finset (ℕ × ℕ) := fun (x9 : ℕ) => {x10 ∈ x8 x9 | |(↑x10.1 : ℤ) - (↑x10.2 : ℤ)| ≤ (↑(x5 x9) : ℤ)};
    have x10 : ℕ → Finset (ℕ × ℕ) → ℝ → ℂ := fun (x10 : ℕ) (x11 : Finset (ℕ × ℕ)) (x12 : ℝ) => (∑ x13 ∈ x11, x7 x10 x13.1 x12 * x7 x10 x13.2 x12) * x1 (-(↑x10 : ℤ)) x12;
    have x11 : ℕ → Set ℝ := fun (x11 : ℕ) =>
      have x12 : ℕ := ⌊(↑x11 : ℝ) ^ (1 / 3 : ℝ)⌋₊;
      have x13 : ℕ := (256 : ℕ) * x12 * Nat.log (2 : ℕ) (x11 + (2 : ℕ)) ^ (2 : ℕ);
      {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x12 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑x13 : ℝ) / ((↑x15 : ℝ) * (↑x11 : ℝ))};
    ∀ (x12 : ℝ), (0 : ℝ) < x12 → ∃ (x14 : ℕ), ∀ x15 ≥ x14, Even x15 →
      ‖(∫ (x18 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x11 x15, x10 x15 (x8 x15 \ x9 x15) x18) -
        ∫ (x18 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x11 x15, x10 x15 (x8 x15) x18‖ ≤ x12 * (↑x15 : ℝ) / (2 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 ε hε
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := F2Ae58Part1.divisor_card_le_rpow (ε := 1 / 10000) (by norm_num)
  have h1 := F2Ae58Step45.eventually_div_natLog_pow_le 13 (by norm_num) (C := 4 * (10 ^ 34 : ℝ)) (ε := ε / 4) (by linarith)
  have h2 := F2Ae58Step45.eventually_rpow_mul_log_pow_le (α := 1 / 200) (by norm_num) 2105
    (C := 4 * (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (3 : ℝ) ^ 2105) (ε := ε / 4) (by linarith)
  have hev := (F2Ae58Final.eventually_GoodN.and (h1.and h2))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun n hn _heven => ?_⟩
  obtain ⟨hg, hbd1, hbd2⟩ := hN₀ n hn
  set L := Nat.log 2 (n + 2)
  set H := F2Ae58Common.ae_x5 n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by linarith [hg.hn_ge])
  have hL_ge30 : (30 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg.hL_ge_30
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  -- Apply Step 0 + Step 1 + uniform_block_L2_bound!
  have hS0 := F2Ae58Assembly.step0_diff_le n
  set B : ℝ := (10 ^ 34 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 14) +
      (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2104)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hS1 := F2Ae58Assembly.step1_blocks_dirichlet n hg.hH_pos hB_nn
    (F2Ae58Part1.dirichlet_kernel_L1 H)
    (fun θ => F2Ae58Final.uniform_block_L2_bound n hg hCdiv hdiv θ)
  have hlogH : 3 + 2 * Real.log ((H : ℝ) + 1) ≤ 4 * (L : ℝ) := by
    have hH1 : (H : ℝ) + 1 ≤ (n : ℝ) := by
      have h1' : (H : ℝ) ≤ (n : ℝ) ^ (5 / 8 : ℝ) := hg.hH_ub
      have h2' : (n : ℝ) ^ (5 / 8 : ℝ) + 1 ≤ (n : ℝ) := by
        have h3 : (n : ℝ) ^ (5 / 8 : ℝ) ≤ (n : ℝ) / 2 := by
          have h4 : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
            have : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 256 ≤ n by linarith [hg.hn_ge])
            have h5 := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 3 / 8)
            have h6 : (256 : ℝ) ^ (3 / 8 : ℝ) = 8 := by
              rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith
          have h5 : (n : ℝ) ^ (5 / 8 : ℝ) * 2 ≤ (n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
          rw [← Real.rpow_add hn_pos, show (5 / 8 + 3 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h5
          linarith
        linarith [show (1000 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1000 ≤ n by linarith [hg.hn_ge])]
      linarith
    have hlog_le : Real.log ((H : ℝ) + 1) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hH1
    linarith [hg.hL_ge_log]
  have hstep_tot : (3 + 2 * Real.log ((H : ℝ) + 1)) * B ≤ ε * (n : ℝ) / 2 := by
    have h1' : (3 + 2 * Real.log ((H : ℝ) + 1)) * B ≤ (4 * (L : ℝ)) * B :=
      mul_le_mul_of_nonneg_right hlogH hB_nn
    refine h1'.trans ?_
    dsimp [B]
    have hrew : (4 * (L : ℝ)) * ((10 ^ 34 : ℝ) * (n : ℝ) / ((L : ℝ) ^ 14) +
        (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * ((L : ℝ) ^ 2104)) =
      (4 * (10 ^ 34 : ℝ) / ((L : ℝ) ^ 13)) * (n : ℝ) +
      (4 * (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (-1 / 200 : ℝ) * ((L : ℝ) ^ 2105)) * (n : ℝ) *
        (n : ℝ) ^ (119 / 120 + 1 / 2000 - 1 + 1 / 200 : ℝ) := by
      have hexp : (n : ℝ) ^ (-1 / 200 : ℝ) * (n : ℝ) * (n : ℝ) ^ (119 / 120 + 1 / 2000 - 1 + 1 / 200 : ℝ) =
          (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) := by
        calc (n : ℝ) ^ (-1 / 200 : ℝ) * (n : ℝ) * (n : ℝ) ^ (119 / 120 + 1 / 2000 - 1 + 1 / 200 : ℝ)
            = (n : ℝ) ^ (-1 / 200 : ℝ) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (119 / 120 + 1 / 2000 - 1 + 1 / 200 : ℝ) := by
              rw [Real.rpow_one]
          _ = (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
      have hL13 : (4 * (L : ℝ)) * ((10 ^ 34 : ℝ) * (n : ℝ) / (L : ℝ) ^ 14) =
          (4 * (10 ^ 34 : ℝ) / (L : ℝ) ^ 13) * (n : ℝ) := by field_simp [hL_pos.ne']
      have hL2105_eq : (L : ℝ) * (L : ℝ) ^ 2104 = (L : ℝ) ^ 2105 := (pow_succ' (L : ℝ) 2104).symm
      have hT2_eq : (4 * (L : ℝ)) * ((10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (119 / 120 + 1 / 2000 : ℝ) * (L : ℝ) ^ 2104) =
          (4 * (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (-1 / 200 : ℝ) * ((L : ℝ) ^ 2105)) * (n : ℝ) *
            (n : ℝ) ^ (119 / 120 + 1 / 2000 - 1 + 1 / 200 : ℝ) := by
        rw [← hexp, ← hL2105_eq]
        set C80 : ℝ := (Cdiv + 1) ^ 80
        set L2104 : ℝ := (L : ℝ) ^ 2104
        ring
      rw [mul_add, hL13, hT2_eq]
    rw [hrew]
    have hneg_pow : (n : ℝ) ^ (119 / 120 + 1 / 2000 - 1 + 1 / 200 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ n by linarith [hg.hn_ge])) (by norm_num)
    have hL2105 : (L : ℝ) ^ 2105 ≤ (3 : ℝ) ^ 2105 * (Real.log (n : ℝ)) ^ 2105 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL_pos.le hg.hL_le_3log 2105
    have hterm2 : 4 * (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (-1 / 200 : ℝ) * ((L : ℝ) ^ 2105) ≤ ε / 4 := by
      calc 4 * (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (-1 / 200 : ℝ) * ((L : ℝ) ^ 2105)
          ≤ 4 * (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (-1 / 200 : ℝ) * ((3 : ℝ) ^ 2105 * (Real.log (n : ℝ)) ^ 2105) :=
            mul_le_mul_of_nonneg_left hL2105 (by positivity)
        _ = 4 * (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (3 : ℝ) ^ 2105 * (n : ℝ) ^ (-(1 / 200 : ℝ)) * (Real.log (n : ℝ)) ^ 2105 := by
            rw [show (-1 / 200 : ℝ) = -(1 / 200 : ℝ) by norm_num]
            set C80 : ℝ := (Cdiv + 1) ^ 80
            set c3 : ℝ := (3 : ℝ) ^ 2105
            set cl : ℝ := (Real.log (n : ℝ)) ^ 2105
            ring
        _ ≤ ε / 4 := hbd2
    have h1_mul : (4 * (10 ^ 34 : ℝ) / ((L : ℝ) ^ 13)) * (n : ℝ) ≤ (ε / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hbd1 hn_pos.le
    have h2_mul : (4 * (10 ^ 34 : ℝ) * (Cdiv + 1) ^ 80 * (n : ℝ) ^ (-1 / 200 : ℝ) * ((L : ℝ) ^ 2105)) * (n : ℝ) *
        (n : ℝ) ^ (119 / 120 + 1 / 2000 - 1 + 1 / 200 : ℝ) ≤ (ε / 4) * (n : ℝ) := by
      calc _ ≤ ((ε / 4) * (n : ℝ)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hterm2 hn_pos.le) hneg_pow (by positivity) (by positivity)
        _ = (ε / 4) * (n : ℝ) := mul_one _
    linarith
  exact hS0.trans (hS1.trans hstep_tot)

