import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- The Euler limit proof below is from the project's
   Conjectures/Goldbach/GmSmoothedExplicitFormula.lean (GoldbachR581).
   This local file uses targeted Mathlib imports for isolated checking. -/
open Complex Filter Set MeasureTheory
open scoped Topology BigOperators
namespace GBLinnikWeilDigammaEuler

private noncomputable def gammaEulerKernel (n : ℕ) (x : ℝ) : ℝ :=
  (Ioc (0 : ℝ) (n : ℝ)).indicator (fun t => (1 - t / n) ^ n) x

private theorem gammaEulerKernel_measurable (n : ℕ) : Measurable (gammaEulerKernel n) := by
  unfold gammaEulerKernel
  exact (by fun_prop : Measurable (fun t : ℝ => (1 - t / n) ^ n)).indicator measurableSet_Ioc

private theorem gammaEulerKernel_nonneg_le (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ gammaEulerKernel n x ∧ gammaEulerKernel n x ≤ Real.exp (-x) := by
  by_cases hxn : x ≤ (n : ℝ)
  · rw [gammaEulerKernel, indicator_of_mem (mem_Ioc.mpr ⟨hx, hxn⟩)]
    exact ⟨pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) _,
      Real.one_sub_div_pow_le_exp_neg hxn⟩
  · rw [gammaEulerKernel, indicator_of_notMem (notMem_Ioc_of_gt (lt_of_not_ge hxn))]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩

private theorem tendsto_gammaEulerKernel {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => gammaEulerKernel n x) atTop (𝓝 (Real.exp (-x))) := by
  apply (Real.tendsto_one_add_div_pow_exp (-x)).congr'
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  rw [Nat.ceil_le] at hn
  rw [gammaEulerKernel, indicator_of_mem (mem_Ioc.mpr ⟨hx, hn⟩), neg_div, sub_eq_add_neg]

private theorem integrable_gammaEuler_integrand {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    IntegrableOn (fun x : ℝ => (gammaEulerKernel n x : ℂ) * (x : ℂ) ^ (z - 1)) (Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (z - 1)) (Ioi 0) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hx)).comp continuous_ofReal.continuousAt
  refine (Real.GammaIntegral_convergent hz).mono' ?_ ?_
  · exact (continuous_ofReal.measurable.comp (gammaEulerKernel_measurable n)).aestronglyMeasurable.mul
      (hcont.aestronglyMeasurable measurableSet_Ioi)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hk := gammaEulerKernel_nonneg_le n hx
    rw [norm_mul, Complex.norm_of_nonneg hk.1, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
    exact mul_le_mul_of_nonneg_right hk.2 (Real.rpow_nonneg hx.le _)

private theorem gammaSeq_eq_kernelIntegral {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq z n = ∫ x in Ioi (0 : ℝ), (gammaEulerKernel n x : ℂ) * (x : ℂ) ^ (z - 1) := by
  rw [GammaSeq_eq_approx_Gamma_integral hz hn, intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
  have he : (fun x : ℝ => (gammaEulerKernel n x : ℂ) * (x : ℂ) ^ (z - 1)) =
      (Ioc (0 : ℝ) (n : ℝ)).indicator (fun x => (((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)) := by
    funext x
    by_cases hx : x ∈ Ioc (0 : ℝ) (n : ℝ) <;> simp [gammaEulerKernel, hx]
  rw [he, integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

/-- Uniform convergence of Euler's Gamma approximants on every strip with positive lower
real part and bounded upper real part. The proof dominates the kernel error before integrating. -/
theorem tendstoUniformlyOn_gammaSeq_re_band {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    TendstoUniformlyOn (fun n z => GammaSeq z n) Gamma atTop {z | a ≤ z.re ∧ z.re ≤ b} := by
  let W (x : ℝ) := x ^ (a - 1) + x ^ (b - 1)
  let D (n : ℕ) (x : ℝ) := |Real.exp (-x) - gammaEulerKernel n x| * W x
  let B (x : ℝ) := Real.exp (-x) * W x
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hB : Integrable B ν := by
    have he : B = (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) +
        (fun x : ℝ => Real.exp (-x) * x ^ (b - 1)) := by
      funext x
      simp only [B, W, Pi.add_apply, mul_add]
    rw [he]
    exact (Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hb)
  have hW : Measurable W := by unfold W; fun_prop
  have hDm (n : ℕ) : AEStronglyMeasurable (D n) ν := by
    have hE : Measurable (fun x : ℝ => Real.exp (-x) - gammaEulerKernel n x) :=
      (by fun_prop : Measurable (fun x : ℝ => Real.exp (-x))).sub (gammaEulerKernel_measurable n)
    exact ((continuous_abs.measurable.comp hE).mul hW).aestronglyMeasurable
  have hDb (n : ℕ) : ∀ᵐ x ∂ν, ‖D n x‖ ≤ B x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hk := gammaEulerKernel_nonneg_le n hx
    have hW₀ : 0 ≤ W x := add_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hW₀),
      abs_of_nonneg (sub_nonneg.mpr hk.2)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hk.1) hW₀
  have hD (n : ℕ) : Integrable (D n) ν := hB.mono' (hDm n) (hDb n)
  have hlim : Tendsto (fun n => ∫ x, D n x ∂ν) atTop (𝓝 (0 : ℝ)) := by
    have ht : ∀ᵐ x ∂ν, Tendsto (fun n => D n x) atTop (𝓝 ((0 : ℝ → ℝ) x)) := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      have hc : Tendsto (fun _ : ℕ => Real.exp (-x)) atTop (𝓝 (Real.exp (-x))) := tendsto_const_nhds
      simpa only [D, Pi.zero_apply, sub_self, abs_zero, zero_mul] using
        ((hc.sub (tendsto_gammaEulerKernel hx)).abs).mul_const (W x)
    simpa only [Pi.zero_apply, integral_zero] using
      tendsto_integral_of_dominated_convergence B hDm hB hDb ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hlim).2 _ hε, eventually_ne_atTop 0] with n hlt hn z hz
  obtain ⟨haz, hzb⟩ := hz
  have hz₀ : 0 < z.re := ha.trans_le haz
  rw [dist_eq_norm, Gamma_eq_integral hz₀, GammaIntegral, gammaSeq_eq_kernelIntegral hz₀ hn,
    ← integral_sub (GammaIntegral_convergent hz₀) (integrable_gammaEuler_integrand hz₀ n)]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (hD n) ?_) hlt
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hpow : x ^ (z.re - 1) ≤ W x := by
    rcases le_total x 1 with hx₁ | hx₁
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))
  simp only [← sub_mul, ← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs,
    norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, D]
  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

theorem tendstoLocallyUniformlyOn_gammaSeq_right :
    TendstoLocallyUniformlyOn (fun n z => GammaSeq z n) Gamma atTop {z | 0 < z.re} := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε z hz
  have hz₀ : 0 < z.re := hz
  let t : Set ℂ := {w | z.re / 2 ≤ w.re ∧ w.re ≤ z.re + 1}
  have ht₁ : ∀ᶠ w in 𝓝 z, z.re / 2 < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp; linarith)
  have ht₂ : ∀ᶠ w in 𝓝 z, w.re < z.re + 1 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by dsimp; linarith)
  have ht : t ∈ 𝓝 z := by
    filter_upwards [ht₁, ht₂] with w h₁ h₂
    exact ⟨h₁.le, h₂.le⟩
  exact ⟨t, nhdsWithin_le_nhds ht,
    Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_gammaSeq_re_band
      (by positivity : 0 < z.re / 2) (by positivity : 0 < z.re + 1)) ε hε⟩

private theorem gammaEulerDenom_term_ne_zero {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    z + (j : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem differentiableAt_gammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    DifferentiableAt ℂ (fun w => GammaSeq w n) z := by
  unfold GammaSeq
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ((differentiableAt_id.const_cpow (.inl hn₀)).mul_const _).div ?_ ?_
  · exact .fun_finsetProd fun j _ => differentiableAt_id.add_const (j : ℂ)
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => gammaEulerDenom_term_ne_zero hz j

/-- Euler's product approximants give the logarithmic derivative of Gamma as an explicit
limit of finite reciprocal sums on the right half-plane. -/
theorem tendsto_euler_digamma {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => Complex.log (n : ℂ) -
      ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹) atTop (𝓝 (digamma z)) := by
  have hd : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun w => GammaSeq w n) {w | 0 < w.re} := by
    filter_upwards [eventually_ne_atTop 0] with n hn w hw
    exact (differentiableAt_gammaSeq hw hn).differentiableWithinAt
  have ht := Complex.logDeriv_tendsto (isOpen_lt continuous_const Complex.continuous_re) hz
    tendstoLocallyUniformlyOn_gammaSeq_right hd (Gamma_ne_zero_of_re_pos hz)
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  let p (w : ℂ) := (n : ℂ) ^ w
  let q (w : ℂ) := ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpn : p z ≠ 0 := cpow_ne_zero_iff.mpr (.inl hn₀)
  have hpd : HasDerivAt p (p z * Complex.log (n : ℂ)) z := by
    simpa only [p, id_eq, mul_one] using (hasDerivAt_id z).const_cpow (.inl hn₀)
  have hqn : q z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => gammaEulerDenom_term_ne_zero hz j
  have hqd : DifferentiableAt ℂ q z := .fun_finsetProd fun j _ => differentiableAt_id.add_const (j : ℂ)
  have hpl : logDeriv p z = Complex.log (n : ℂ) := by
    rw [logDeriv_apply, hpd.deriv, mul_div_cancel_left₀ _ hpn]
  have hql : logDeriv q z = ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹ := by
    unfold q
    rw [logDeriv_fun_prod (f := fun (j : ℕ) (w : ℂ) => w + (j : ℂ))
      (fun j _ => gammaEulerDenom_term_ne_zero hz j)
      (fun j _ => differentiableAt_id.add_const (j : ℂ))]
    apply Finset.sum_congr rfl
    intro j _
    simp [logDeriv_apply, one_div]
  change logDeriv (fun w => (p w * (n.factorial : ℂ)) / q w) z = _
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [logDeriv_fun_div (f := fun w => p w * (n.factorial : ℂ)) (g := q) z
    (mul_ne_zero hpn hf) hqn (hpd.differentiableAt.mul_const _) hqd,
    logDeriv_mul_const z _ hf, hpl, hql]


#print axioms tendsto_euler_digamma
end GBLinnikWeilDigammaEuler
