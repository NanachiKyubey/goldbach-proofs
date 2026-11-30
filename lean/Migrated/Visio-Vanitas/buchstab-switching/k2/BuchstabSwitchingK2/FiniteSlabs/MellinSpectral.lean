import BuchstabSwitchingK2.FiniteSlabs.ComplementaryWindows
import BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import BuchstabSwitchingK2.External.SmoothExplicitFormula.BochnerWeilExplicitFormula
import BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import BuchstabSwitchingK2.External.CitedPremisesK2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Critical-Line Mellin Trilinear Factorization, Fourier Ramp Variation & GRH Poisson Zero-Density (`MellinSpectral.lean`)

Provides the complete Mellin-spectral and zero-density layer for the uniform finite-slab Chen
`1 + 2` engine (`42.83 ≤ log N ≤ 922`) in Lean `v4.36.0` (zero `sorry`, zero custom `axiom`):

1. **Critical-Line (`Re s = 1/2`) Mellin Kernels & Trilinear Factorization**:
   - Exact Mellin transforms for `1 / (s * (s + 1))` (Cesàro), `1 / ((s + 1) * (s + 2))`
     (quadratic Beta), the truncated `W_J` kernel (with the sharp `J ≤ 4` discount bound
     `betaLogMellinBound`), and the log-smoothed linear kernel
     `(exp ((s + 1) * Δ) - 1) / (Δ * (s + 1)^2)`;
   - Critical-line trilinear Mellin factorization (`trilinear_mellin_factorization_crit` and
     specializations for Cesàro, quadratic Beta, `W_J`, and log-smoothed linear);
   - Exact normalized Mellin kernel moments for both quadratic (`beta_kernel_moments`) and
     log-smoothed linear (`kernel_moments`) regimes.
2. **Fourier Trapezoid / Ramp Variation Bounds** (`zerokernel`, eqs. 9 & 26):
   - 0th-order (`windowIntegral`), 1st-order (`2 / a`), 2nd-order (`jumps + variation`), and
     3-piece endpoint variation bounds on `trapezoidFourier`.
3. **Sharp Digamma Bounds & GRH Poisson Zero-Density for `α ∈ (1/2, 5/2]` (Rigor Fix #3)**:
   - Proves `re_digamma_le_log_norm` and `norm_digamma_le_log` directly from
     `BochnerWeilExplicitFormula.digamma_eq_gaussDigamma`;
   - Proves `grh_poisson_zero_density_primitive` with literally clamped `clampedGAlpha α ≥ 0`
     directly from `hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise`.
4. **Wide-Zero-Bin `arctan` Tail Bounds** (`zero_interval_count`, eq. 27):
   - Proves `zeroIntervalCount_pointwise`, `zeroIntervalCount_arctan`,
     `log_four_add_shift_le`, and `wideZeroBin_tail_bound`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology Metric ArithmeticFunction
open BuchstabSwitchingK2.SmoothExplicitFormula

noncomputable section

/-! ## Part 1: Critical-Line (`Re s = 1/2`) Mellin Kernels & Trilinear Factorization -/

/-- Quadratic Beta weight kernel `u * (1 - u)` on `(0, 1]`, zero elsewhere. -/
def quadKernelC (u : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u -
    (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (2 : ℂ)) u

/-- Exact Mellin transform `1 / ((s + 1) * (s + 2))` of `quadKernelC`. -/
def mellinQuad (s : ℂ) : ℂ :=
  1 / ((s + 1) * (s + 2))

/-- Cesàro kernel `(1 - u)` on `(0, 1]`, matching `CesaroExplicitFormula`. -/
def cesaroKernelC (u : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (0 : ℂ)) u -
    (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u

/-- Truncated quadratic majorant kernel `W_J(L, u) / L` on `(0, 1]`. -/
def quadMajorantKernelC (J : ℕ) (L : ℝ) (u : ℝ) : ℂ :=
  quadKernelC u -
    (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc 1 J,
      (1 / ((j : ℂ))) *
        ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
         (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)

/-- Exact Mellin transform of `quadMajorantKernelC J L`. -/
def mellinQuadMajorant (J : ℕ) (L : ℝ) (s : ℂ) : ℂ :=
  mellinQuad s -
    (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc 1 J,
      1 / ((j : ℂ) * (s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ)))

/-- Log-smoothed linear kernel `u * φ_Δ(u)` on `(0, ∞)` where `φ_Δ(u) = 1` on `(0, 1]`,
    `1 - log u / Δ` on `(1, exp Δ]`, and `0` above `exp Δ`. -/
def logSmoothLinearKernelC (Δ : ℝ) (u : ℝ) : ℂ :=
  if 0 < u then
    if u ≤ 1 then (u : ℂ)
    else if u ≤ Real.exp Δ then ((u * (1 - Real.log u / Δ) : ℝ) : ℂ)
    else 0
  else 0

/-- Exact Mellin transform `(exp ((s + 1) * Δ) - 1) / (Δ * (s + 1)^2)` of `logSmoothLinearKernelC Δ`. -/
def mellinLogSmoothLinear (Δ : ℝ) (s : ℂ) : ℂ :=
  (Complex.exp ((s + 1) * (Δ : ℂ)) - 1) / ((Δ : ℂ) * (s + 1) ^ 2)

theorem quadKernelC_eq_of_pos {u : ℝ} (hu : 0 < u) :
    quadKernelC u = if u ≤ 1 then ((u * (1 - u) : ℝ) : ℂ) else 0 := by
  unfold quadKernelC
  by_cases hu1 : u ≤ 1
  · have hmem : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
    simp only [Set.indicator_of_mem hmem, hu1, ↓reduceIte, cpow_one]
    have h2 : (u : ℂ) ^ (2 : ℂ) = (u : ℂ) ^ (2 : ℕ) := Complex.cpow_natCast (u : ℂ) 2
    rw [h2]
    push_cast
    ring
  · have hnot : u ∉ Set.Ioc (0 : ℝ) 1 := fun h => hu1 h.2
    simp [hu1]

theorem continuousAt_quadKernelC {u : ℝ} (hu : 0 < u) : ContinuousAt quadKernelC u := by
  let g : ℝ → ℂ := fun t => ((t * max (1 - t) 0 : ℝ) : ℂ)
  have hg : Continuous g :=
    Complex.continuous_ofReal.comp
      (continuous_id.mul ((continuous_const.sub continuous_id).max continuous_const))
  have hev : g =ᶠ[𝓝 u] quadKernelC := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
    rw [quadKernelC_eq_of_pos ht]
    dsimp [g]
    by_cases ht1 : t ≤ 1
    · simp [ht1]
    · simp [ht1, max_eq_right (by linarith : 1 - t ≤ 0)]
  exact hg.continuousAt.congr hev

theorem continuousAt_cesaroKernelC {u : ℝ} (hu : 0 < u) : ContinuousAt cesaroKernelC u := by
  let g : ℝ → ℂ := fun t => ((max (1 - t) 0 : ℝ) : ℂ)
  have hg : Continuous g :=
    Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)
  have hev : g =ᶠ[𝓝 u] cesaroKernelC := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
    unfold cesaroKernelC
    dsimp [g]
    by_cases ht1 : t ≤ 1
    · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
      simp [Set.indicator_of_mem hmem, max_eq_left (by linarith : 0 ≤ 1 - t), cpow_zero, cpow_one]
    · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [Set.indicator_of_notMem hnot, max_eq_right (by linarith : 1 - t ≤ 0)]
  exact hg.continuousAt.congr hev

theorem continuousAt_quadMajorantKernelC (J : ℕ) (L : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (quadMajorantKernelC J L) u := by
  have hterm : ∀ j : ℕ, ContinuousAt
      (fun t : ℝ =>
        (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 1 : ℕ) : ℂ)) t -
        (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 2 : ℕ) : ℂ)) t) u := by
    intro j
    let g : ℝ → ℂ := fun t => ((t ^ (j + 1) * max (1 - t) 0 : ℝ) : ℂ)
    have hg : Continuous g :=
      Complex.continuous_ofReal.comp
        ((continuous_pow (j + 1)).mul ((continuous_const.sub continuous_id).max continuous_const))
    have hev : g =ᶠ[𝓝 u] fun t : ℝ =>
        (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 1 : ℕ) : ℂ)) t -
        (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 2 : ℕ) : ℂ)) t := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
      dsimp [g]
      by_cases ht1 : t ≤ 1
      · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
        simp only [Set.indicator_of_mem hmem, max_eq_left (by linarith : 0 ≤ 1 - t)]
        rw [Complex.cpow_natCast, Complex.cpow_natCast]
        push_cast
        rw [pow_succ]
        ring
      · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h => ht1 h.2
        simp [Set.indicator_of_notMem hnot, max_eq_right (by linarith : 1 - t ≤ 0)]
    exact hg.continuousAt.congr hev
  unfold quadMajorantKernelC
  refine (continuousAt_quadKernelC hu).sub (continuousAt_const.mul ?_)
  induction Finset.Icc 1 J using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert j s hj ih =>
    have heq : (fun t : ℝ => ∑ i ∈ insert j s, (1 / (i : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((i + 1 : ℕ) : ℂ)) t -
           (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((i + 2 : ℕ) : ℂ)) t)) =
        fun t : ℝ => (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 1 : ℕ) : ℂ)) t -
           (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((j + 2 : ℕ) : ℂ)) t) +
        ∑ i ∈ s, (1 / (i : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((i + 1 : ℕ) : ℂ)) t -
           (Set.Ioc (0 : ℝ) 1).indicator (fun x : ℝ => (x : ℂ) ^ ((i + 2 : ℕ) : ℂ)) t) := by
      ext t; exact Finset.sum_insert hj
    rw [heq]
    exact (continuousAt_const.mul (hterm j)).add ih

theorem continuousAt_logSmoothLinearKernelC {Δ : ℝ} (hΔ : 0 < Δ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (logSmoothLinearKernelC Δ) u := by
  let h0 : ℝ → ℝ := fun t => 1 - Real.log t / Δ
  have hh0 : ContinuousAt h0 u :=
    continuousAt_const.sub ((Real.continuousAt_log hu.ne').div_const Δ)
  have hh1 : ContinuousAt (fun t : ℝ => max (0 : ℝ) (h0 t)) u :=
    continuousAt_const.max hh0
  have hh2 : ContinuousAt (fun t : ℝ => min (1 : ℝ) (max (0 : ℝ) (h0 t))) u :=
    continuousAt_const.min hh1
  have hg_real : ContinuousAt (fun t : ℝ => t * min (1 : ℝ) (max (0 : ℝ) (h0 t))) u :=
    continuousAt_id.mul hh2
  let g : ℝ → ℂ := fun t => ((t * min (1 : ℝ) (max (0 : ℝ) (h0 t)) : ℝ) : ℂ)
  have hg : ContinuousAt g u := Complex.continuous_ofReal.continuousAt.comp hg_real
  have hev : g =ᶠ[𝓝 u] logSmoothLinearKernelC Δ := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
    unfold logSmoothLinearKernelC
    dsimp [g, h0]
    simp only [ht, ↓reduceIte]
    by_cases ht1 : t ≤ 1
    · have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
      have hge1 : 1 ≤ 1 - Real.log t / Δ := by
        have : Real.log t / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hΔ.le
        linarith
      simp [ht1, max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
    · push Not at ht1
      have hlog_pos : 0 < Real.log t := Real.log_pos ht1
      by_cases hte : t ≤ Real.exp Δ
      · have hlog_le : Real.log t ≤ Δ := (Real.log_le_iff_le_exp ht).mpr hte
        have hnn : 0 ≤ 1 - Real.log t / Δ := by
          have : Real.log t / Δ ≤ 1 := (div_le_one hΔ).mpr hlog_le
          linarith
        have hle1 : 1 - Real.log t / Δ ≤ 1 := by
          have : 0 ≤ Real.log t / Δ := div_nonneg hlog_pos.le hΔ.le
          linarith
        simp [not_le.mpr ht1, hte, max_eq_right hnn, min_eq_right hle1]
      · push Not at hte
        have hlog_gt : Δ < Real.log t := (Real.lt_log_iff_exp_lt ht).mpr hte
        have hnp : 1 - Real.log t / Δ ≤ 0 := by
          have : 1 < Real.log t / Δ := (one_lt_div hΔ).mpr hlog_gt
          linarith
        simp [not_le.mpr ht1, not_le.mpr hte, max_eq_left hnp]
  exact hg.congr hev

/-- Exact Mellin transform of `cesaroKernelC`: `1 / (s * (s + 1))` on `0 < s.re`. -/
theorem hasMellin_cesaroKernelC {s : ℂ} (hs : 0 < s.re) :
    HasMellin cesaroKernelC s (mellinCesaro s) := by
  have h0 := hasMellin_cpow_Ioc (0 : ℂ) (s := s) (by simp [hs])
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub h0.1 h1.1
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  rw [h0.2, h1.2, add_zero]
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  unfold mellinCesaro
  field_simp [hs0, hs1]
  ring

/-- Exact Mellin transform of `quadKernelC`: `1 / ((s + 1) * (s + 2))` on `-1 < s.re`. -/
theorem hasMellin_quadKernelC {s : ℂ} (hs : -1 < s.re) :
    HasMellin quadKernelC s (mellinQuad s) := by
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h2 := hasMellin_cpow_Ioc (2 : ℂ) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub h1.1 h2.1
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  rw [h1.2, h2.2]
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hs2 : s + 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  unfold mellinQuad
  field_simp [hs1, hs2]
  ring

private lemma integrable_finset_sum' {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hf_i : Integrable (f i) μ := hf i (Finset.mem_insert_self i t)
    have hf_t : ∀ j ∈ t, Integrable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq]
    exact hf_i.add (ih hf_t)

private lemma integral_finset_sum' {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hf_i : Integrable (f i) μ := hf i (Finset.mem_insert_self i t)
    have hf_t : ∀ j ∈ t, Integrable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq, integral_add hf_i (integrable_finset_sum' t hf_t), ih hf_t, Finset.sum_insert hi]

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hf_i : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have hf_t : ∀ j ∈ t, IntervalIntegrable (f j) volume a b := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [heq]
    exact hf_i.add (ih hf_t)

private lemma continuous_finset_sum' {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i t hi ih =>
    have heq : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hf_i : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have hf_t : ∀ j ∈ t, IntervalIntegrable (f j) volume a b := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x => ∑ j ∈ insert i t, f j x) = fun x => f i x + ∑ j ∈ t, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [heq, intervalIntegral.integral_add hf_i (intervalIntegrable_finset_sum' t hf_t), ih hf_t, Finset.sum_insert hi]

/-- Exact Mellin transform of `quadMajorantKernelC J L` on `-1 < s.re`. -/
theorem hasMellin_quadMajorantKernelC (J : ℕ) (L : ℝ) {s : ℂ} (hs : -1 < s.re) :
    HasMellin (quadMajorantKernelC J L) s (mellinQuadMajorant J L s) := by
  have hq := hasMellin_quadKernelC hs
  have hterm : ∀ j ∈ Finset.Icc 1 J,
      HasMellin
        (fun u : ℝ =>
          (1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u))
        s (1 / ((j : ℂ) * (s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ)))) := by
    intro j hj
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
    have hre1 : 0 < s.re + (((j + 1 : ℕ) : ℂ)).re := by
      simp only [Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]; linarith
    have hre2 : 0 < s.re + (((j + 2 : ℕ) : ℂ)).re := by
      simp only [Nat.cast_add, Nat.cast_ofNat, add_re, natCast_re, re_ofNat]; linarith
    have hm1 := hasMellin_cpow_Ioc (((j + 1 : ℕ) : ℂ)) (s := s) hre1
    have hm2 := hasMellin_cpow_Ioc (((j + 2 : ℕ) : ℂ)) (s := s) hre2
    have hsub := hasMellin_sub hm1.1 hm2.1
    have hmc : MellinConvergent
        (fun u => (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s := by
      unfold MellinConvergent
      have heq : (fun u : ℝ => (u : ℂ) ^ (s - 1) • ((1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u))) =
          fun u : ℝ => (1 / (j : ℂ)) * ((u : ℂ) ^ (s - 1) •
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) := by
        ext u; simp [smul_eq_mul]; ring
      rw [heq]; exact hsub.1.const_mul (1 / (j : ℂ))
    refine ⟨hmc, ?_⟩
    rw [show mellin (fun u => (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s =
        (1 / (j : ℂ)) * mellin (fun u =>
          (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
          (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u) s from by
      unfold mellin
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp [smul_eq_mul]; ring]
    rw [hsub.2, hm1.2, hm2.2]
    have hs1 : s + ((j + 1 : ℕ) : ℂ) ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    have hs2 : s + ((j + 2 : ℕ) : ℂ) ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    have hdiff : s + ((j + 2 : ℕ) : ℂ) - (s + ((j + 1 : ℕ) : ℂ)) = 1 := by push_cast; ring
    field_simp [hj_ne, hs1, hs2]
    push_cast; ring
  have hsum_mc : MellinConvergent
      (fun u => ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
        ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
         (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s := by
    unfold MellinConvergent
    have heq : (fun u : ℝ => (u : ℂ) ^ (s - 1) •
        ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) =
        fun u : ℝ => ∑ j ∈ Finset.Icc 1 J, (u : ℂ) ^ (s - 1) •
          ((1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) := by
      ext u; simp [Finset.mul_sum]
    rw [heq]
    exact integrable_finset_sum' _ fun j hj => (hterm j hj).1
  have hsum_val : mellin
      (fun u => ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
        ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
         (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s =
      ∑ j ∈ Finset.Icc 1 J,
        1 / ((j : ℂ) * (s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ))) := by
    unfold mellin
    have heq : (fun u : ℝ => (u : ℂ) ^ (s - 1) •
        ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) =
        fun u : ℝ => ∑ j ∈ Finset.Icc 1 J, (u : ℂ) ^ (s - 1) •
          ((1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) := by
      ext u; simp [Finset.mul_sum]
    rw [heq, integral_finset_sum' _ fun j hj => (hterm j hj).1]
    exact Finset.sum_congr rfl fun j hj => (hterm j hj).2
  have htail_mc : MellinConvergent
      (fun u => (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
        ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
         (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s := by
    unfold MellinConvergent
    have heq : (fun u : ℝ => (u : ℂ) ^ (s - 1) • ((1 / (L : ℂ)) *
          ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u))) =
        fun u : ℝ => (1 / (L : ℂ)) * ((u : ℂ) ^ (s - 1) •
          ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
            ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
             (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) := by
      ext u; simp [smul_eq_mul]; ring
    rw [heq]; exact hsum_mc.const_mul (1 / (L : ℂ))
  have hsub := hasMellin_sub hq.1 htail_mc
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  rw [hq.2]
  unfold mellinQuadMajorant
  congr 1
  rw [show mellin (fun u => (1 / (L : ℂ)) *
        ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s =
      (1 / (L : ℂ)) * mellin (fun u =>
        ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
          ((Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 1 : ℕ) : ℂ)) u -
           (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ ((j + 2 : ℕ) : ℂ)) u)) s from by
    unfold mellin
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [smul_eq_mul]; ring]
  rw [hsum_val]

/-- Exact Mellin transform of `logSmoothLinearKernelC Δ`:
    `(exp ((s + 1) * Δ) - 1) / (Δ * (s + 1)^2)` for `0 < Δ` and `-1 < s.re`. -/
theorem hasMellin_logSmoothLinearKernelC {Δ : ℝ} (hΔ : 0 < Δ) {s : ℂ} (hs : -1 < s.re) :
    HasMellin (logSmoothLinearKernelC Δ) s (mellinLogSmoothLinear Δ s) := by
  have h1_lt_e : (1 : ℝ) < Real.exp Δ := Real.one_lt_exp_iff.mpr hΔ
  have ha_re : 0 < (s + 1).re := by simp; linarith
  have ha_ne : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos ha_re
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) • logSmoothLinearKernelC Δ u
  have hf_zero_gt : ∀ u : ℝ, Real.exp Δ < u → f u = 0 := fun u hu => by
    have hu_pos : 0 < u := lt_trans (Real.exp_pos Δ) hu
    have hnot1 : ¬ u ≤ 1 := not_le.mpr (lt_trans h1_lt_e hu)
    have hnote : ¬ u ≤ Real.exp Δ := not_le.mpr hu
    simp [f, logSmoothLinearKernelC, hu_pos, hnot1, hnote]
  have hf_on_1 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, f u = (u : ℂ) ^ s := fun u hu => by
    simp only [f, logSmoothLinearKernelC, hu.1, hu.2, ↓reduceIte, smul_eq_mul]
    have hmul := Complex.cpow_add (s - 1) 1 (Complex.ofReal_ne_zero.mpr hu.1.ne')
    rw [cpow_one, show s - 1 + 1 = s by ring] at hmul
    exact hmul.symm
  have hf_on_2 : ∀ u ∈ Set.Ioc (1 : ℝ) (Real.exp Δ),
      f u = (u : ℂ) ^ s * (1 - ((Real.log u : ℝ) : ℂ) / (Δ : ℂ)) := fun u hu => by
    have hu_pos : 0 < u := lt_trans zero_lt_one hu.1
    have hnot1 : ¬ u ≤ 1 := not_le.mpr hu.1
    simp only [f, logSmoothLinearKernelC, hu_pos, hnot1, hu.2, ↓reduceIte, smul_eq_mul]
    push_cast
    have hmul : (u : ℂ) ^ (s - 1) * (u : ℂ) = (u : ℂ) ^ s := by
      have := Complex.cpow_add (s - 1) 1 (Complex.ofReal_ne_zero.mpr hu_pos.ne')
      rw [cpow_one, show s - 1 + 1 = s by ring] at this
      exact this.symm
    calc (u : ℂ) ^ (s - 1) * ((u : ℂ) * (1 - (Real.log u : ℂ) / (Δ : ℂ)))
        = ((u : ℂ) ^ (s - 1) * (u : ℂ)) * (1 - (Real.log u : ℂ) / (Δ : ℂ)) := by ring
      _ = (u : ℂ) ^ s * (1 - (Real.log u : ℂ) / (Δ : ℂ)) := by rw [hmul]
  -- Integrability on `(0, 1]` from `hasMellin_cpow_Ioc 1`
  have hint1 : IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume := by
    have hcp := (hasMellin_cpow_Ioc (1 : ℂ) (s := s) ha_re).1
    have hcp_ioc : IntegrableOn (fun u : ℝ => (u : ℂ) ^ s) (Set.Ioc (0 : ℝ) 1) volume := by
      refine (hcp.mono_set Set.Ioc_subset_Ioi_self).congr_fun (fun u hu => ?_) measurableSet_Ioc
      simp only [Set.indicator_of_mem hu, smul_eq_mul]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.1.ne')]
      ring_nf
    exact hcp_ioc.congr_fun (fun u hu => (hf_on_1 u hu).symm) measurableSet_Ioc
  -- Integrability on `(1, exp Δ]` by continuity on compact `[1, exp Δ]`
  have hint2_cont : ContinuousOn
      (fun u : ℝ => (u : ℂ) ^ s * (1 - (Real.log u : ℂ) / (Δ : ℂ)))
      (Set.Icc (1 : ℝ) (Real.exp Δ)) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ s) u :=
      (Complex.continuousAt_ofReal_cpow_const u s (Or.inr hu_pos.ne'))
    have h2 : ContinuousAt (fun t : ℝ => (1 : ℂ) - (Real.log t : ℂ) / (Δ : ℂ)) u :=
      continuousAt_const.sub
        ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu_pos.ne')).div_const _)
    exact (h1.mul h2).continuousWithinAt
  have hint2 : IntegrableOn f (Set.Ioc (1 : ℝ) (Real.exp Δ)) volume := by
    have hi := (hint2_cont.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
    exact hi.congr_fun (fun u hu => (hf_on_2 u hu).symm) measurableSet_Ioc
  have hint3 : IntegrableOn f (Set.Ioi (Real.exp Δ)) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi (Real.exp Δ))).congr_fun
      (fun u hu => (hf_zero_gt u hu).symm) measurableSet_Ioi
  have hunion1 : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (Real.exp Δ) ∪ Set.Ioi (Real.exp Δ) :=
    (Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos Δ).le).symm
  have hunion2 : Set.Ioc (0 : ℝ) (Real.exp Δ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc 1 (Real.exp Δ) :=
    (Set.Ioc_union_Ioc_eq_Ioc zero_le_one h1_lt_e.le).symm
  have hint_all : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    rw [hunion1, hunion2]
    exact (hint1.union hint2).union hint3
  refine ⟨hint_all, ?_⟩
  unfold mellin
  change ∫ u in Set.Ioi (0 : ℝ), f u = mellinLogSmoothLinear Δ s
  rw [hunion1, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi (hunion2 ▸ hint1.union hint2) hint3]
  have hzero3 : ∫ u in Set.Ioi (Real.exp Δ), f u = 0 := by
    rw [setIntegral_congr_fun (s := Set.Ioi (Real.exp Δ)) measurableSet_Ioi
      (fun u hu => hf_zero_gt u hu), integral_zero]
  rw [hzero3, add_zero, hunion2, setIntegral_union
    (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2]
  -- Evaluate `(0, 1]` integral = `1 / (s + 1)`
  have hval1 : ∫ u in Set.Ioc (0 : ℝ) 1, f u = 1 / (s + 1) := by
    have hcp := hasMellin_cpow_Ioc (1 : ℂ) (s := s) ha_re
    rw [← hcp.2]
    unfold mellin
    conv_lhs =>
      rw [show Set.Ioc (0 : ℝ) 1 = Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 from
          (Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self).symm,
        ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    by_cases hu1 : u ≤ 1
    · have hmem : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
      rw [Set.indicator_of_mem hmem, hf_on_1 u hmem, Set.indicator_of_mem hmem, smul_eq_mul,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
      ring_nf
    · have hnot : u ∉ Set.Ioc (0 : ℝ) 1 := fun h => hu1 h.2
      simp [Set.indicator_of_notMem hnot]
  -- Evaluate `(1, exp Δ]` integral via FTC on `F(u) = ((1 - log u / Δ) / (s + 1) + 1 / (Δ * (s + 1)^2)) * u^(s + 1)`
  have hval2 : ∫ u in Set.Ioc (1 : ℝ) (Real.exp Δ), f u =
      mellinLogSmoothLinear Δ s - 1 / (s + 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hf_on_2,
      ← intervalIntegral.integral_of_le h1_lt_e.le]
    let F : ℝ → ℂ := fun u =>
      ((1 - (Real.log u : ℂ) / (Δ : ℂ)) / (s + 1) + 1 / ((Δ : ℂ) * (s + 1) ^ 2)) *
        (u : ℂ) ^ (s + 1)
    have hF_deriv : ∀ u ∈ Set.uIcc (1 : ℝ) (Real.exp Δ),
        HasDerivAt F ((u : ℂ) ^ s * (1 - (Real.log u : ℂ) / (Δ : ℂ))) u := by
      intro u hu
      rw [Set.uIcc_of_le h1_lt_e.le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hd_log : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((u : ℂ)⁻¹) u := by
        simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log hu_pos.ne').ofReal_comp
      have hd_pre : HasDerivAt
          (fun t : ℝ => (1 - (Real.log t : ℂ) / (Δ : ℂ)) / (s + 1) + 1 / ((Δ : ℂ) * (s + 1) ^ 2))
          (-((u : ℂ)⁻¹ / (Δ : ℂ)) / (s + 1)) u := by
        have h1 := ((hasDerivAt_const u (1 : ℂ)).fun_sub (hd_log.div_const (Δ : ℂ))).div_const (s + 1)
        simpa using h1.add_const (1 / ((Δ : ℂ) * (s + 1) ^ 2))
      have hd_pow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (s + 1))
          ((s + 1) * (u : ℂ) ^ s) u := by
        have hcexp : HasDerivAt (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (s + 1)))
            (Complex.exp ((Real.log u : ℂ) * (s + 1)) * ((u : ℂ)⁻¹ * (s + 1))) u :=
          (hd_log.mul_const (s + 1)).cexp
        have hev : (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (s + 1))) =ᶠ[𝓝 u]
            fun t : ℝ => (t : ℂ) ^ (s + 1) := by
          filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu_pos)] with t (ht : 0 < t)
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
            ← Complex.ofReal_log ht.le]
        refine (hcexp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
        rw [Complex.ofReal_log hu_pos.le, ← Complex.cpow_def_of_ne_zero hu_ne]
        have h1 : (u : ℂ) ^ (s + 1) * (u : ℂ)⁻¹ = (u : ℂ) ^ s := by
          rw [Complex.cpow_add s 1 hu_ne, cpow_one]; field_simp [hu_ne]
        calc (u : ℂ) ^ (s + 1) * ((u : ℂ)⁻¹ * (s + 1))
            = (s + 1) * ((u : ℂ) ^ (s + 1) * (u : ℂ)⁻¹) := by ring
          _ = (s + 1) * (u : ℂ) ^ s := by rw [h1]
      refine (hd_pre.fun_mul hd_pow).congr_deriv ?_
      have hpow_inv : (u : ℂ)⁻¹ * (u : ℂ) ^ (s + 1) = (u : ℂ) ^ s := by
        have h := Complex.cpow_add s 1 hu_ne
        rw [h, cpow_one]
        field_simp [hu_ne]
      calc -((u : ℂ)⁻¹ / (Δ : ℂ)) / (s + 1) * (u : ℂ) ^ (s + 1) +
              ((1 - (Real.log u : ℂ) / (Δ : ℂ)) / (s + 1) + 1 / ((Δ : ℂ) * (s + 1) ^ 2)) *
                ((s + 1) * (u : ℂ) ^ s)
          = -(((u : ℂ)⁻¹ * (u : ℂ) ^ (s + 1)) / ((Δ : ℂ) * (s + 1))) +
              ((1 - (Real.log u : ℂ) / (Δ : ℂ)) / (s + 1) + 1 / ((Δ : ℂ) * (s + 1) ^ 2)) *
                ((s + 1) * (u : ℂ) ^ s) := by field_simp [ha_ne, hΔC]
        _ = -((u : ℂ) ^ s / ((Δ : ℂ) * (s + 1))) +
              ((1 - (Real.log u : ℂ) / (Δ : ℂ)) / (s + 1) + 1 / ((Δ : ℂ) * (s + 1) ^ 2)) *
                ((s + 1) * (u : ℂ) ^ s) := by rw [hpow_inv]
        _ = (u : ℂ) ^ s * (1 - (Real.log u : ℂ) / (Δ : ℂ)) := by field_simp [ha_ne, hΔC]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((hint2_cont.mono (by rw [Set.uIcc_of_le h1_lt_e.le])).intervalIntegrable)]
    dsimp [F]
    simp only [Real.log_exp, Real.log_one, Complex.ofReal_zero, zero_div, sub_zero,
      Complex.one_cpow, mul_one, div_self hΔC, sub_self, zero_add]
    have hexp_pow : ((Real.exp Δ : ℝ) : ℂ) ^ (s + 1) = Complex.exp ((s + 1) * (Δ : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), mul_comm]
    rw [hexp_pow]
    unfold mellinLogSmoothLinear
    field_simp [ha_ne, hΔC]
    ring
  rw [hval1, hval2]
  ring

/-! ### Critical-Line Norm Bounds & `betaLogMellinBound` -/

/-- Exact modulus of `mellinQuad (1/2 + t * I) = 1 / ((3/2 + it)(5/2 + it))`. -/
theorem norm_mellinQuad_crit (t : ℝ) :
    ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖ =
      1 / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) := by
  unfold mellinQuad
  rw [norm_div, norm_one, norm_mul]
  have h1 : ‖((1 / 2 : ℂ) + (t : ℂ) * I) + 1‖ = Real.sqrt (t ^ 2 + 9 / 4) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1; simp; ring
  have h2 : ‖((1 / 2 : ℂ) + (t : ℂ) * I) + 2‖ = Real.sqrt (t ^ 2 + 25 / 4) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1; simp; ring
  rw [h1, h2, ← Real.sqrt_mul (by positivity)]

/-- Critical-line Mellin bound multiplier matching `beta_log_mellin_bound` in `verify_42p83_to_661.py`. -/
def betaLogMellinBound (L : ℝ) (J : ℕ) : ℝ :=
  if J ≤ 4 then
    1 - (1 - harmonicSum J / (2 * L)) *
      (∑ j ∈ Finset.Icc 1 J, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) / L
  else
    1 + harmonicSum J / L

private theorem quadRatio_bounds {j : ℕ} (hj1 : 1 ≤ j) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let z : ℂ := ((s + 1) * (s + 2)) / ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ)))
    ‖z‖ ≤ 1 ∧
    (j ≤ 4 →
      (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5)) ≤ z.re ∧
      ‖z‖ ^ 2 ≤ z.re) := by
  intro s z
  set a : ℝ := 3 / 2
  set b : ℝ := 5 / 2
  set c : ℝ := (j : ℝ) + 3 / 2
  set d : ℝ := (j : ℝ) + 5 / 2
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hnum_eq : (s + 1) * (s + 2) = (((a * b - t ^ 2 : ℝ) : ℂ) + (((a + b) * t : ℝ) : ℂ) * I) := by
    dsimp [s, a, b]; apply Complex.ext <;> simp [sq] <;> ring
  have hden_eq : (s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ)) =
      (((c * d - t ^ 2 : ℝ) : ℂ) + (((c + d) * t : ℝ) : ℂ) * I) := by
    dsimp [s, c, d]; apply Complex.ext <;> simp [sq] <;> ring
  have hden_ns : Complex.normSq ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ))) =
      (c ^ 2 + t ^ 2) * (d ^ 2 + t ^ 2) := by
    rw [hden_eq, Complex.normSq_apply]; simp [sq]; ring
  have hnum_ns : Complex.normSq ((s + 1) * (s + 2)) = (a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2) := by
    rw [hnum_eq, Complex.normSq_apply]; simp [sq]; ring
  have hD_pos : 0 < (c ^ 2 + t ^ 2) * (d ^ 2 + t ^ 2) := by positivity
  have hnorm_sq : ‖z‖ ^ 2 = ((a ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2)) / ((c ^ 2 + t ^ 2) * (d ^ 2 + t ^ 2)) := by
    dsimp [z]
    rw [Complex.sq_norm, map_div₀, hnum_ns, hden_ns]
  have hre : z.re =
      (t ^ 4 + ((a + b) * (c + d) - a * b - c * d) * t ^ 2 + a * b * c * d) /
        ((c ^ 2 + t ^ 2) * (d ^ 2 + t ^ 2)) := by
    dsimp [z]
    rw [Complex.div_re, hden_ns, hnum_eq, hden_eq]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    ring
  refine ⟨?_, fun hj4 => ⟨?_, ?_⟩⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnorm_sq, div_le_one hD_pos]
    have ha : a ^ 2 + t ^ 2 ≤ c ^ 2 + t ^ 2 := by dsimp [a, c]; nlinarith
    have hb : b ^ 2 + t ^ 2 ≤ d ^ 2 + t ^ 2 := by dsimp [b, d]; nlinarith
    exact mul_le_mul ha hb (by positivity) (by positivity)
  · rw [hre]
    have hcd4 : (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) = 4 * c * d := by dsimp [c, d]; ring
    rw [hcd4, div_le_div_iff₀ (by positivity) hD_pos]
    dsimp [a, b, c, d]
    interval_cases j <;> norm_num <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  · rw [hnorm_sq, hre]
    apply div_le_div_of_nonneg_right _ hD_pos.le
    dsimp [a, b, c, d]
    interval_cases j <;> norm_num <;> nlinarith [sq_nonneg t]

/-- **Sharp Critical-Line Bound for `mellinQuadMajorant`** matching `beta_log_mellin_bound`
    in `verify_42p83_to_661.py` (including the exact `J ≤ 4` real-part discount!). -/
theorem norm_mellinQuadMajorant_crit_le (J : ℕ) {L : ℝ} (hL : 0 < L)
    (hHL : harmonicSum J < L) (t : ℝ) :
    ‖mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      betaLogMellinBound L J / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp [s]; norm_num)
  have hs2 : s + 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp [s]; norm_num)
  let Z : ℂ := (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc 1 J,
    (1 / (j : ℂ)) * (((s + 1) * (s + 2)) / ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ))))
  have hfac : mellinQuadMajorant J L s = mellinQuad s * (1 - Z) := by
    unfold mellinQuadMajorant mellinQuad
    dsimp [Z]
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (1 / ((s + 1) * (s + 2))) (1 / (L : ℂ)), mul_assoc]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hs1, hs2]
  rw [hfac, norm_mul, norm_mellinQuad_crit, mul_comm, ← div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hZ_norm : ‖Z‖ ≤ harmonicSum J / L := by
    dsimp [Z]
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hL.le]
    calc (1 / L) * ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) *
            (((s + 1) * (s + 2)) / ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ))))‖
        ≤ (1 / L) * ∑ j ∈ Finset.Icc 1 J, ‖(1 / (j : ℂ)) *
            (((s + 1) * (s + 2)) / ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ))))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / L) * harmonicSum J := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold harmonicSum
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
          have hb := (quadRatio_bounds (Finset.mem_Icc.mp hj).1 t).1
          calc (1 / (j : ℝ)) * ‖_‖ ≤ (1 / (j : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = 1 / (j : ℝ) := mul_one _
      _ = harmonicSum J / L := by ring
  unfold betaLogMellinBound
  split_ifs with hJ4
  · set τ : ℝ := harmonicSum J / L
    set ρ : ℝ := (∑ j ∈ Finset.Icc 1 J,
      (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) / L
    have hτ_nn : 0 ≤ τ := div_nonneg (harmonicSum_nonneg J) hL.le
    have hτ_lt : τ < 1 := (div_lt_one hL).mpr hHL
    have hZ_re_ge : ρ ≤ Z.re := by
      dsimp [Z, ρ]
      rw [show (1 / (L : ℂ)) = (((1 / L : ℝ) : ℂ)) by push_cast; rfl, Complex.re_ofReal_mul,
        one_div, ← div_eq_inv_mul]
      apply div_le_div_of_nonneg_right _ hL.le
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjle4 : j ≤ 4 := (Finset.mem_Icc.mp hj).2.trans hJ4
      have hre_j := ((quadRatio_bounds hj1 t).2 hjle4).1
      rw [show (1 / (j : ℂ)) = (((1 / (j : ℝ) : ℝ) : ℂ)) by push_cast; rfl, Complex.re_ofReal_mul]
      calc (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))
          = (1 / (j : ℝ)) * ((15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5))) := by
              rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        _ ≤ (1 / (j : ℝ)) * _ := mul_le_mul_of_nonneg_left hre_j (by positivity)
    -- Cauchy-Schwarz: `‖Z‖^2 ≤ τ * Z.re` since `‖z_j‖^2 ≤ z_j.re` for `1 ≤ j ≤ 4`
    have hZ_sq : ‖Z‖ ^ 2 ≤ τ * Z.re := by
      let zf : ℕ → ℂ := fun j =>
        ((s + 1) * (s + 2)) / ((s + ((j + 1 : ℕ) : ℂ)) * (s + ((j + 2 : ℕ) : ℂ)))
      have htri : ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖ ≤
          ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * ‖zf j‖ := by
        calc ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖
            ≤ ∑ j ∈ Finset.Icc 1 J, ‖(1 / (j : ℂ)) * zf j‖ := norm_sum_le _ _
          _ = ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * ‖zf j‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 J)
        (fun j => Real.sqrt (1 / (j : ℝ))) (fun j => Real.sqrt (1 / (j : ℝ)) * ‖zf j‖)
      have hlhs_cs : ∑ j ∈ Finset.Icc 1 J, Real.sqrt (1 / (j : ℝ)) * (Real.sqrt (1 / (j : ℝ)) * ‖zf j‖) =
          ∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * ‖zf j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
      have hrhs1 : ∑ j ∈ Finset.Icc 1 J, Real.sqrt (1 / (j : ℝ)) ^ 2 = harmonicSum J := by
        unfold harmonicSum
        refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (by positivity)
      have hrhs2 : ∑ j ∈ Finset.Icc 1 J, (Real.sqrt (1 / (j : ℝ)) * ‖zf j‖) ^ 2 ≤
          (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re := by
        rw [Complex.re_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjle4 : j ≤ 4 := (Finset.mem_Icc.mp hj).2.trans hJ4
        rw [mul_pow, Real.sq_sqrt (by positivity),
          show (1 / (j : ℂ)) = (((1 / (j : ℝ) : ℝ) : ℂ)) by push_cast; rfl, Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left (((quadRatio_bounds hj1 t).2 hjle4).2) (by positivity)
      rw [hlhs_cs, hrhs1] at hcs
      have hsum_sq : ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖ ^ 2 ≤
          harmonicSum J * (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re := by
        calc ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖ ^ 2
            ≤ (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℝ)) * ‖zf j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ harmonicSum J * ∑ j ∈ Finset.Icc 1 J, (Real.sqrt (1 / (j : ℝ)) * ‖zf j‖) ^ 2 := hcs
          _ ≤ harmonicSum J * (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re :=
              mul_le_mul_of_nonneg_left hrhs2 (harmonicSum_nonneg J)
      have hZ_norm_eq : ‖Z‖ = (1 / L) * ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖ := by
        dsimp [Z, zf]
        rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hL.le]
      have hZ_re_eq : Z.re = (1 / L) * (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re := by
        dsimp [Z, zf]
        rw [show (1 / (L : ℂ)) = (((1 / L : ℝ) : ℂ)) by push_cast; rfl, Complex.re_ofReal_mul]
      rw [hZ_norm_eq, hZ_re_eq, mul_pow]
      dsimp [τ]
      have hinv : (1 / L) ^ 2 = (1 / L) * (1 / L) := sq _
      rw [hinv]
      calc (1 / L) * (1 / L) * ‖∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j‖ ^ 2
          ≤ (1 / L) * (1 / L) * (harmonicSum J * (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re) :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = (harmonicSum J / L) * ((1 / L) * (∑ j ∈ Finset.Icc 1 J, (1 / (j : ℂ)) * zf j).re) := by ring
    have hZ_re_le : Z.re ≤ τ := (Complex.re_le_norm Z).trans hZ_norm
    have hZ_re_nn : 0 ≤ Z.re := le_trans (by dsimp [ρ]; positivity) hZ_re_ge
    have hrhs_nn : 0 ≤ 1 - (1 - τ / 2) * Z.re := by nlinarith
    have hsq_1mZ : ‖(1 : ℂ) - Z‖ ^ 2 = 1 - 2 * Z.re + ‖Z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; ring
    have hle_Z : ‖(1 : ℂ) - Z‖ ≤ 1 - (1 - τ / 2) * Z.re := by
      rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, hsq_1mZ]
      nlinarith [sq_nonneg ((1 - τ / 2) * Z.re)]
    have hmono : 1 - (1 - τ / 2) * Z.re ≤ 1 - (1 - τ / 2) * ρ := by nlinarith
    have hgoal_eq :
        1 - (1 - harmonicSum J / (2 * L)) *
          (∑ j ∈ Finset.Icc 1 J, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) / L =
        1 - (1 - τ / 2) * ρ := by
      dsimp [τ, ρ]; ring
    rw [hgoal_eq]
    exact hle_Z.trans hmono
  · calc ‖(1 : ℂ) - Z‖ ≤ ‖(1 : ℂ)‖ + ‖Z‖ := norm_sub_le _ _
      _ ≤ 1 + harmonicSum J / L := by rw [norm_one]; linarith

/-- Critical-line decay bound for `mellinLogSmoothLinear Δ (1/2 + t * I)` (`0 < Δ`):
    bounded simultaneously by `exp (3*Δ/2) * (2/3)`, `exp (3*Δ/2) / |t|`, and
    `exp (3*Δ/2) * (2 / (Δ * t^2))`. -/
theorem norm_mellinLogSmoothLinear_crit_bounds {Δ : ℝ} (hΔ : 0 < Δ) (t : ℝ) :
    ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (3 * Δ / 2) * (2 / 3) ∧
    (t ≠ 0 →
      ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (3 * Δ / 2) / |t| ∧
      ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (3 * Δ / 2) * (2 / (Δ * t ^ 2))) := by
  set a : ℂ := ((1 / 2 : ℂ) + (t : ℂ) * I) + 1
  have ha_re : a.re = 3 / 2 := by dsimp [a]; simp; norm_num
  have ha_im : a.im = t := by dsimp [a]; simp
  have ha_ne : a ≠ 0 := Complex.ne_zero_of_re_pos (by rw [ha_re]; norm_num)
  have ha_ge_32 : (3 / 2 : ℝ) ≤ ‖a‖ := by
    rw [← ha_re]; exact Complex.re_le_norm a
  have ha_ge_t : |t| ≤ ‖a‖ := by
    rw [← ha_im]; exact Complex.abs_im_le_norm a
  have havg_bound : ‖(Complex.exp (a * (Δ : ℂ)) - 1) / ((Δ : ℂ) * a)‖ ≤ Real.exp (3 * Δ / 2) := by
    have hftc : (Complex.exp (a * (Δ : ℂ)) - 1) / a = ∫ u in (0 : ℝ)..Δ, Complex.exp (a * (u : ℂ)) := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) Δ,
          HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)) / a) (Complex.exp (a * (u : ℂ))) u := by
        intro u _
        have hlin : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul a
        refine ((hlin.cexp).div_const a).congr_deriv ?_
        field_simp [ha_ne]
      have hcont : ContinuousOn (fun u : ℝ => Complex.exp (a * (u : ℂ))) (Set.uIcc 0 Δ) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      simp [sub_div]
    have hrew : (Complex.exp (a * (Δ : ℂ)) - 1) / ((Δ : ℂ) * a) =
        ((Complex.exp (a * (Δ : ℂ)) - 1) / a) / (Δ : ℂ) := by ring
    rw [hrew, hftc, norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le, div_le_iff₀ hΔ]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Δ)
      (f := fun u : ℝ => Complex.exp (a * (u : ℂ))) (C := Real.exp (3 * Δ / 2)) fun u hu => by
        rw [Set.uIoc_of_le hΔ.le] at hu
        rw [Complex.norm_exp]
        have hre : (a * (u : ℂ)).re = (3 / 2) * u := by simp [ha_re]
        rw [hre]
        exact Real.exp_le_exp.mpr (by nlinarith [hu.2])
    rwa [abs_of_nonneg (by linarith : 0 ≤ Δ - 0), sub_zero] at hle_int
  have hsplit : mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      ((Complex.exp (a * (Δ : ℂ)) - 1) / ((Δ : ℂ) * a)) / a := by
    unfold mellinLogSmoothLinear
    change (Complex.exp (a * (Δ : ℂ)) - 1) / ((Δ : ℂ) * a ^ 2) = _
    rw [div_div]
    congr 1; ring
  have h1 : ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (3 * Δ / 2) / ‖a‖ := by
    rw [hsplit, norm_div]
    exact div_le_div_of_nonneg_right havg_bound (norm_nonneg _)
  refine ⟨?_, fun ht => ⟨?_, ?_⟩⟩
  · calc ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
        ≤ Real.exp (3 * Δ / 2) / ‖a‖ := h1
      _ ≤ Real.exp (3 * Δ / 2) / (3 / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) ha_ge_32
      _ = Real.exp (3 * Δ / 2) * (2 / 3) := by ring
  · exact h1.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr ht) ha_ge_t)
  · unfold mellinLogSmoothLinear
    change ‖(Complex.exp (a * (Δ : ℂ)) - 1) / ((Δ : ℂ) * a ^ 2)‖ ≤ _
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ.le, norm_pow]
    have hnum : ‖Complex.exp (a * (Δ : ℂ)) - 1‖ ≤ 2 * Real.exp (3 * Δ / 2) := by
      have hnorm_e : ‖Complex.exp (a * (Δ : ℂ))‖ = Real.exp (3 * Δ / 2) := by
        rw [Complex.norm_exp]; congr 1; simp [ha_re]; ring
      have hge1 : (1 : ℝ) ≤ Real.exp (3 * Δ / 2) := Real.one_le_exp (by positivity)
      calc ‖Complex.exp (a * (Δ : ℂ)) - 1‖
          ≤ ‖Complex.exp (a * (Δ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp (3 * Δ / 2) + 1 := by rw [hnorm_e, norm_one]
        _ ≤ 2 * Real.exp (3 * Δ / 2) := by linarith
    have hden : Δ * t ^ 2 ≤ Δ * ‖a‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hΔ.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg t) ha_ge_t 2
    calc ‖Complex.exp (a * (Δ : ℂ)) - 1‖ / (Δ * ‖a‖ ^ 2)
        ≤ (2 * Real.exp (3 * Δ / 2)) / (Δ * t ^ 2) :=
          div_le_div₀ (by positivity) hnum (mul_pos hΔ (sq_pos_of_ne_zero ht)) hden
      _ = Real.exp (3 * Δ / 2) * (2 / (Δ * t ^ 2)) := by ring

private lemma integrable_one_div_c_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => 1 / (c ^ 2 + t ^ 2)) := by
  have h1 := integrable_inv_one_add_sq
  have hsc := h1.comp_div hc.ne'
  have heq : (fun t : ℝ => 1 / (c ^ 2 + t ^ 2)) =
      fun t : ℝ => (1 / c ^ 2) * (1 + (t / c) ^ 2)⁻¹ := by
    ext t
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    field_simp [hc.ne', hc2]
  rw [heq]
  exact hsc.const_mul (1 / c ^ 2)

theorem verticalIntegrable_mellinCesaro_half :
    Integrable (fun t : ℝ => mellinCesaro ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hden : Continuous (fun t : ℝ =>
      ((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1)) :=
    hline.mul (hline.add continuous_const)
  have hcont : Continuous (fun t : ℝ => mellinCesaro ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    have hrew : (fun t : ℝ => mellinCesaro ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => (((1 / 2 : ℂ) + (t : ℂ) * I) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1))⁻¹ := by
      ext t; unfold mellinCesaro; rw [one_div]
    rw [hrew]
    exact hden.inv₀ fun t => mul_ne_zero
      (Complex.ne_zero_of_re_pos (by simp))
      (Complex.ne_zero_of_re_pos (by simp; norm_num))
  refine (integrable_one_div_c_add_sq (show (0 : ℝ) < 1 / 2 by norm_num)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  unfold mellinCesaro
  rw [norm_div, norm_one, norm_mul]
  have h1 : Real.sqrt ((1 / 2) ^ 2 + t ^ 2) ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]; apply le_of_eq; congr 1; simp; ring
  have h2 : Real.sqrt ((1 / 2) ^ 2 + t ^ 2) ≤ ‖((1 / 2 : ℂ) + (t : ℂ) * I) + 1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    apply Real.sqrt_le_sqrt; simp; nlinarith
  have hprod : (1 / 2 : ℝ) ^ 2 + t ^ 2 ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ * ‖((1 / 2 : ℂ) + (t : ℂ) * I) + 1‖ := by
    calc (1 / 2 : ℝ) ^ 2 + t ^ 2
        = Real.sqrt ((1 / 2) ^ 2 + t ^ 2) * Real.sqrt ((1 / 2) ^ 2 + t ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ _ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) hprod

theorem verticalIntegrable_mellinQuad_half :
    Integrable (fun t : ℝ => mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hden : Continuous (fun t : ℝ =>
      (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2)) :=
    (hline.add continuous_const).mul (hline.add continuous_const)
  have hcont : Continuous (fun t : ℝ => mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    have hrew : (fun t : ℝ => mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => ((((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2))⁻¹ := by
      ext t; unfold mellinQuad; rw [one_div]
    rw [hrew]
    exact hden.inv₀ fun t => mul_ne_zero
      (Complex.ne_zero_of_re_pos (by simp; norm_num))
      (Complex.ne_zero_of_re_pos (by simp; norm_num))
  refine (integrable_one_div_c_add_sq (show (0 : ℝ) < 3 / 2 by norm_num)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mellinQuad_crit]
  apply one_div_le_one_div_of_le (by positivity)
  rw [Real.le_sqrt (by positivity) (by positivity)]
  nlinarith

theorem verticalIntegrable_mellinQuadMajorant_half (J : ℕ) {L : ℝ} (hL : 0 < L)
    (hHL : harmonicSum J < L) :
    Integrable (fun t : ℝ => mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun t : ℝ => mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    have hrew : (fun t : ℝ => mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ =>
          ((((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2))⁻¹ -
            (1 / (L : ℂ)) * ∑ j ∈ Finset.Icc 1 J,
              ((j : ℂ) * (((1 / 2 : ℂ) + (t : ℂ) * I) + ((j + 1 : ℕ) : ℂ)) *
                (((1 / 2 : ℂ) + (t : ℂ) * I) + ((j + 2 : ℕ) : ℂ)))⁻¹ := by
      ext t
      unfold mellinQuadMajorant mellinQuad
      congr 1
      · exact one_div _
      · congr 1
        exact Finset.sum_congr rfl fun j _ => one_div _
    rw [hrew]
    have hden0 : Continuous (fun t : ℝ =>
        (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 2)) :=
      (hline.add continuous_const).mul (hline.add continuous_const)
    refine (hden0.inv₀ fun t => mul_ne_zero
        (Complex.ne_zero_of_re_pos (by simp; norm_num))
        (Complex.ne_zero_of_re_pos (by simp; norm_num))).sub
      (continuous_const.mul (continuous_finset_sum' _ fun j hj => ?_))
    have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hden_j : Continuous (fun t : ℝ =>
        (j : ℂ) * (((1 / 2 : ℂ) + (t : ℂ) * I) + ((j + 1 : ℕ) : ℂ)) *
          (((1 / 2 : ℂ) + (t : ℂ) * I) + ((j + 2 : ℕ) : ℂ))) :=
      (continuous_const.mul (hline.add continuous_const)).mul (hline.add continuous_const)
    exact hden_j.inv₀ fun t => mul_ne_zero (mul_ne_zero hj_ne
      (Complex.ne_zero_of_re_pos (by simp; linarith)))
      (Complex.ne_zero_of_re_pos (by simp; linarith))
  have hdom : Integrable (fun t : ℝ =>
      |betaLogMellinBound L J| * (1 / ((3 / 2 : ℝ) ^ 2 + t ^ 2))) :=
    (integrable_one_div_c_add_sq (show (0 : ℝ) < 3 / 2 by norm_num)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  calc ‖mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I)‖
      ≤ betaLogMellinBound L J / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) :=
        norm_mellinQuadMajorant_crit_le J hL hHL t
    _ ≤ |betaLogMellinBound L J| / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) :=
        div_le_div_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
    _ = |betaLogMellinBound L J| * (1 / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4))) := by ring
    _ ≤ |betaLogMellinBound L J| * (1 / ((3 / 2 : ℝ) ^ 2 + t ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply one_div_le_one_div_of_le (by positivity)
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith

theorem verticalIntegrable_mellinLogSmoothLinear_half {Δ : ℝ} (hΔ : 0 < Δ) :
    Integrable (fun t : ℝ => mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hcont : Continuous (fun t : ℝ => mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    unfold mellinLogSmoothLinear
    have hlin : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I) + 1) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
    refine ((Complex.continuous_exp.comp (hlin.mul continuous_const)).sub continuous_const).div
      (continuous_const.mul (hlin.pow 2)) fun t => mul_ne_zero (Complex.ofReal_ne_zero.mpr hΔ.ne')
        (pow_ne_zero 2 (Complex.ne_zero_of_re_pos (by simp; norm_num)))
  let C : ℝ := Real.exp (3 * Δ / 2) * (4 / Δ + 4 / 3)
  have hdom : Integrable (fun t : ℝ => C * (1 / (1 ^ 2 + t ^ 2))) :=
    (integrable_one_div_c_add_sq zero_lt_one).const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hb := norm_mellinLogSmoothLinear_crit_bounds hΔ t
  by_cases ht : |t| ≤ 1
  · have ht2 : 1 ^ 2 + t ^ 2 ≤ 2 := by
      have : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      linarith
    have h12 : (1 / 2 : ℝ) ≤ 1 / (1 ^ 2 + t ^ 2) :=
      one_div_le_one_div_of_le (by positivity) ht2
    have hC : Real.exp (3 * Δ / 2) * (2 / 3) ≤ C * (1 / 2) := by
      dsimp [C]
      have hpos : 0 < Real.exp (3 * Δ / 2) := Real.exp_pos _
      have h4Δ : 0 < 4 / Δ := by positivity
      nlinarith
    exact hb.1.trans (hC.trans (mul_le_mul_of_nonneg_left h12 (by dsimp [C]; positivity)))
  · push Not at ht
    have ht0 : t ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
    have ht2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    have hden : 1 ^ 2 + t ^ 2 ≤ 2 * t ^ 2 := by linarith
    have hC : Real.exp (3 * Δ / 2) * (4 / Δ) ≤ C := by
      dsimp [C]
      have hpos : 0 < Real.exp (3 * Δ / 2) := Real.exp_pos _
      nlinarith
    calc ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
        ≤ Real.exp (3 * Δ / 2) * (2 / (Δ * t ^ 2)) := (hb.2 ht0).2
      _ = (Real.exp (3 * Δ / 2) * (4 / Δ)) * (1 / (2 * t ^ 2)) := by ring
      _ ≤ (Real.exp (3 * Δ / 2) * (4 / Δ)) * (1 / (1 ^ 2 + t ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact one_div_le_one_div_of_le (by positivity) hden
      _ ≤ C * (1 / (1 ^ 2 + t ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (by positivity)

/-! ### Critical-Line Trilinear Mellin Factorization -/

private lemma div_cpow_neg_triple {q r s : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    {N : ℝ} (hN : 0 < N) (z : ℂ) :
    ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-z) =
      (q : ℂ) ^ (-z) * (r : ℂ) ^ (-z) * (s : ℂ) ^ (-z) * (N : ℂ) ^ z := by
  have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hqrs_pos : (0 : ℝ) < ((q * r * s : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hq hr) hs
  have hdiv : (((q * r * s : ℕ) : ℝ) : ℂ) =
      ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) * (N : ℂ) := by
    push_cast; field_simp [hN.ne']
  have hmulN := Complex.mul_cpow_ofReal_nonneg (div_nonneg hqrs_pos.le hN.le) hN.le (-z)
  rw [← hdiv] at hmulN
  have hNz : (N : ℂ) ^ (-z) * (N : ℂ) ^ z = 1 := by
    rw [cpow_neg, inv_mul_cancel₀]
    rw [Ne, cpow_eq_zero_iff, not_and_or, ofReal_eq_zero]
    exact Or.inl hN.ne'
  have hmul1 := Complex.mul_cpow_ofReal_nonneg hqR hrR (-z)
  have hmul2 := Complex.mul_cpow_ofReal_nonneg (mul_nonneg hqR hrR) hsR (-z)
  have hqrs_cast : (((q * r * s : ℕ) : ℝ) : ℂ) = (((q : ℝ) * (r : ℝ)) * (s : ℝ) : ℝ) := by
    push_cast; ring
  have hsplit : (((q * r * s : ℕ) : ℝ) : ℂ) ^ (-z) =
      (q : ℂ) ^ (-z) * (r : ℂ) ^ (-z) * (s : ℂ) ^ (-z) := by
    rw [hqrs_cast, Complex.ofReal_mul, hmul2, Complex.ofReal_mul, hmul1]
    simp only [Complex.ofReal_natCast]
  calc ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-z)
      = ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-z) * ((N : ℂ) ^ (-z) * (N : ℂ) ^ z) := by
          rw [hNz, mul_one]
    _ = (((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-z) * (N : ℂ) ^ (-z)) * (N : ℂ) ^ z := by ring
    _ = (((q * r * s : ℕ) : ℝ) : ℂ) ^ (-z) * (N : ℂ) ^ z := by rw [← hmulN]
    _ = (q : ℂ) ^ (-z) * (r : ℂ) ^ (-z) * (s : ℂ) ^ (-z) * (N : ℂ) ^ z := by rw [hsplit]

/-- **Critical-Line (`Re s = 1/2`) Mellin Trilinear Factorization Theorem**:
    For ANY kernel `K : ℝ → ℂ` continuous on `(0, ∞)` with convergent Mellin transform on
    `Re s = 1/2` and vertically integrable `mellin K (1/2 + t * I)`, any finite sets `Q, R, S`
    of positive integers, weights `wQ, wR, wS`, character `χ`, and `N > 0`, the weighted
    triple sum equals `(1 / (2π)) * ∫ t, S_Q(χ, t) * S_R(χ, t) * S_S(χ, t) * mellin K (1/2 + t*I) * N^(1/2 + t*I)`. -/
theorem trilinear_mellin_factorization_crit
    {K : ℝ → ℂ}
    (hK_cont : ∀ u : ℝ, 0 < u → ContinuousAt K u)
    (hK_conv : MellinConvergent K (1 / 2 : ℂ))
    (hK_vint : Integrable (fun t : ℝ => mellin K ((1 / 2 : ℂ) + (t : ℂ) * I)))
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (Q R S : Finset ℕ)
    (hQ : ∀ q ∈ Q, 0 < q) (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (wQ wR wS : ℕ → ℂ) {N : ℝ} (hN : 0 < N) :
    ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        wQ q * wR r * wS s * χ (q * r * s) * K (((q * r * s : ℕ) : ℝ) / N) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          mellin K ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  let sLine : ℝ → ℂ := fun t => (1 / 2 : ℂ) + (t : ℂ) * I
  have hvint_re : Integrable (fun t : ℝ => mellin K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    simpa using hK_vint
  have hterm_int : ∀ (q r s : ℕ), 0 < q → 0 < r → 0 < s →
      Integrable (fun t : ℝ =>
        (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
        (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
        (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
        mellin K (sLine t) * (N : ℂ) ^ (sLine t)) := by
    intro q r s hq hr hs
    have hqrs : 0 < q * r * s := Nat.mul_pos (Nat.mul_pos hq hr) hs
    have hu_pos : 0 < ((q * r * s : ℕ) : ℝ) / N := div_pos (Nat.cast_pos.mpr hqrs) hN
    let C : ℝ := ‖wQ q * wR r * wS s * χ (q * r * s)‖ * ((((q * r * s : ℕ) : ℝ) / N) ^ (-(1 / 2 : ℝ)))
    have hcont : AEStronglyMeasurable (fun t : ℝ =>
        (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
        (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
        (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
        mellin K (sLine t) * (N : ℂ) ^ (sLine t)) volume := by
      have hc1 : Continuous (fun t : ℝ => (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
          (wR r * χ r * (r : ℂ) ^ (-sLine t)) * (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
          (N : ℂ) ^ (sLine t)) := by
        have hsC : Continuous sLine := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hqC : Continuous (fun t : ℝ => (q : ℂ) ^ (-sLine t)) :=
          hsC.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hq.ne'))
        have hrC : Continuous (fun t : ℝ => (r : ℂ) ^ (-sLine t)) :=
          hsC.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hr.ne'))
        have hsCp : Continuous (fun t : ℝ => (s : ℂ) ^ (-sLine t)) :=
          hsC.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hs.ne'))
        have hNC : Continuous (fun t : ℝ => (N : ℂ) ^ (sLine t)) :=
          hsC.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hN.ne'))
        exact (((continuous_const.mul hqC).mul (continuous_const.mul hrC)).mul
          (continuous_const.mul hsCp)).mul hNC
      have heq : (fun t : ℝ =>
          (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
          (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
          (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
          mellin K (sLine t) * (N : ℂ) ^ (sLine t)) =
        fun t : ℝ =>
          ((wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
           (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
           (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
           (N : ℂ) ^ (sLine t)) * mellin K (sLine t) := by ext t; ring
      rw [heq]
      exact hc1.aestronglyMeasurable.mul hK_vint.aestronglyMeasurable
    refine (hK_vint.norm.const_mul C).mono' hcont (Eventually.of_forall fun t => ?_)
    have hrew :
        (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
        (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
        (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
        mellin K (sLine t) * (N : ℂ) ^ (sLine t) =
      (wQ q * wR r * wS s * χ (q * r * s)) *
        ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-sLine t) * mellin K (sLine t) := by
      rw [div_cpow_neg_triple hq hr hs hN (sLine t), map_mul, map_mul]
      ring
    rw [hrew, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : (-sLine t).re = -(1 / 2 : ℝ) := by simp [sLine]
    rw [hre]
  have hterm_eq : ∀ q ∈ Q, ∀ r ∈ R, ∀ s ∈ S,
      wQ q * wR r * wS s * χ (q * r * s) * K (((q * r * s : ℕ) : ℝ) / N) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ,
            (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
            (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
            (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
            mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
    intro q hqM r hrM s hsM
    have hq := hQ q hqM; have hr := hR r hrM; have hs := hS s hsM
    have hqrs : 0 < q * r * s := Nat.mul_pos (Nat.mul_pos hq hr) hs
    have hu_pos : 0 < ((q * r * s : ℕ) : ℝ) / N := div_pos (Nat.cast_pos.mpr hqrs) hN
    have hinv := mellinInv_mellin_eq (1 / 2 : ℝ) K hu_pos (by simpa using hK_conv) hvint_re
      (hK_cont _ hu_pos)
    rw [← hinv, mellinInv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpull :
        wQ q * wR r * wS s * χ (q * r * s) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ, ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) •
              mellin K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        (1 / (2 * (Real.pi : ℂ))) *
          ((wQ q * wR r * wS s * χ (q * r * s)) *
            ∫ t : ℝ, ((((q * r * s : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (-sLine t) * mellin K (sLine t)) := by
      simp only [smul_eq_mul, sLine]; push_cast; ring
    rw [hpull, ← integral_const_mul]
    apply congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [div_cpow_neg_triple hq hr hs hN (sLine t), map_mul, map_mul]
    ring
  calc ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
          wQ q * wR r * wS s * χ (q * r * s) * K (((q * r * s : ℕ) : ℝ) / N)
      = ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ,
              (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
              (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
              (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
              mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
          refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr =>
            Finset.sum_congr rfl fun s hs => hterm_eq q hq r hr s hs
    _ = (1 / (2 * (Real.pi : ℂ))) *
          ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
            ∫ t : ℝ,
              (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
              (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
              (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
              mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
          simp_rw [← Finset.mul_sum]
    _ = (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
            (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
            (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
            (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
            mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
          congr 1
          rw [integral_finset_sum' Q fun q hq =>
            integrable_finset_sum' R fun r hr =>
              integrable_finset_sum' S fun s hs => hterm_int q r s (hQ q hq) (hR r hr) (hS s hs)]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [integral_finset_sum' R fun r hr =>
            integrable_finset_sum' S fun s hs => hterm_int q r s (hQ q hq) (hR r hr) (hS s hs)]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [integral_finset_sum' S fun s hs => hterm_int q r s (hQ q hq) (hR r hr) (hS s hs)]
    _ = (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ,
            (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
            (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-sLine t)) *
            (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-sLine t)) *
            mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          have h1 : ∀ q r : ℕ,
              ∑ s ∈ S,
                (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
                (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
                (wS s * χ s * (s : ℂ) ^ (-sLine t)) *
                mellin K (sLine t) * (N : ℂ) ^ (sLine t) =
              (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
              (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
              (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-sLine t)) *
              mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
            intro q r
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          have h2 : ∀ q : ℕ,
              ∑ r ∈ R,
                (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
                (wR r * χ r * (r : ℂ) ^ (-sLine t)) *
                (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-sLine t)) *
                mellin K (sLine t) * (N : ℂ) ^ (sLine t) =
              (wQ q * χ q * (q : ℂ) ^ (-sLine t)) *
              (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-sLine t)) *
              (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-sLine t)) *
              mellin K (sLine t) * (N : ℂ) ^ (sLine t) := by
            intro q
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          simp_rw [h1, h2]
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]

/-- Specialized critical-line Mellin trilinear factorization for `1 / (s * (s + 1))` (Cesàro). -/
theorem trilinear_mellin_factorization_cesaro
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (Q R S : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (wQ wR wS : ℕ → ℂ) {N : ℝ} (hN : 0 < N) :
    ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        wQ q * wR r * wS s * χ (q * r * s) * cesaroKernelC (((q * r * s : ℕ) : ℝ) / N) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          mellinCesaro ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hm : ∀ t : ℝ, mellin cesaroKernelC ((1 / 2 : ℂ) + (t : ℂ) * I) =
      mellinCesaro ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    (hasMellin_cesaroKernelC (by simp)).2
  have hv : Integrable (fun t : ℝ => mellin cesaroKernelC ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simp_rw [hm]; exact verticalIntegrable_mellinCesaro_half
  simpa only [hm] using trilinear_mellin_factorization_crit
    (fun _ hu => continuousAt_cesaroKernelC hu)
    (hasMellin_cesaroKernelC (by norm_num)).1 hv χ Q R S hQ hR hS wQ wR wS hN

/-- Specialized critical-line Mellin trilinear factorization for `1 / ((s + 1) * (s + 2))` (quadratic Beta). -/
theorem trilinear_mellin_factorization_quad
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (Q R S : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (wQ wR wS : ℕ → ℂ) {N : ℝ} (hN : 0 < N) :
    ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        wQ q * wR r * wS s * χ (q * r * s) * quadKernelC (((q * r * s : ℕ) : ℝ) / N) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hm : ∀ t : ℝ, mellin quadKernelC ((1 / 2 : ℂ) + (t : ℂ) * I) =
      mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    (hasMellin_quadKernelC (by simp; norm_num)).2
  have hv : Integrable (fun t : ℝ => mellin quadKernelC ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simp_rw [hm]; exact verticalIntegrable_mellinQuad_half
  simpa only [hm] using trilinear_mellin_factorization_crit
    (fun _ hu => continuousAt_quadKernelC hu)
    (hasMellin_quadKernelC (by norm_num)).1 hv χ Q R S hQ hR hS wQ wR wS hN

/-- Specialized critical-line Mellin trilinear factorization for `quadMajorantKernelC J L`. -/
theorem trilinear_mellin_factorization_quadMajorant
    (J : ℕ) {L : ℝ} (hL : 0 < L) (hHL : harmonicSum J < L)
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (Q R S : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (wQ wR wS : ℕ → ℂ) {N : ℝ} (hN : 0 < N) :
    ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        wQ q * wR r * wS s * χ (q * r * s) * quadMajorantKernelC J L (((q * r * s : ℕ) : ℝ) / N) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hm : ∀ t : ℝ, mellin (quadMajorantKernelC J L) ((1 / 2 : ℂ) + (t : ℂ) * I) =
      mellinQuadMajorant J L ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    (hasMellin_quadMajorantKernelC J L (by simp; norm_num)).2
  have hv : Integrable (fun t : ℝ => mellin (quadMajorantKernelC J L) ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simp_rw [hm]; exact verticalIntegrable_mellinQuadMajorant_half J hL hHL
  simpa only [hm] using trilinear_mellin_factorization_crit
    (fun _ hu => continuousAt_quadMajorantKernelC J L hu)
    (hasMellin_quadMajorantKernelC J L (by norm_num)).1 hv χ Q R S hQ hR hS wQ wR wS hN

/-- Specialized critical-line Mellin trilinear factorization for `logSmoothLinearKernelC Δ`. -/
theorem trilinear_mellin_factorization_linear
    {Δ : ℝ} (hΔ : 0 < Δ)
    {d : ℕ} (χ : DirichletCharacter ℂ d)
    (Q R S : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (wQ wR wS : ℕ → ℂ) {N : ℝ} (hN : 0 < N) :
    ∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        wQ q * wR r * wS s * χ (q * r * s) * logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / N) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (∑ q ∈ Q, wQ q * χ q * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ R, wR r * χ r * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ S, wS s * χ s * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
          (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hm : ∀ t : ℝ, mellin (logSmoothLinearKernelC Δ) ((1 / 2 : ℂ) + (t : ℂ) * I) =
      mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    (hasMellin_logSmoothLinearKernelC hΔ (by simp; norm_num)).2
  have hv : Integrable (fun t : ℝ => mellin (logSmoothLinearKernelC Δ) ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simp_rw [hm]; exact verticalIntegrable_mellinLogSmoothLinear_half hΔ
  simpa only [hm] using trilinear_mellin_factorization_crit
    (fun _ hu => continuousAt_logSmoothLinearKernelC hΔ hu)
    (hasMellin_logSmoothLinearKernelC hΔ (by norm_num)).1 hv χ Q R S hQ hR hS wQ wR wS hN

/-! ### Exact Normalized Mellin Kernel Moments (Quadratic & Log-Smoothed Linear) -/

private lemma log_four_add_le_log_add_four_div {t : ℝ} (ht : 0 < t) :
    Real.log (4 + t) ≤ Real.log t + 4 / t := by
  have h1 : 4 + t = t * (1 + 4 / t) := by field_simp [ht.ne']; ring
  rw [h1, Real.log_mul ht.ne' (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 4 / t by positivity)]

/-- Exact tail moment bounds for `∫_{E}^{∞} (log (4 + t))^k / t^2 dt` (`k = 0, 1, 2`),
    matching both `beta_kernel_moments` (lines 717–721) and `kernel_moments` (lines 1468–1470). -/
theorem integral_tail_log_div_sq_bounds {E : ℝ} (hE : 1 ≤ E) :
    (∫ t in Set.Ioi E, (1 : ℝ) / t ^ 2) = 1 / E ∧
    (∫ t in Set.Ioi E, Real.log (4 + t) / t ^ 2) ≤ (Real.log E + 1) / E + 2 / E ^ 2 ∧
    (∫ t in Set.Ioi E, Real.log (4 + t) ^ 2 / t ^ 2) ≤
      (Real.log E ^ 2 + 2 * Real.log E + 2) / E +
        (4 * Real.log E + 2) / E ^ 2 + (16 / 3) / E ^ 3 := by
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE
  -- Primitive helper: `∫_E^∞ g(t) = -F(E)` whenever `F' = g`, `F(t) → 0`, `g ≥ 0` continuous
  have eval_tail : ∀ (F g : ℝ → ℝ),
      (∀ t ∈ Set.Ici E, HasDerivAt F (g t) t) →
      (∀ t ∈ Set.Ioi E, 0 ≤ g t) →
      ContinuousOn g (Set.Ici E) →
      Tendsto F atTop (𝓝 0) →
      IntegrableOn g (Set.Ioi E) volume ∧ ∫ t in Set.Ioi E, g t = -F E := by
    intro F g hF hgnn hgcont hlim
    have h1 := integral_Ioi_of_hasDerivAt_of_nonneg' hF hgnn hlim
    have hint : IntegrableOn g (Set.Ioi E) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hF hgnn hlim
    exact ⟨hint, by simpa using h1⟩
  -- k = 0: `-1 / t`
  have hk0 : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Ioi E) volume ∧
      (∫ t in Set.Ioi E, (1 : ℝ) / t ^ 2) = 1 / E := by
    have h := eval_tail (fun t => -(1 / t)) (fun t => 1 / t ^ 2)
      (fun t ht => by
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hE_pos ht).ne'
        simpa [one_div] using (hasDerivAt_inv ht0).fun_neg)
      (fun t _ => by positivity)
      (fun t ht => (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_of_lt_of_le hE_pos ht).ne')).continuousWithinAt)
      (by
        have h : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 (-0 : ℝ)) := tendsto_inv_atTop_zero.neg
        rw [neg_zero] at h
        simpa only [one_div] using h)
    exact ⟨h.1, by simpa using h.2⟩
  -- Helper `(log t) / t → 0` and `(log t)^2 / t → 0`
  have hlog_div : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog2_div : Tendsto (fun t : ℝ => Real.log t ^ 2 / t) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hinv1 : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 2) atTop (𝓝 0) := by
    have heq : (fun t : ℝ => (1 : ℝ) / t ^ 2) = fun t => ((1 : ℝ) / t) * ((1 : ℝ) / t) := by
      ext t; ring
    rw [heq]; simpa using hinv1.mul hinv1
  have hinv3 : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 3) atTop (𝓝 0) := by
    have heq : (fun t : ℝ => (1 : ℝ) / t ^ 3) = fun t => ((1 : ℝ) / t ^ 2) * ((1 : ℝ) / t) := by
      ext t; ring
    rw [heq]; simpa using hinv2.mul hinv1
  have hlog_div2 : Tendsto (fun t : ℝ => Real.log t / t ^ 2) atTop (𝓝 0) := by
    have heq : (fun t : ℝ => Real.log t / t ^ 2) = fun t => (Real.log t / t) * (1 / t) := by
      ext t; ring
    rw [heq]; simpa using hlog_div.mul hinv1
  -- k = 1 majorant: `(log t + 4 / t) / t^2 = log t / t^2 + 4 / t^3`
  have hk1_maj : IntegrableOn (fun t : ℝ => (Real.log t + 4 / t) / t ^ 2) (Set.Ioi E) volume ∧
      (∫ t in Set.Ioi E, (Real.log t + 4 / t) / t ^ 2) = (Real.log E + 1) / E + 2 / E ^ 2 := by
    let F1 : ℝ → ℝ := fun t => -((Real.log t + 1) / t + 2 / t ^ 2)
    have hF1 : ∀ t ∈ Set.Ici E, HasDerivAt F1 ((Real.log t + 4 / t) / t ^ 2) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hE_pos ht
      have ht0 : t ≠ 0 := ht_pos.ne'
      have hd1 := ((Real.hasDerivAt_log ht0).add_const 1).fun_div (hasDerivAt_id t) ht0
      have hd2 := (hasDerivAt_const t (2 : ℝ)).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
      refine (hd1.add hd2).neg.congr_deriv ?_
      simp only [id_eq]; field_simp [ht0]; ring
    have hlim1 : Tendsto F1 atTop (𝓝 0) := by
      have heq : F1 = fun t => -(Real.log t / t + 1 / t + 2 * (1 / t ^ 2)) := by ext t; dsimp [F1]; ring
      rw [heq]
      simpa using ((hlog_div.add hinv1).add (hinv2.const_mul 2)).neg
    have h := eval_tail F1 (fun t => (Real.log t + 4 / t) / t ^ 2) hF1
      (fun t ht => by
        have ht1 : 1 ≤ t := hE.trans (le_of_lt ht)
        have : 0 ≤ Real.log t := Real.log_nonneg ht1
        positivity)
      (fun t ht => by
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hE_pos ht).ne'
        exact (((Real.continuousAt_log ht0).add (continuousAt_const.div continuousAt_id ht0)).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt)
      hlim1
    exact ⟨h.1, by simpa [F1] using h.2⟩
  -- k = 2 majorant: `(log t + 4 / t)^2 / t^2 = (log t)^2 / t^2 + 8 log t / t^3 + 16 / t^4`
  have hk2_maj : IntegrableOn (fun t : ℝ => (Real.log t + 4 / t) ^ 2 / t ^ 2) (Set.Ioi E) volume ∧
      (∫ t in Set.Ioi E, (Real.log t + 4 / t) ^ 2 / t ^ 2) =
        (Real.log E ^ 2 + 2 * Real.log E + 2) / E +
          (4 * Real.log E + 2) / E ^ 2 + (16 / 3) / E ^ 3 := by
    let F2 : ℝ → ℝ := fun t =>
      -((Real.log t ^ 2 + 2 * Real.log t + 2) / t + (4 * Real.log t + 2) / t ^ 2 + (16 / 3) / t ^ 3)
    have hF2 : ∀ t ∈ Set.Ici E, HasDerivAt F2 ((Real.log t + 4 / t) ^ 2 / t ^ 2) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hE_pos ht
      have ht0 : t ≠ 0 := ht_pos.ne'
      have hdl := Real.hasDerivAt_log ht0
      have hd_a := (((hdl.pow 2).add (hdl.const_mul 2)).add_const 2).fun_div (hasDerivAt_id t) ht0
      have hd_b := ((hdl.const_mul 4).add_const 2).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
      have hd_c := (hasDerivAt_const t (16 / 3 : ℝ)).fun_div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht0)
      refine ((hd_a.add hd_b).add hd_c).neg.congr_deriv ?_
      simp only [Pi.add_apply, Pi.pow_apply, id_eq]; field_simp [ht0]; ring
    have hlim2 : Tendsto F2 atTop (𝓝 0) := by
      have heq : F2 = fun t =>
          -(Real.log t ^ 2 / t + 2 * (Real.log t / t) + 2 * (1 / t) +
            4 * (Real.log t / t ^ 2) + 2 * (1 / t ^ 2) + (16 / 3) * (1 / t ^ 3)) := by
        ext t; dsimp [F2]; ring
      rw [heq]
      simpa using (((((hlog2_div.add (hlog_div.const_mul 2)).add (hinv1.const_mul 2)).add
        (hlog_div2.const_mul 4)).add (hinv2.const_mul 2)).add (hinv3.const_mul (16 / 3))).neg
    have h := eval_tail F2 (fun t => (Real.log t + 4 / t) ^ 2 / t ^ 2) hF2
      (fun t _ => by positivity)
      (fun t ht => by
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hE_pos ht).ne'
        exact ((((Real.continuousAt_log ht0).add (continuousAt_const.div continuousAt_id ht0)).pow 2).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt)
      hlim2
    exact ⟨h.1, by simpa [F2] using h.2⟩
  refine ⟨hk0.2, ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.log (4 + t) / t ^ 2) (volume.restrict (Set.Ioi E)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht_pos : 0 < t := lt_trans hE_pos ht
      exact ((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
        (continuousAt_const.add continuousAt_id) |>.div
        (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
    have hint : IntegrableOn (fun t : ℝ => Real.log (4 + t) / t ^ 2) (Set.Ioi E) volume :=
      hk1_maj.1.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have ht_pos : 0 < t := lt_trans hE_pos ht
        have hnn : 0 ≤ Real.log (4 + t) := Real.log_nonneg (by linarith)
        rw [Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg t))]
        exact div_le_div_of_nonneg_right (log_four_add_le_log_add_four_div ht_pos) (sq_nonneg t))
    calc ∫ t in Set.Ioi E, Real.log (4 + t) / t ^ 2
        ≤ ∫ t in Set.Ioi E, (Real.log t + 4 / t) / t ^ 2 :=
          setIntegral_mono_on hint hk1_maj.1 measurableSet_Ioi fun t ht =>
            div_le_div_of_nonneg_right (log_four_add_le_log_add_four_div (lt_trans hE_pos ht)) (sq_nonneg t)
      _ = (Real.log E + 1) / E + 2 / E ^ 2 := hk1_maj.2
  · have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (volume.restrict (Set.Ioi E)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht_pos : 0 < t := lt_trans hE_pos ht
      exact ((((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
        (continuousAt_const.add continuousAt_id)).pow 2).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
    have hint : IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (Set.Ioi E) volume :=
      hk2_maj.1.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have ht_pos : 0 < t := lt_trans hE_pos ht
        have hnn : 0 ≤ Real.log (4 + t) := Real.log_nonneg (by linarith)
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hnn (log_four_add_le_log_add_four_div ht_pos) 2) (sq_nonneg t))
    calc ∫ t in Set.Ioi E, Real.log (4 + t) ^ 2 / t ^ 2
        ≤ ∫ t in Set.Ioi E, (Real.log t + 4 / t) ^ 2 / t ^ 2 :=
          setIntegral_mono_on hint hk2_maj.1 measurableSet_Ioi fun t ht => by
            have ht_pos : 0 < t := lt_trans hE_pos ht
            have hnn : 0 ≤ Real.log (4 + t) := Real.log_nonneg (by linarith)
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ hnn (log_four_add_le_log_add_four_div ht_pos) 2) (sq_nonneg t)
      _ = _ := hk2_maj.2

/-- Exact normalized quadratic Mellin kernel moment bounds (`beta_kernel_moments` lines 704–722):
    splits `∫_0^∞ (log (4 + t))^k * ‖mellinQuad (1/2 + t*I)‖ dt` into `n` uniform subintervals of
    width `step` covering `[0, n * step]` plus the tail `(n * step, ∞)`. -/
theorem betaKernelMoment_riemann_plus_tail {step : ℝ} (hstep : 0 < step) {n : ℕ}
    (hE : 1 ≤ (n : ℝ) * step) :
    let E : ℝ := (n : ℝ) * step
    let R0 : ℝ := ∑ j ∈ Finset.range n,
      step / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))
    let R1 : ℝ := ∑ j ∈ Finset.range n,
      (step / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))) *
        Real.log (4 + ((j : ℝ) + 1) * step)
    let R2 : ℝ := ∑ j ∈ Finset.range n,
      (step / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))) *
        Real.log (4 + ((j : ℝ) + 1) * step) ^ 2
    (∫ t in Set.Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤ R0 + 1 / E ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      R1 + (Real.log E + 1) / E + 2 / E ^ 2 ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      R2 + (Real.log E ^ 2 + 2 * Real.log E + 2) / E +
        (4 * Real.log E + 2) / E ^ 2 + (16 / 3) / E ^ 3 := by
  intro E R0 R1 R2
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have htails := integral_tail_log_div_sq_bounds hE
  have hq_le_inv_sq : ∀ t : ℝ, 0 < t → ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ 1 / t ^ 2 := by
    intro t ht
    rw [norm_mellinQuad_crit]
    apply one_div_le_one_div_of_le (sq_pos_of_pos ht)
    rw [Real.le_sqrt (sq_nonneg t) (by positivity)]
    nlinarith
  -- General decomposition `[0, ∞) = ⋃_{j < n} (j*step, (j+1)*step] ∪ (E, ∞)` for `k ∈ {0, 1, 2}`
  have hbox_sum : ∀ (k : ℕ),
      (∫ t in Set.Ioc (0 : ℝ) E,
        Real.log (4 + t) ^ k * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      ∑ j ∈ Finset.range n,
        (step / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))) *
          Real.log (4 + ((j : ℝ) + 1) * step) ^ k := by
    intro k
    let f : ℝ → ℝ := fun t => Real.log (4 + t) ^ k * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    have hf_cont : ∀ a b : ℝ, 0 ≤ a → ContinuousOn f (Set.Icc a b) := by
      intro a b ha t ht
      have ht_nn : 0 ≤ t := ha.trans ht.1
      have h1 : ContinuousAt (fun u : ℝ => Real.log (4 + u) ^ k) t :=
        ((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
          (continuousAt_const.add continuousAt_id)).pow k
      have h2 : ContinuousAt (fun u : ℝ => ‖mellinQuad ((1 / 2 : ℂ) + (u : ℂ) * I)‖) t := by
        simp_rw [norm_mellinQuad_crit]
        exact continuousAt_const.div
          (Real.continuous_sqrt.continuousAt.comp
            (((continuousAt_id.pow 2).add continuousAt_const).mul
              ((continuousAt_id.pow 2).add continuousAt_const)))
          (Real.sqrt_ne_zero'.mpr (by positivity))
      exact (h1.mul h2).continuousWithinAt
    rw [← intervalIntegral.integral_of_le hE_pos.le]
    have hsplit : ∀ m : ℕ,
        (∫ t in (0 : ℝ)..((m : ℝ) * step), f t) =
          ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), f t := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals]
        · exact (hf_cont 0 ((m : ℝ) * step) le_rfl |>.mono (by rw [Set.uIcc_of_le (by positivity)])).intervalIntegrable
        · exact (hf_cont ((m : ℝ) * step) (((m + 1 : ℕ) : ℝ) * step) (by positivity) |>.mono
            (by rw [Set.uIcc_of_le (by push_cast; nlinarith)])).intervalIntegrable
    rw [hsplit n]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle_j : (j : ℝ) * step ≤ ((j + 1 : ℕ) : ℝ) * step := by push_cast; nlinarith
    have hint_j : IntervalIntegrable f volume ((j : ℝ) * step) (((j + 1 : ℕ) : ℝ) * step) :=
      (hf_cont ((j : ℝ) * step) (((j + 1 : ℕ) : ℝ) * step) (by positivity) |>.mono
        (by rw [Set.uIcc_of_le hle_j])).intervalIntegrable
    have hbound_j : ∀ t ∈ Set.Icc ((j : ℝ) * step) (((j + 1 : ℕ) : ℝ) * step),
        f t ≤ (1 / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))) *
          Real.log (4 + ((j : ℝ) + 1) * step) ^ k := by
      intro t ht
      dsimp [f]
      rw [norm_mellinQuad_crit, mul_comm]
      have hlog_le : Real.log (4 + t) ^ k ≤ Real.log (4 + ((j : ℝ) + 1) * step) ^ k := by
        apply pow_le_pow_left₀ (Real.log_nonneg (by linarith [ht.1, show (0 : ℝ) ≤ (j : ℝ) * step by positivity]))
        exact Real.log_le_log (by linarith [ht.1, show (0 : ℝ) ≤ (j : ℝ) * step by positivity])
          (by push_cast at ht; linarith [ht.2])
      have hden_le : Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4)) ≤
          Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) := by
        apply Real.sqrt_le_sqrt
        have hsq : ((j : ℝ) * step) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht.1 2
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      exact mul_le_mul
        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hden_le)
        hlog_le (pow_nonneg (Real.log_nonneg (by linarith [ht.1, show (0 : ℝ) ≤ (j : ℝ) * step by positivity])) k)
        (by positivity)
    have hmono := intervalIntegral.integral_mono_on hle_j hint_j intervalIntegrable_const hbound_j
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hdiff : ((j + 1 : ℕ) : ℝ) * step - (j : ℝ) * step = step := by push_cast; ring
    rw [hdiff] at hmono
    exact hmono.trans_eq (by ring)
  have hsplit_all : ∀ (k : ℕ),
      IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ k / t ^ 2) (Set.Ioi E) volume →
      (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) ^ k * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      (∑ j ∈ Finset.range n,
        (step / Real.sqrt ((((j : ℝ) * step) ^ 2 + 9 / 4) * (((j : ℝ) * step) ^ 2 + 25 / 4))) *
          Real.log (4 + ((j : ℝ) + 1) * step) ^ k) +
      ∫ t in Set.Ioi E, Real.log (4 + t) ^ k / t ^ 2 := by
    intro k htail_int
    let f : ℝ → ℝ := fun t => Real.log (4 + t) ^ k * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    have hf_cont : ContinuousOn f (Set.Ici 0) := by
      intro t ht
      have h1 : ContinuousAt (fun u : ℝ => Real.log (4 + u) ^ k) t :=
        ((Real.continuousAt_log (by linarith [Set.mem_Ici.mp ht] : (4 + t : ℝ) ≠ 0)).comp
          (continuousAt_const.add continuousAt_id)).pow k
      have h2 : ContinuousAt (fun u : ℝ => ‖mellinQuad ((1 / 2 : ℂ) + (u : ℂ) * I)‖) t := by
        simp_rw [norm_mellinQuad_crit]
        exact continuousAt_const.div
          (Real.continuous_sqrt.continuousAt.comp
            (((continuousAt_id.pow 2).add continuousAt_const).mul
              ((continuousAt_id.pow 2).add continuousAt_const)))
          (Real.sqrt_ne_zero'.mpr (by positivity))
      exact (h1.mul h2).continuousWithinAt
    have hint_head : IntegrableOn f (Set.Ioc 0 E) volume :=
      (hf_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint_tail : IntegrableOn f (Set.Ioi E) volume := by
      refine htail_int.mono' ((hf_cont.mono (fun t ht => le_of_lt (lt_trans hE_pos ht))).aestronglyMeasurable
        measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht_pos : 0 < t := lt_trans hE_pos ht
      have hnn : 0 ≤ f t := mul_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) k) (norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      calc f t ≤ Real.log (4 + t) ^ k * (1 / t ^ 2) :=
            mul_le_mul_of_nonneg_left (hq_le_inv_sq t ht_pos) (pow_nonneg (Real.log_nonneg (by linarith)) k)
        _ = Real.log (4 + t) ^ k / t ^ 2 := by ring
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 E ∪ Set.Ioi E from (Set.Ioc_union_Ioi_eq_Ioi hE_pos.le).symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_head hint_tail]
    apply add_le_add (hbox_sum k)
    refine setIntegral_mono_on hint_tail htail_int measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := lt_trans hE_pos ht
    calc f t ≤ Real.log (4 + t) ^ k * (1 / t ^ 2) :=
          mul_le_mul_of_nonneg_left (hq_le_inv_sq t ht_pos) (pow_nonneg (Real.log_nonneg (by linarith)) k)
      _ = Real.log (4 + t) ^ k / t ^ 2 := by ring
  -- Quick integrability of tail majorants `k = 0, 1, 2`
  have hint_t0 : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Ioi E) volume := by
    have := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := E) (by norm_num) hE_pos
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg (lt_trans hE_pos ht).le, Real.rpow_two, one_div]
  have hint_t1 : IntegrableOn (fun t : ℝ => Real.log (4 + t) / t ^ 2) (Set.Ioi E) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2 : ℝ))) (c := E) (by norm_num) hE_pos
    have hcont : ContinuousOn (fun t : ℝ => Real.log (4 + t) / t ^ 2) (Set.Ioi E) := fun t ht =>
      (((Real.continuousAt_log (by dsimp only [Pi.add_apply, id_eq]; linarith [lt_trans hE_pos ht])).comp
        (continuousAt_const.add continuousAt_id)).div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_trans hE_pos ht).ne')).continuousWithinAt
    refine (hpow.const_mul 6).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := lt_of_le_of_lt hE ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg t))]
    have hlog_sq : Real.log (4 + t) ≤ 6 * Real.sqrt t := by
      have h1 : Real.log (4 + t) ≤ 2 * Real.sqrt (4 + t) := by
        have := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (4 + t) by positivity)
        have hsq : Real.log (4 + t) = 2 * Real.log (Real.sqrt (4 + t)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith)]
        linarith
      have h2 : Real.sqrt (4 + t) ≤ 3 * Real.sqrt t := by
        rw [show (3 : ℝ) = Real.sqrt 9 by norm_num, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hrp : 6 * Real.sqrt t / t ^ 2 = 6 * t ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow,
        show t ^ (2 : ℕ) = t ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two t).symm,
        div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
      norm_num
    calc Real.log (4 + t) / t ^ 2 ≤ 6 * Real.sqrt t / t ^ 2 :=
          div_le_div_of_nonneg_right hlog_sq (sq_nonneg t)
      _ = 6 * t ^ (-(3 / 2 : ℝ)) := hrp
  have hint_t2 : IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (Set.Ioi E) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2 : ℝ))) (c := E) (by norm_num) hE_pos
    have hcont : ContinuousOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (Set.Ioi E) := fun t ht =>
      ((((Real.continuousAt_log (by dsimp only [Pi.add_apply, id_eq]; linarith [lt_trans hE_pos ht])).comp
        (continuousAt_const.add continuousAt_id)).pow 2).div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_trans hE_pos ht).ne')).continuousWithinAt
    refine (hpow.const_mul 64).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := lt_of_le_of_lt hE ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (by positivity)]
    have hlog_4 : Real.log (4 + t) ≤ 8 * t ^ (1 / 4 : ℝ) := by
      have hu_pos : 0 < (4 + t) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h1 : Real.log (4 + t) = 4 * Real.log ((4 + t) ^ (1 / 4 : ℝ)) := by
        rw [Real.log_rpow (by linarith)]; ring
      have h2 := Real.log_le_sub_one_of_pos hu_pos
      have h3 : (4 + t) ^ (1 / 4 : ℝ) ≤ (5 * t) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h4 : (5 * t) ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) ht_pos.le]
        have h5 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (show (0 : ℝ) < 4 by norm_num),
            ← Real.rpow_mul (by norm_num)]
          norm_num
        exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg ht_pos.le _)
      linarith
    have hrp : (8 * t ^ (1 / 4 : ℝ)) ^ 2 / t ^ 2 = 64 * t ^ (-(3 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        show t ^ (2 : ℕ) = t ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two t).symm,
        div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
      norm_num
    calc Real.log (4 + t) ^ 2 / t ^ 2 ≤ (8 * t ^ (1 / 4 : ℝ)) ^ 2 / t ^ 2 :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_4 2) (sq_nonneg t)
      _ = 64 * t ^ (-(3 / 2 : ℝ)) := hrp
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hsplit_all 0 (by simpa using hint_t0)
    simp only [pow_zero, one_mul, mul_one] at h0
    linarith [htails.1]
  · have h1 := hsplit_all 1 (by simpa using hint_t1)
    simp only [pow_one] at h1
    linarith [htails.2.1]
  · have h2 := hsplit_all 2 hint_t2
    linarith [htails.2.2]

/-- Exact normalized log-smoothed linear Mellin kernel moment bounds (`kernel_moments` lines 1462–1472):
    for `0 < Δ ≤ 1` and `far = 2 / Δ ≥ 2`, the 3 moments `∫_0^∞ (log(4 + t))^k * ‖mellinLogSmoothLinear Δ (1/2 + t*I)‖ dt`
    are bounded by `exp (3 * Δ / 2)` times `5/3 + log far`,
    `(2/3) * log 5 + ((log far)^2 / 2 + 4 * (1 - 1 / far)) + log far + 1 + 2 / far`, and
    `(2/3) * (log 5)^2 + ((log far)^3 / 3 + 16) + ((log far)^2 + 2 * log far + 2 + (4 * log far + 2) / far + (16 / 3) / far^2)`. -/
theorem linearKernelMoment_bounds {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    let far := 2 / Δ
    let lf := Real.log far
    let s := Real.exp (3 * Δ / 2)
    (∫ t in Set.Ioi (0 : ℝ), ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      s * (5 / 3 + lf) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      s * ((2 / 3) * Real.log 5 + (lf ^ 2 / 2 + 4 * (1 - 1 / far)) + lf + 1 + 2 / far) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      s * ((2 / 3) * Real.log 5 ^ 2 + (lf ^ 3 / 3 + 16) +
        (lf ^ 2 + 2 * lf + 2 + (4 * lf + 2) / far + (16 / 3) / far ^ 2)) := by
  intro far lf s
  have hfar2 : 2 ≤ far := by dsimp [far]; rw [le_div_iff₀ hΔ0]; linarith
  have hfar1 : 1 ≤ far := by linarith
  have hfar_pos : 0 < far := by linarith
  have hs_pos : 0 < s := Real.exp_pos _
  have htails := integral_tail_log_div_sq_bounds hfar1
  -- Helper: split `(0, ∞) = (0, 1] ∪ (1, far] ∪ (far, ∞)` for any `k ∈ {0, 1, 2}`
  have hsplit : ∀ (k : ℕ),
      IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ k / t ^ 2) (Set.Ioi far) volume →
      (∫ t in Set.Ioi (0 : ℝ), Real.log (4 + t) ^ k * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      s * ((2 / 3) * Real.log 5 ^ k +
        (∫ t in (1 : ℝ)..far, Real.log (4 + t) ^ k / t) +
        far * (∫ t in Set.Ioi far, Real.log (4 + t) ^ k / t ^ 2)) := by
    intro k htail_int
    let f : ℝ → ℝ := fun t => Real.log (4 + t) ^ k * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    have hcont_m : Continuous (fun t : ℝ => ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) := by
      unfold mellinLogSmoothLinear
      have hlin : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I) + 1) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
      exact (((Complex.continuous_exp.comp (hlin.mul continuous_const)).sub continuous_const).div
        (continuous_const.mul (hlin.pow 2)) fun t => mul_ne_zero (Complex.ofReal_ne_zero.mpr hΔ0.ne')
          (pow_ne_zero 2 (Complex.ne_zero_of_re_pos (by simp; norm_num)))).norm
    have hf_cont : ContinuousOn f (Set.Ici 0) := fun t ht => by
      have h1 : ContinuousAt (fun u : ℝ => Real.log (4 + u) ^ k) t :=
        ((Real.continuousAt_log (by linarith [Set.mem_Ici.mp ht] : (4 + t : ℝ) ≠ 0)).comp
          (continuousAt_const.add continuousAt_id)).pow k
      exact (h1.mul hcont_m.continuousAt).continuousWithinAt
    have hi1 : IntegrableOn f (Set.Ioc 0 1) volume :=
      (hf_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi2 : IntegrableOn f (Set.Ioc 1 far) volume :=
      (hf_cont.mono (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi3 : IntegrableOn f (Set.Ioi far) volume := by
      refine (htail_int.const_mul (s * far)).mono'
        ((hf_cont.mono (fun t ht => Set.mem_Ici.mpr (le_of_lt (lt_trans hfar_pos ht)))).aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht_pos : 0 < t := lt_trans hfar_pos ht
      have hnn : 0 ≤ f t := mul_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) k) (norm_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hb := ((norm_mellinLogSmoothLinear_crit_bounds hΔ0 t).2 ht_pos.ne').2
      calc f t ≤ Real.log (4 + t) ^ k * (s * (2 / (Δ * t ^ 2))) :=
            mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.log_nonneg (by linarith)) k)
        _ = (s * far) * (Real.log (4 + t) ^ k / t ^ 2) := by dsimp [far, s]; ring
    have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 far ∪ Set.Ioi far :=
      (Set.Ioc_union_Ioi_eq_Ioi hfar_pos.le).symm
    have hu2 : Set.Ioc (0 : ℝ) far = Set.Ioc 0 1 ∪ Set.Ioc 1 far :=
      (Set.Ioc_union_Ioc_eq_Ioc zero_le_one hfar1).symm
    rw [hu1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (hu2 ▸ hi1.union hi2) hi3,
      hu2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1 hi2]
    -- Piece 1: `(0, 1]`
    have hp1 : ∫ t in Set.Ioc (0 : ℝ) 1, f t ≤ s * ((2 / 3) * Real.log 5 ^ k) := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hle := intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi1)
        intervalIntegrable_const fun t ht => by
          have hb := (norm_mellinLogSmoothLinear_crit_bounds hΔ0 t).1
          have hlog : Real.log (4 + t) ^ k ≤ Real.log 5 ^ k :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith [ht.1]))
              (Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])) k
          calc f t ≤ Real.log 5 ^ k * (s * (2 / 3)) :=
                mul_le_mul hlog hb (norm_nonneg _) (pow_nonneg (Real.log_nonneg (by norm_num)) k)
            _ = s * ((2 / 3) * Real.log 5 ^ k) := by ring
      simpa using hle
    -- Piece 2: `(1, far]`
    have hp2 : ∫ t in Set.Ioc (1 : ℝ) far, f t ≤ s * ∫ t in (1 : ℝ)..far, Real.log (4 + t) ^ k / t := by
      rw [← intervalIntegral.integral_of_le hfar1, ← intervalIntegral.integral_const_mul]
      have hcont_r : ContinuousOn (fun t : ℝ => s * (Real.log (4 + t) ^ k / t)) (Set.uIcc 1 far) := by
        rw [Set.uIcc_of_le hfar1]
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
        exact (continuousAt_const.mul ((((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
          (continuousAt_const.add continuousAt_id)).pow k).div continuousAt_id ht_pos.ne')).continuousWithinAt
      refine intervalIntegral.integral_mono_on hfar1
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hfar1).mpr hi2)
        hcont_r.intervalIntegrable fun t ht => ?_
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hb := ((norm_mellinLogSmoothLinear_crit_bounds hΔ0 t).2 ht_pos.ne').1
      rw [abs_of_pos ht_pos] at hb
      calc f t ≤ Real.log (4 + t) ^ k * (s / t) :=
            mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.log_nonneg (by linarith)) k)
        _ = s * (Real.log (4 + t) ^ k / t) := by ring
    -- Piece 3: `(far, ∞)`
    have hp3 : ∫ t in Set.Ioi far, f t ≤ s * (far * ∫ t in Set.Ioi far, Real.log (4 + t) ^ k / t ^ 2) := by
      rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_mono_on hi3 (htail_int.const_mul (s * far)) measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := lt_trans hfar_pos ht
      have hb := ((norm_mellinLogSmoothLinear_crit_bounds hΔ0 t).2 ht_pos.ne').2
      calc f t ≤ Real.log (4 + t) ^ k * (s * (2 / (Δ * t ^ 2))) :=
            mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.log_nonneg (by linarith)) k)
        _ = (s * far) * (Real.log (4 + t) ^ k / t ^ 2) := by dsimp [far, s]; ring
    linarith
  -- Elementary integrals on `[1, far]` for `k = 0, 1, 2`
  have hmid0 : ∫ t in (1 : ℝ)..far, (1 : ℝ) / t = lf := by
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) far, HasDerivAt Real.log ((1 : ℝ) / t) t := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      simpa [one_div] using Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one ht.1).ne'
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.uIcc 1 far) := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      exact (continuousAt_const.div continuousAt_id (lt_of_lt_of_le zero_lt_one ht.1).ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, Real.log_one, sub_zero]
  have hmid1 : ∫ t in (1 : ℝ)..far, Real.log (4 + t) / t ≤ lf ^ 2 / 2 + 4 * (1 - 1 / far) := by
    have hc1 : ContinuousOn (fun t : ℝ => Real.log (4 + t) / t) (Set.uIcc 1 far) := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact (((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
        (continuousAt_const.add continuousAt_id)).div continuousAt_id ht_pos.ne').continuousWithinAt
    have hc2 : ContinuousOn (fun t : ℝ => (Real.log t + 4 / t) / t) (Set.uIcc 1 far) := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact (((Real.continuousAt_log ht_pos.ne').add (continuousAt_const.div continuousAt_id ht_pos.ne')).div
        continuousAt_id ht_pos.ne').continuousWithinAt
    have hle := intervalIntegral.integral_mono_on hfar1 (hc1.intervalIntegrable (μ := volume))
        (hc2.intervalIntegrable (μ := volume)) fun t ht =>
      div_le_div_of_nonneg_right (log_four_add_le_log_add_four_div (lt_of_lt_of_le zero_lt_one ht.1))
        (by linarith [ht.1])
    have hftc : ∫ t in (1 : ℝ)..far, (Real.log t + 4 / t) / t = lf ^ 2 / 2 + 4 * (1 - 1 / far) := by
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) far,
          HasDerivAt (fun u : ℝ => Real.log u ^ 2 / 2 - 4 / u) ((Real.log t + 4 / t) / t) t := fun t ht => by
        rw [Set.uIcc_of_le hfar1] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
        have h1 := ((Real.hasDerivAt_log ht0).pow 2).div_const 2
        have h2 := (hasDerivAt_const t (4 : ℝ)).fun_div (hasDerivAt_id t) ht0
        refine (h1.fun_sub h2).congr_deriv ?_; simp only [id_eq]; field_simp [ht0]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc2.intervalIntegrable, Real.log_one]
      ring
    linarith
  have hmid2 : ∫ t in (1 : ℝ)..far, Real.log (4 + t) ^ 2 / t ≤ lf ^ 3 / 3 + 16 := by
    have hc1 : ContinuousOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t) (Set.uIcc 1 far) := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact ((((Real.continuousAt_log (by linarith : (4 + t : ℝ) ≠ 0)).comp
        (continuousAt_const.add continuousAt_id)).pow 2).div continuousAt_id ht_pos.ne').continuousWithinAt
    have hc2 : ContinuousOn (fun t : ℝ => (Real.log t + 4 / t) ^ 2 / t) (Set.uIcc 1 far) := fun t ht => by
      rw [Set.uIcc_of_le hfar1] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact ((((Real.continuousAt_log ht_pos.ne').add (continuousAt_const.div continuousAt_id ht_pos.ne')).pow 2).div
        continuousAt_id ht_pos.ne').continuousWithinAt
    have hle := intervalIntegral.integral_mono_on hfar1 (hc1.intervalIntegrable (μ := volume))
        (hc2.intervalIntegrable (μ := volume)) fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (log_four_add_le_log_add_four_div ht_pos) 2) ht_pos.le
    have hftc : ∫ t in (1 : ℝ)..far, (Real.log t + 4 / t) ^ 2 / t =
        lf ^ 3 / 3 + (16 - (8 * lf + 8) / far - 8 / far ^ 2) := by
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) far,
          HasDerivAt (fun u : ℝ => Real.log u ^ 3 / 3 - (8 * Real.log u + 8) / u - 8 / u ^ 2)
            ((Real.log t + 4 / t) ^ 2 / t) t := fun t ht => by
        rw [Set.uIcc_of_le hfar1] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
        have hdl := Real.hasDerivAt_log ht0
        have h1 := (hdl.pow 3).div_const 3
        have h2 := ((hdl.const_mul 8).add_const 8).fun_div (hasDerivAt_id t) ht0
        have h3 := (hasDerivAt_const t (8 : ℝ)).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
        refine ((h1.fun_sub h2).fun_sub h3).congr_deriv ?_; simp only [id_eq]; field_simp [ht0]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc2.intervalIntegrable, Real.log_one]
      ring
    have hlf_nn : 0 ≤ lf := Real.log_nonneg hfar1
    have hneg : 0 ≤ (8 * lf + 8) / far + 8 / far ^ 2 := by positivity
    linarith
  -- Tail integrabilities (same 3 as `betaKernelMoment_riemann_plus_tail`)
  have hint_t0 : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Ioi far) volume := by
    have := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := far) (by norm_num) hfar_pos
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg (lt_trans hfar_pos ht).le, Real.rpow_two, one_div]
  have hint_t1 : IntegrableOn (fun t : ℝ => Real.log (4 + t) / t ^ 2) (Set.Ioi far) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2 : ℝ))) (c := far) (by norm_num) hfar_pos
    have hcont : ContinuousOn (fun t : ℝ => Real.log (4 + t) / t ^ 2) (Set.Ioi far) := fun t ht =>
      (((Real.continuousAt_log (by dsimp only [Pi.add_apply, id_eq]; linarith [lt_trans hfar_pos ht])).comp
        (continuousAt_const.add continuousAt_id)).div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_trans hfar_pos ht).ne')).continuousWithinAt
    refine (hpow.const_mul 6).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := lt_of_le_of_lt hfar1 ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg t))]
    have hlog_sq : Real.log (4 + t) ≤ 6 * Real.sqrt t := by
      have h1 : Real.log (4 + t) ≤ 2 * Real.sqrt (4 + t) := by
        have := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (4 + t) by positivity)
        have hsq : Real.log (4 + t) = 2 * Real.log (Real.sqrt (4 + t)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith)]
        linarith
      have h2 : Real.sqrt (4 + t) ≤ 3 * Real.sqrt t := by
        rw [show (3 : ℝ) = Real.sqrt 9 by norm_num, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hrp : 6 * Real.sqrt t / t ^ 2 = 6 * t ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow,
        show t ^ (2 : ℕ) = t ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two t).symm,
        div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]; norm_num
    calc Real.log (4 + t) / t ^ 2 ≤ 6 * Real.sqrt t / t ^ 2 := div_le_div_of_nonneg_right hlog_sq (sq_nonneg t)
      _ = 6 * t ^ (-(3 / 2 : ℝ)) := hrp
  have hint_t2 : IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (Set.Ioi far) volume := by
    have hpow := integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2 : ℝ))) (c := far) (by norm_num) hfar_pos
    have hcont : ContinuousOn (fun t : ℝ => Real.log (4 + t) ^ 2 / t ^ 2) (Set.Ioi far) := fun t ht =>
      ((((Real.continuousAt_log (by dsimp only [Pi.add_apply, id_eq]; linarith [lt_trans hfar_pos ht])).comp
        (continuousAt_const.add continuousAt_id)).pow 2).div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (lt_trans hfar_pos ht).ne')).continuousWithinAt
    refine (hpow.const_mul 64).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := lt_of_le_of_lt hfar1 ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (by positivity)]
    have hlog_4 : Real.log (4 + t) ≤ 8 * t ^ (1 / 4 : ℝ) := by
      have hu_pos : 0 < (4 + t) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h1 : Real.log (4 + t) = 4 * Real.log ((4 + t) ^ (1 / 4 : ℝ)) := by
        rw [Real.log_rpow (by linarith)]; ring
      have h2 := Real.log_le_sub_one_of_pos hu_pos
      have h3 : (4 + t) ^ (1 / 4 : ℝ) ≤ (5 * t) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h4 : (5 * t) ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) ht_pos.le]
        have h5 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (show (0 : ℝ) < 4 by norm_num),
            ← Real.rpow_mul (by norm_num)]
          norm_num
        exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg ht_pos.le _)
      linarith
    have hrp : (8 * t ^ (1 / 4 : ℝ)) ^ 2 / t ^ 2 = 64 * t ^ (-(3 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul ht_pos.le,
        show t ^ (2 : ℕ) = t ^ (2 : ℝ) by exact_mod_cast (Real.rpow_two t).symm,
        div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]; norm_num
    calc Real.log (4 + t) ^ 2 / t ^ 2 ≤ (8 * t ^ (1 / 4 : ℝ)) ^ 2 / t ^ 2 :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_4 2) (sq_nonneg t)
      _ = 64 * t ^ (-(3 / 2 : ℝ)) := hrp
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hsplit 0 (by simpa using hint_t0)
    simp only [pow_zero, one_mul, mul_one] at h0
    rw [hmid0, htails.1, mul_one_div_cancel hfar_pos.ne'] at h0
    linarith
  · have h1 := hsplit 1 (by simpa using hint_t1)
    simp only [pow_one] at h1
    have ht1 : far * ∫ t in Set.Ioi far, Real.log (4 + t) / t ^ 2 ≤ lf + 1 + 2 / far := by
      calc far * ∫ t in Set.Ioi far, Real.log (4 + t) / t ^ 2
          ≤ far * ((lf + 1) / far + 2 / far ^ 2) := mul_le_mul_of_nonneg_left htails.2.1 hfar_pos.le
        _ = lf + 1 + 2 / far := by field_simp [hfar_pos.ne']
    have hinner : (2 / 3) * Real.log 5 + (∫ t in (1 : ℝ)..far, Real.log (4 + t) / t) +
        far * (∫ t in Set.Ioi far, Real.log (4 + t) / t ^ 2) ≤
        (2 / 3) * Real.log 5 + (lf ^ 2 / 2 + 4 * (1 - 1 / far)) + lf + 1 + 2 / far := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hinner hs_pos.le)
  · have h2 := hsplit 2 hint_t2
    have ht2 : far * ∫ t in Set.Ioi far, Real.log (4 + t) ^ 2 / t ^ 2 ≤
        lf ^ 2 + 2 * lf + 2 + (4 * lf + 2) / far + (16 / 3) / far ^ 2 := by
      calc far * ∫ t in Set.Ioi far, Real.log (4 + t) ^ 2 / t ^ 2
          ≤ far * ((lf ^ 2 + 2 * lf + 2) / far + (4 * lf + 2) / far ^ 2 + (16 / 3) / far ^ 3) :=
            mul_le_mul_of_nonneg_left htails.2.2 hfar_pos.le
        _ = lf ^ 2 + 2 * lf + 2 + (4 * lf + 2) / far + (16 / 3) / far ^ 2 := by
            field_simp [hfar_pos.ne']
    have hinner : (2 / 3) * Real.log 5 ^ 2 + (∫ t in (1 : ℝ)..far, Real.log (4 + t) ^ 2 / t) +
        far * (∫ t in Set.Ioi far, Real.log (4 + t) ^ 2 / t ^ 2) ≤
        (2 / 3) * Real.log 5 ^ 2 + (lf ^ 3 / 3 + 16) +
          (lf ^ 2 + 2 * lf + 2 + (4 * lf + 2) / far + (16 / 3) / far ^ 2) := by linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hinner hs_pos.le)

/-! ## Part 2: Fourier Trapezoid / Ramp Variation Bounds (`zerokernel`, eqs. 9 & 26) -/

/-- Fourier/Mellin integral of a smooth log-trapezoid prime window:
    `∫_{a - wLo}^{b + wHi} (trapezoidWindow a b wLo wHi u / u) * exp (I * ξ * u) du`. -/
def trapezoidFourier (a b wLo wHi ξ : ℝ) : ℂ :=
  ∫ u in (a - wLo)..(b + wHi),
    ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))

/-- 0th-order bound: `‖trapezoidFourier a b wLo wHi ξ‖ ≤ windowIntegral a b wLo wHi`. -/
theorem norm_trapezoidFourier_le_windowIntegral {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) (ξ : ℝ) :
    ‖trapezoidFourier a b wLo wHi ξ‖ ≤ windowIntegral a b wLo wHi := by
  unfold trapezoidFourier
  have hle : a - wLo ≤ b + wHi := by linarith
  calc ‖∫ u in (a - wLo)..(b + wHi),
          ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖
      ≤ ∫ u in (a - wLo)..(b + wHi),
          ‖((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ = ∫ u in (a - wLo)..(b + wHi), trapezoidWindow a b wLo wHi u / u := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hle] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
        have hnn : 0 ≤ trapezoidWindow a b wLo wHi u / u :=
          div_nonneg (trapezoidWindow_nonneg _ _ _ _ _) hu_pos.le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, Complex.norm_exp]
        simp
    _ = windowIntegral a b wLo wHi := integral_trapezoidWindow_div_eq hwLo hwHi hlo hab

private lemma ibp_exp_piece {p q : ℝ} (_hpq : p ≤ q) {ξ : ℝ} (hξ : ξ ≠ 0)
    (g g' : ℝ → ℝ)
    (hd : ∀ u ∈ Set.uIcc p q, HasDerivAt g (g' u) u)
    (hg'_cont : ContinuousOn g' (Set.uIcc p q)) :
    ∫ u in p..q, (g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      (((g q : ℂ) * Complex.exp (I * (ξ : ℂ) * (q : ℂ)) -
        (g p : ℂ) * Complex.exp (I * (ξ : ℂ) * (p : ℂ))) -
        ∫ u in p..q, (g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
  have hIξ : I * (ξ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  let F : ℝ → ℂ := fun u => (g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))
  have hF_deriv : ∀ u ∈ Set.uIcc p q,
      HasDerivAt F ((g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) +
        (I * (ξ : ℂ)) * ((g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))) u := by
    intro u hu
    have hdg : HasDerivAt (fun t : ℝ => (g t : ℂ)) (g' u : ℂ) u := (hd u hu).ofReal_comp
    have hde : HasDerivAt (fun t : ℝ => Complex.exp (I * (ξ : ℂ) * (t : ℂ)))
        (Complex.exp (I * (ξ : ℂ) * (u : ℂ)) * (I * (ξ : ℂ))) u := by
      have hlin : HasDerivAt (fun t : ℝ => I * (ξ : ℂ) * (t : ℂ)) (I * (ξ : ℂ)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (I * (ξ : ℂ))
      exact hlin.cexp
    refine (hdg.fun_mul hde).congr_deriv ?_
    ring
  have hg_cont : ContinuousOn (fun u : ℝ => (g u : ℂ)) (Set.uIcc p q) := fun u hu =>
    (Complex.continuous_ofReal.continuousAt.comp (hd u hu).continuousAt).continuousWithinAt
  have he_cont : ContinuousOn (fun u : ℝ => Complex.exp (I * (ξ : ℂ) * (u : ℂ))) (Set.uIcc p q) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hi1 : IntervalIntegrable (fun u : ℝ => (g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) volume p q :=
    ((Complex.continuous_ofReal.comp_continuousOn hg'_cont).mul he_cont).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u : ℝ => (g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) volume p q :=
    (hg_cont.mul he_cont).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hi1.add (hi2.const_mul _))
  rw [intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul] at hftc
  have hsolve : (I * (ξ : ℂ)) * ∫ u in p..q, (g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      (F q - F p) - ∫ u in p..q, (g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) := by
    linear_combination hftc
  exact eq_div_of_mul_eq hIξ (by rw [mul_comm]; exact hsolve)

private lemma norm_exp_I_mul (ξ u : ℝ) : ‖Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- Exact first-integration-by-parts decomposition of `trapezoidFourier` into its 3 smooth pieces
    (`lo..a`, `a..b`, `b..hi`) with all interior boundary terms cancelling identically! -/
theorem trapezoidFourier_ibp_one {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    trapezoidFourier a b wLo wHi ξ =
      -( (∫ u in (a - wLo)..a, (((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) +
         (∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) +
         (∫ u in b..(b + wHi), ((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) ) /
        (I * (ξ : ℂ)) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hle1 : a - wLo ≤ a := by linarith
  have hle3 : b ≤ b + wHi := by linarith
  unfold trapezoidFourier
  have hcont : ContinuousOn
      (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))
      (Set.Icc (a - wLo) (b + wHi)) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
    have h1 : ContinuousAt (fun t => ((trapezoidWindow a b wLo wHi t / t : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuous_trapezoidWindow hwLo hwHi).continuousAt.div continuousAt_id hu_pos.ne')
    have h2 : ContinuousAt (fun t : ℝ => Complex.exp (I * (ξ : ℂ) * (t : ℂ))) u :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
    exact (h1.mul h2).continuousWithinAt
  have hi1 : IntervalIntegrable (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) volume (a - wLo) a :=
    (hcont.mono (by rw [Set.uIcc_of_le hle1]; intro u hu; exact ⟨hu.1, by linarith [hu.2]⟩)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) volume a b :=
    (hcont.mono (by rw [Set.uIcc_of_le hab]; intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)).intervalIntegrable
  have hi3 : IntervalIntegrable (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) volume b (b + wHi) :=
    (hcont.mono (by rw [Set.uIcc_of_le hle3]; intro u hu; exact ⟨by linarith [hu.1], hu.2⟩)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3),
    ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
  -- Piece 1: `[lo, a]`
  have hP1 : ∫ u in (a - wLo)..a, ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      (((1 / a : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
        ∫ u in (a - wLo)..a, (((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    have hcongr : EqOn (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))
        (fun u => ((((u - (a - wLo)) / (wLo * u) : ℝ) : ℂ)) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) (Set.uIcc (a - wLo) a) := by
      intro u hu
      rw [Set.uIcc_of_le hle1] at hu
      dsimp only
      rw [trapezoidWindow_eq_left_ramp hwLo hab hu.1 hu.2, div_div]
    rw [intervalIntegral.integral_congr hcongr]
    have hibp := ibp_exp_piece hle1 hξ (fun u => (u - (a - wLo)) / (wLo * u)) (fun u => (a - wLo) / (wLo * u ^ 2))
      (fun u hu => by
        rw [Set.uIcc_of_le hle1] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        have hd := ((hasDerivAt_id u).sub_const (a - wLo)).fun_div ((hasDerivAt_id u).const_mul wLo)
          (mul_ne_zero hwLo.ne' hu0)
        refine hd.congr_deriv ?_
        simp only [id_eq]; field_simp [hwLo.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hle1] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero hwLo.ne' (pow_ne_zero 2 hu0))).continuousWithinAt)
    rw [hibp]
    have ha_val : (a - (a - wLo)) / (wLo * a) = 1 / a := by field_simp [hwLo.ne', ha_pos.ne']; ring
    have hlo_val : (a - wLo - (a - wLo)) / (wLo * (a - wLo)) = 0 := by simp
    rw [ha_val, hlo_val, Complex.ofReal_zero, zero_mul, sub_zero]
  -- Piece 2: `[a, b]`
  have hP2 : ∫ u in a..b, ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      ((((1 / b : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
        ((1 / a : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ))) -
        ∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    have hcongr : EqOn (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))
        (fun u => (((1 / u : ℝ) : ℂ)) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) (Set.uIcc a b) := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      dsimp only
      rw [trapezoidWindow_eq_one_of_mem_Icc hwLo hu.1 hu.2]
    rw [intervalIntegral.integral_congr hcongr]
    exact ibp_exp_piece hab hξ (fun u => 1 / u) (fun u => -(1 / u ^ 2))
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        simpa [one_div, neg_div] using hasDerivAt_inv hu0)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).neg.continuousWithinAt)
  -- Piece 3: `[b, hi]`
  have hP3 : ∫ u in b..(b + wHi), ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      (-(((1 / b : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ))) -
        ∫ u in b..(b + wHi), ((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    have hcongr : EqOn (fun u => ((trapezoidWindow a b wLo wHi u / u : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))
        (fun u => ((((b + wHi - u) / (wHi * u) : ℝ) : ℂ)) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) (Set.uIcc b (b + wHi)) := by
      intro u hu
      rw [Set.uIcc_of_le hle3] at hu
      dsimp only
      rw [trapezoidWindow_eq_right_ramp hwLo hwHi hab hu.1 hu.2, div_div]
    rw [intervalIntegral.integral_congr hcongr]
    have hibp := ibp_exp_piece hle3 hξ (fun u => (b + wHi - u) / (wHi * u)) (fun u => -((b + wHi) / (wHi * u ^ 2)))
      (fun u hu => by
        rw [Set.uIcc_of_le hle3] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        have hd := ((hasDerivAt_const u (b + wHi)).fun_sub (hasDerivAt_id u)).fun_div
          ((hasDerivAt_id u).const_mul wHi) (mul_ne_zero hwHi.ne' hu0)
        refine hd.congr_deriv ?_
        simp only [id_eq]; field_simp [hwHi.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hle3] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero hwHi.ne' (pow_ne_zero 2 hu0))).neg.continuousWithinAt)
    rw [hibp]
    have hb_val : (b + wHi - b) / (wHi * b) = 1 / b := by field_simp [hwHi.ne', hb_pos.ne']; ring
    have hhi_val : (b + wHi - (b + wHi)) / (wHi * (b + wHi)) = 0 := by simp
    rw [hb_val, hhi_val, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [hP1, hP2, hP3]
  ring

private lemma integral_inv_sq_Icc {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫ u in p..q, (1 : ℝ) / u ^ 2 = 1 / p - 1 / q := by
  have hd : ∀ u ∈ Set.uIcc p q, HasDerivAt (fun t : ℝ => -(1 / t)) ((1 : ℝ) / u ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le hp hu.1).ne'
    simpa [one_div] using (hasDerivAt_inv hu0).fun_neg
  have hint : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u ^ 2) volume p q := by
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hpq] at hu
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (lt_of_lt_of_le hp hu.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private lemma integral_inv_cube_Icc {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫ u in p..q, (2 : ℝ) / u ^ 3 = 1 / p ^ 2 - 1 / q ^ 2 := by
  have hd : ∀ u ∈ Set.uIcc p q, HasDerivAt (fun t : ℝ => -(1 / t ^ 2)) ((2 : ℝ) / u ^ 3) u := by
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le hp hu.1).ne'
    have h := (hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
    refine h.neg.congr_deriv ?_
    field_simp [hu0]; ring
  have hint : IntervalIntegrable (fun u : ℝ => (2 : ℝ) / u ^ 3) volume p q := by
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hpq] at hu
    exact (continuousAt_const.div (continuousAt_id.pow 3)
      (pow_ne_zero 3 (lt_of_lt_of_le hp hu.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

/-- 1st-order Fourier variation bound matching `first = 2 / a` in `zerokernel` (line 1336). -/
theorem norm_trapezoidFourier_le_first {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖trapezoidFourier a b wLo wHi ξ‖ ≤ (2 / a) / |ξ| := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  rw [trapezoidFourier_ibp_one hwLo hwHi hlo hab hξ, norm_div, norm_neg, norm_mul, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg ξ)
  have h1 : ‖∫ u in (a - wLo)..a, (((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / a := by
    calc _ ≤ ∫ u in (a - wLo)..a, ‖(((a - wLo) / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ u in (a - wLo)..a, ((a - wLo) / wLo) * (1 / u ^ 2) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith)] at hu
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          ring
      _ = ((a - wLo) / wLo) * (1 / (a - wLo) - 1 / a) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sq_Icc hlo (by linarith)]
      _ = 1 / a := by field_simp [hwLo.ne', hlo.ne', ha_pos.ne']; ring
  have h2 : ‖∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / a - 1 / b := by
    calc _ ≤ ∫ u in a..b, ‖((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ u in a..b, (1 : ℝ) / u ^ 2 := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]
      _ = 1 / a - 1 / b := integral_inv_sq_Icc ha_pos hab
  have h3 : ‖∫ u in b..(b + wHi), ((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / b := by
    calc _ ≤ ∫ u in b..(b + wHi), ‖((-((b + wHi) / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ u in b..(b + wHi), ((b + wHi) / wHi) * (1 / u ^ 2) := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]
          ring
      _ = ((b + wHi) / wHi) * (1 / b - 1 / (b + wHi)) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sq_Icc hb_pos (by linarith)]
      _ = 1 / b := by field_simp [hwHi.ne', hb_pos.ne', (show b + wHi ≠ 0 by linarith)]; ring
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith [h1, h2, h3, show 1 / a + (1 / a - 1 / b) + 1 / b = 2 / a by ring]

/-- 2nd-order Fourier variation bound matching `second = jumps + variation` in `zerokernel` (lines 1337–1340). -/
theorem norm_trapezoidFourier_le_second {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    let lo := a - wLo
    let hi := b + wHi
    let jumps := (1 / lo + 1 / a) / wLo + (1 / b + 1 / hi) / wHi
    let variation := lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo + (1 / a ^ 2 - 1 / b ^ 2) +
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi
    ‖trapezoidFourier a b wLo wHi ξ‖ ≤ (jumps + variation) / ξ ^ 2 := by
  intro lo hi jumps variation
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hhi_pos : 0 < hi := by dsimp [hi]; linarith
  -- Apply 2nd IBP to each of the 3 pieces in `trapezoidFourier_ibp_one`
  have hI1 : ∫ u in lo..a, ((lo / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      ((((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
        ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ))) -
        ∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    have hibp := ibp_exp_piece (by dsimp [lo]; linarith : lo ≤ a) hξ
      (fun u => lo / (wLo * u ^ 2)) (fun u => -(2 * lo / (wLo * u ^ 3)))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        have hd := (hasDerivAt_const u lo).fun_div ((hasDerivAt_pow 2 u).const_mul wLo)
          (mul_ne_zero hwLo.ne' (pow_ne_zero 2 hu0))
        refine hd.congr_deriv ?_; field_simp [hwLo.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwLo.ne' (pow_ne_zero 3 hu0))).neg.continuousWithinAt)
    have hlo_simp : lo / (wLo * lo ^ 2) = 1 / (wLo * lo) := by field_simp [hwLo.ne', hlo.ne']
    simpa [hlo_simp] using hibp
  have hI2 : ∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      (((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
        ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
        ∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    exact ibp_exp_piece hab hξ (fun u => -(1 / u ^ 2)) (fun u => 2 / u ^ 3)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        have hd := (hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
        refine hd.neg.congr_deriv ?_; field_simp [hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hu0)).continuousWithinAt)
  have hI3 : ∫ u in b..hi, ((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)) =
      ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ)) -
        ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ))) -
        ∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) := by
    have hibp := ibp_exp_piece (by dsimp [hi]; linarith : b ≤ hi) hξ
      (fun u => -(hi / (wHi * u ^ 2))) (fun u => 2 * hi / (wHi * u ^ 3))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        have hd := (hasDerivAt_const u hi).fun_div ((hasDerivAt_pow 2 u).const_mul wHi)
          (mul_ne_zero hwHi.ne' (pow_ne_zero 2 hu0))
        refine hd.neg.congr_deriv ?_; field_simp [hwHi.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwHi.ne' (pow_ne_zero 3 hu0))).continuousWithinAt)
    have hhi_simp : -(hi / (wHi * hi ^ 2)) = -(1 / (wHi * hi)) := by field_simp [hwHi.ne', hhi_pos.ne']
    simpa [hhi_simp] using hibp
  -- Combine interior boundary jumps at `a` (`lo/(wLo*a^2) + 1/a^2 = 1/(wLo*a)`) and `b` (`-1/b^2 + hi/(wHi*b^2) = 1/(wHi*b)`)
  have hjump_a : lo / (wLo * a ^ 2) + 1 / a ^ 2 = 1 / (wLo * a) := by
    dsimp [lo]; field_simp [hwLo.ne', ha_pos.ne']; ring
  have hjump_b : -(1 / b ^ 2) + hi / (wHi * b ^ 2) = 1 / (wHi * b) := by
    dsimp [hi]; field_simp [hwHi.ne', hb_pos.ne']; ring
  have htot := trapezoidFourier_ibp_one hwLo hwHi hlo hab hξ
  change trapezoidFourier a b wLo wHi ξ = _ at htot
  rw [htot, hI1, hI2, hI3]
  have hcomb :
      -(((((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
          ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ))) -
          ∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) +
        ((((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
          ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ))) -
          ∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ)) +
        ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ)) -
          ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ))) -
          ∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) / (I * (ξ : ℂ))) /
        (I * (ξ : ℂ)) =
      -(((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
        ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ)) +
        ((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
        ((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ)) -
        (∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) -
        (∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) -
        (∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))) /
        ((I * (ξ : ℂ)) ^ 2) := by
    have hca : (((lo / (wLo * a ^ 2) : ℝ) : ℂ) - ((-(1 / a ^ 2) : ℝ) : ℂ)) = ((1 / (wLo * a) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; linarith [hjump_a]
    have hcb : (((-(1 / b ^ 2) : ℝ) : ℂ) - ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ)) = ((1 / (wHi * b) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub]; congr 1; linarith [hjump_b]
    have hnum :
        (((lo / (wLo * a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
            ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ))) -
            (∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) +
          ((((-(1 / b ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
            ((-(1 / a ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ))) -
            ∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) +
          ((((-(1 / (wHi * hi)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ)) -
            ((-(hi / (wHi * b ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ))) -
            ∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) =
        ((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) -
          ((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ)) +
          ((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ)) -
          ((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ)) -
          (∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) -
          (∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) -
          (∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))) := by
      have hneg_hi : ((-(1 / (wHi * hi)) : ℝ) : ℂ) = -((1 / (wHi * hi) : ℝ) : ℂ) := Complex.ofReal_neg _
      rw [hneg_hi]
      linear_combination hca * Complex.exp (I * (ξ : ℂ) * (a : ℂ)) + hcb * Complex.exp (I * (ξ : ℂ) * (b : ℂ))
    rw [← add_div, ← add_div, neg_div, div_div, ← neg_div, ← sq, hnum]
  rw [hcomb, norm_div, norm_neg, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  apply div_le_div_of_nonneg_right _ (sq_nonneg ξ)
  -- Bound the 3 variation integrals
  have hv1 : ‖∫ u in lo..a, ((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo := by
    calc _ ≤ ∫ u in lo..a, ‖((-(2 * lo / (wLo * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by dsimp [lo]; linarith)
      _ = ∫ u in lo..a, (lo / wLo) * (2 / u ^ 3) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]
          ring
      _ = (lo / wLo) * (1 / lo ^ 2 - 1 / a ^ 2) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_cube_Icc hlo (by linarith)]
      _ = lo * (1 / lo ^ 2 - 1 / a ^ 2) / wLo := by ring
  have hv2 : ‖∫ u in a..b, (((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      1 / a ^ 2 - 1 / b ^ 2 := by
    calc _ ≤ ∫ u in a..b, ‖(((2 / u ^ 3) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ u in a..b, (2 : ℝ) / u ^ 3 := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le hab] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = 1 / a ^ 2 - 1 / b ^ 2 := integral_inv_cube_Icc ha_pos hab
  have hv3 : ‖∫ u in b..hi, (((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi := by
    calc _ ≤ ∫ u in b..hi, ‖(((2 * hi / (wHi * u ^ 3)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by dsimp [hi]; linarith)
      _ = ∫ u in b..hi, (hi / wHi) * (2 / u ^ 3) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hb_pos hu.1
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          ring
      _ = (hi / wHi) * (1 / b ^ 2 - 1 / hi ^ 2) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_cube_Icc hb_pos (by dsimp [hi]; linarith)]
      _ = hi * (1 / b ^ 2 - 1 / hi ^ 2) / wHi := by ring
  have hb1 : ‖((1 / (wLo * a) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (a : ℂ))‖ = 1 / (wLo * a) := by
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb2 : ‖((1 / (wLo * lo) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (lo : ℂ))‖ = 1 / (wLo * lo) := by
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb3 : ‖((1 / (wHi * b) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (b : ℂ))‖ = 1 / (wHi * b) := by
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hb4 : ‖((1 / (wHi * hi) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (hi : ℂ))‖ = 1 / (wHi * hi) := by
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hj_eq : jumps = 1 / (wLo * a) + 1 / (wLo * lo) + 1 / (wHi * b) + 1 / (wHi * hi) := by
    dsimp [jumps]; ring
  have htri : ∀ (z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℂ),
      ‖z₁ - z₂ + z₃ - z₄ - z₅ - z₆ - z₇‖ ≤
        ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ + ‖z₇‖ := by
    intro z₁ z₂ z₃ z₄ z₅ z₆ z₇
    have t1 := norm_sub_le (z₁ - z₂ + z₃ - z₄ - z₅ - z₆) z₇
    have t2 := norm_sub_le (z₁ - z₂ + z₃ - z₄ - z₅) z₆
    have t3 := norm_sub_le (z₁ - z₂ + z₃ - z₄) z₅
    have t4 := norm_sub_le (z₁ - z₂ + z₃) z₄
    have t5 := norm_add_le (z₁ - z₂) z₃
    have t6 := norm_sub_le z₁ z₂
    linarith
  refine (htri _ _ _ _ _ _ _).trans ?_
  rw [hb1, hb2, hb3, hb4]
  dsimp [variation]
  linarith

/-- Piecewise 3-component Fourier variation bound matching `endpoint_masses` / `endpoint_variations`
    in `zerokernel` (lines 1341–1364). -/
theorem norm_trapezoidFourier_le_pieces {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    let lo := a - wLo
    let hi := b + wHi
    ‖trapezoidFourier a b wLo wHi ξ‖ ≤
      (min (1 / a) ((2 / (wLo * lo)) / |ξ|) +
       min (1 / b) ((2 * hi / (wHi * b ^ 2)) / |ξ|) +
       min (1 / a - 1 / b) ((2 / a ^ 2) / |ξ|)) / |ξ| := by
  intro lo hi
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hhi_pos : 0 < hi := by dsimp [hi]; linarith
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  -- Helper: any monotone nonincreasing nonnegative `g` on `[p, q]` satisfies `‖∫ g(u) e^(iξu)‖ ≤ (2 * g p) / |ξ|`
  have hmonotone_ibp : ∀ (p q : ℝ) (hpq : p ≤ q) (g g' : ℝ → ℝ),
      (∀ u ∈ Set.uIcc p q, HasDerivAt g (g' u) u) →
      ContinuousOn g' (Set.uIcc p q) →
      (∀ u ∈ Set.Icc p q, g' u ≤ 0) →
      0 ≤ g q →
      ‖∫ u in p..q, (g u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ (2 * g p) / |ξ| := by
    intro p q hpq g g' hd hcont hgnp hgq
    rw [ibp_exp_piece hpq hξ g g' hd hcont, norm_div, norm_mul, norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ hξ_pos.le
    have hgp : g q ≤ g p := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
      have hnp : ∫ u in p..q, g' u ≤ 0 := by
        have h0 := intervalIntegral.integral_mono_on hpq (hcont.intervalIntegrable (μ := volume))
          (intervalIntegrable_const (μ := volume)) (fun u hu => hgnp u hu)
        simpa using h0
      linarith
    have hint_g' : ‖∫ u in p..q, (g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ g p - g q := by
      calc _ ≤ ∫ u in p..q, ‖(g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hpq
        _ = ∫ u in p..q, (-g' u) := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le hpq] at hu
            rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonpos (hgnp u hu)]
        _ = -(∫ u in p..q, g' u) := intervalIntegral.integral_neg
        _ = g p - g q := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]; ring
    have h1 := norm_sub_le
      ((g q : ℂ) * Complex.exp (I * (ξ : ℂ) * (q : ℂ)) - (g p : ℂ) * Complex.exp (I * (ξ : ℂ) * (p : ℂ)))
      (∫ u in p..q, (g' u : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ)))
    have h2 := norm_sub_le
      ((g q : ℂ) * Complex.exp (I * (ξ : ℂ) * (q : ℂ)))
      ((g p : ℂ) * Complex.exp (I * (ξ : ℂ) * (p : ℂ)))
    rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg hgq,
      norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (hgq.trans hgp)] at h2
    linarith
  rw [trapezoidFourier_ibp_one hwLo hwHi hlo hab hξ, norm_div, norm_neg, norm_mul, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ hξ_pos.le
  -- Piece 1 bound
  have hP1_a : ‖∫ u in lo..a, ((lo / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / a := by
    calc _ ≤ ∫ u in lo..a, ‖((lo / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by dsimp [lo]; linarith)
      _ = ∫ u in lo..a, (lo / wLo) * (1 / u ^ 2) := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
      _ = 1 / a := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sq_Icc hlo (by linarith)]
          field_simp [hwLo.ne', hlo.ne', ha_pos.ne']; ring
  have hP1_b : ‖∫ u in lo..a, ((lo / (wLo * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      (2 / (wLo * lo)) / |ξ| := by
    have h := hmonotone_ibp lo a (by dsimp [lo]; linarith)
      (fun u => lo / (wLo * u ^ 2)) (fun u => -(2 * lo / (wLo * u ^ 3)))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        refine ((hasDerivAt_const u lo).fun_div ((hasDerivAt_pow 2 u).const_mul wLo)
          (mul_ne_zero hwLo.ne' (pow_ne_zero 2 hu0))).congr_deriv ?_; field_simp [hwLo.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [lo]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwLo.ne' (pow_ne_zero 3 hu0))).neg.continuousWithinAt)
      (fun u hu => by have := lt_of_lt_of_le hlo hu.1; exact neg_nonpos.mpr (by positivity))
      (by positivity)
    have hsimp : 2 * (lo / (wLo * lo ^ 2)) = 2 / (wLo * lo) := by field_simp [hwLo.ne', hlo.ne']
    rwa [hsimp] at h
  -- Piece 2 bound (negate inside norm so integrand is `+1/u^2`)
  have hP2_eq : ‖∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ =
      ‖∫ u in a..b, ((1 / u ^ 2 : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ := by
    rw [← norm_neg, ← intervalIntegral.integral_neg]
    congr 1; refine intervalIntegral.integral_congr fun u _ => ?_; push_cast; ring
  have hP2_a : ‖∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / a - 1 / b := by
    calc _ ≤ ∫ u in a..b, ‖((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ u in a..b, (1 : ℝ) / u ^ 2 := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]
      _ = 1 / a - 1 / b := integral_inv_sq_Icc ha_pos hab
  have hP2_b : ‖∫ u in a..b, ((-(1 / u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      (2 / a ^ 2) / |ξ| := by
    rw [hP2_eq]
    have h := hmonotone_ibp a b hab (fun u => 1 / u ^ 2) (fun u => -(2 / u ^ 3))
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        refine ((hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_pow 2 u)
          (pow_ne_zero 2 hu0)).congr_deriv ?_; field_simp [hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 hu0)).neg.continuousWithinAt)
      (fun u hu => by have := lt_of_lt_of_le ha_pos hu.1; exact neg_nonpos.mpr (by positivity))
      (by positivity)
    rw [mul_one_div] at h
    exact h
  -- Piece 3 bound
  have hP3_eq : ‖∫ u in b..hi, ((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ =
      ‖∫ u in b..hi, ((hi / (wHi * u ^ 2) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ := by
    rw [← norm_neg, ← intervalIntegral.integral_neg]
    congr 1; refine intervalIntegral.integral_congr fun u _ => ?_; push_cast; ring
  have hP3_a : ‖∫ u in b..hi, ((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤ 1 / b := by
    calc _ ≤ ∫ u in b..hi, ‖((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by dsimp [hi]; linarith)
      _ = ∫ u in b..hi, (hi / wHi) * (1 / u ^ 2) := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity)]; ring
      _ = 1 / b := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sq_Icc hb_pos (by dsimp [hi]; linarith)]
          field_simp [hwHi.ne', hb_pos.ne', hhi_pos.ne']; ring
  have hP3_b : ‖∫ u in b..hi, ((-(hi / (wHi * u ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (ξ : ℂ) * (u : ℂ))‖ ≤
      (2 * hi / (wHi * b ^ 2)) / |ξ| := by
    rw [hP3_eq]
    have h := hmonotone_ibp b hi (by dsimp [hi]; linarith)
      (fun u => hi / (wHi * u ^ 2)) (fun u => -(2 * hi / (wHi * u ^ 3)))
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        refine ((hasDerivAt_const u hi).fun_div ((hasDerivAt_pow 2 u).const_mul wHi)
          (mul_ne_zero hwHi.ne' (pow_ne_zero 2 hu0))).congr_deriv ?_; field_simp [hwHi.ne', hu0]; ring)
      (fun u hu => by
        rw [Set.uIcc_of_le (by dsimp [hi]; linarith)] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hb_pos hu.1).ne'
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
          (mul_ne_zero hwHi.ne' (pow_ne_zero 3 hu0))).neg.continuousWithinAt)
      (fun u hu => by have := lt_of_lt_of_le hb_pos hu.1; exact neg_nonpos.mpr (by positivity))
      (by positivity)
    have hsimp : 2 * (hi / (wHi * b ^ 2)) = 2 * hi / (wHi * b ^ 2) := by ring
    rwa [hsimp] at h
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hm1 := le_min hP1_a hP1_b
  have hm2 := le_min hP2_a hP2_b
  have hm3 := le_min hP3_a hP3_b
  linarith

/-! ## Part 3: Sharp Digamma Bounds & GRH Poisson Zero-Density (`α ∈ (1/2, 5/2]`, Rigor Fix #3) -/

/-- Exact Euler–Maclaurin remainder identity for `f(u) = (z + u)⁻¹` on `[k, k + 1]`:
    `Complex.log (z + k + 1) - Complex.log (z + k) - ((z + k)⁻¹ + (z + k + 1)⁻¹) / 2 = -∫_k^{k+1} ((u-k)(k+1-u)/2) * (2 / (z+u)^3) du`. -/
private lemma eulerMaclaurin_inv_step {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    (Complex.log (z + ((k + 1 : ℕ) : ℂ)) - Complex.log (z + (k : ℂ))) -
        ((z + (k : ℂ))⁻¹ + (z + ((k + 1 : ℕ) : ℂ))⁻¹) / 2 =
      -∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)) := by
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hzu_re : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), 0 < (z + (u : ℂ)).re := by
    intro u hu
    rw [Set.uIcc_of_le hk_le] at hu
    simp; linarith [Nat.cast_nonneg (α := ℝ) k, hu.1]
  have hzu_ne : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), z + (u : ℂ) ≠ 0 := fun u hu =>
    Complex.ne_zero_of_re_pos (hzu_re u hu)
  let Φ : ℝ → ℂ := fun u =>
    ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (-(1 / (z + (u : ℂ)) ^ 2))) -
      ((((k : ℝ) + 1 / 2 - u : ℝ) : ℂ) * (z + (u : ℂ))⁻¹)
  have hΦ_deriv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt Φ
        ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3) +
          (z + (u : ℂ))⁻¹) u := by
    intro u hu
    have hne := hzu_ne u hu
    have hlin : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 u := by
      simpa using (hasDerivAt_const u z).fun_add (Complex.ofRealCLM.hasDerivAt (x := u))
    have hd_inv : HasDerivAt (fun t : ℝ => (z + (t : ℂ))⁻¹) (-(1 / (z + (u : ℂ)) ^ 2)) u := by
      have h := (hasDerivAt_const u (1 : ℂ)).fun_div hlin hne
      simpa only [one_div, zero_mul, one_mul, zero_sub, neg_div] using h
    have hd_inv2 : HasDerivAt (fun t : ℝ => -(1 / (z + (t : ℂ)) ^ 2)) (2 / (z + (u : ℂ)) ^ 3) u := by
      have h := (hasDerivAt_const u (1 : ℂ)).fun_div (hlin.pow 2) (pow_ne_zero 2 hne)
      refine h.fun_neg.congr_deriv ?_
      simp only [Pi.pow_apply]; field_simp [hne]; ring
    have hd_b2 : HasDerivAt (fun t : ℝ => (((t - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - t) / 2 : ℝ) : ℂ))
        ((((k : ℝ) + 1 / 2 - u : ℝ) : ℂ)) u := by
      have hr : HasDerivAt (fun t : ℝ => (t - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - t) / 2)
          ((k : ℝ) + 1 / 2 - u) u := by
        have h1 := ((hasDerivAt_id u).sub_const (k : ℝ)).fun_mul
          ((hasDerivAt_const u (((k + 1 : ℕ) : ℝ))).fun_sub (hasDerivAt_id u))
        refine (h1.div_const 2).congr_deriv ?_; simp only [id_eq]; push_cast; ring
      exact hr.ofReal_comp
    have hd_b1 : HasDerivAt (fun t : ℝ => (((k : ℝ) + 1 / 2 - t : ℝ) : ℂ)) (-1 : ℂ) u := by
      have hr : HasDerivAt (fun t : ℝ => (k : ℝ) + 1 / 2 - t) (-1) u := by
        simpa using (hasDerivAt_const u ((k : ℝ) + 1 / 2)).fun_sub (hasDerivAt_id u)
      simpa using hr.ofReal_comp
    refine ((hd_b2.fun_mul hd_inv2).fun_sub (hd_b1.fun_mul hd_inv)).congr_deriv ?_
    ring
  have hint_g : IntervalIntegrable (fun u : ℝ => (z + (u : ℂ))⁻¹) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    (ContinuousOn.inv₀ (continuousOn_const.add Complex.continuous_ofReal.continuousOn) hzu_ne).intervalIntegrable
  have hint_r : IntervalIntegrable
      (fun u : ℝ => ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)))
      volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    have hc1 : ContinuousOn (fun u : ℝ => (((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ))
        (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      (Complex.continuous_ofReal.comp
        (((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).div_const 2)).continuousOn
    have hlin_c : Continuous (fun u : ℝ => z + (u : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    have hc2 : ContinuousOn (fun u : ℝ => (2 : ℂ) / (z + (u : ℂ)) ^ 3) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      simp_rw [div_eq_mul_inv]
      exact continuousOn_const.mul ((hlin_c.pow 3).continuousOn.inv₀ fun u hu => pow_ne_zero 3 (hzu_ne u hu))
    exact hc1.mul hc2
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv (hint_r.add hint_g)
  rw [intervalIntegral.integral_add hint_r hint_g] at hftc1
  have hΦ_diff : Φ ((k + 1 : ℕ) : ℝ) - Φ (k : ℝ) =
      ((z + (k : ℂ))⁻¹ + (z + ((k + 1 : ℕ) : ℂ))⁻¹) / 2 := by
    dsimp [Φ]
    have h1 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) / 2 = 0 := by ring
    have h2 : ((k : ℝ) - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 = 0 := by ring
    have h3 : (k : ℝ) + 1 / 2 - ((k + 1 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by push_cast; ring
    have h4 : (k : ℝ) + 1 / 2 - (k : ℝ) = (1 / 2 : ℝ) := by ring
    rw [h1, h2, h3, h4]
    push_cast; ring
  have hlog_int : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (z + (u : ℂ))⁻¹ =
      Complex.log (z + ((k + 1 : ℕ) : ℂ)) - Complex.log (z + (k : ℂ)) := by
    have hd_log : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => Complex.log (z + (t : ℂ))) ((z + (u : ℂ))⁻¹) u := by
      intro u hu
      have hmem : z + (u : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hzu_re u hu))
      have hlogC : HasDerivAt (fun w : ℂ => Complex.log (z + w)) ((z + (u : ℂ))⁻¹) (u : ℂ) := by
        have hlinC : HasDerivAt (fun w : ℂ => z + w) 1 (u : ℂ) := by
          simpa using (hasDerivAt_const (u : ℂ) z).fun_add (hasDerivAt_id (u : ℂ))
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hmem).comp (u : ℂ) hlinC
      exact hlogC.comp_ofReal
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hint_g
  rw [hΦ_diff, hlog_int] at hftc1
  linear_combination hftc1

private lemma integral_inv_norm_cube_le {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    ∫ u in (0 : ℝ)..(N : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 ≤
      1 / (‖z‖ * (‖z‖ + z.re)) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  by_cases hy : z.im = 0
  · have hnorm_eq : ∀ u : ℝ, 0 ≤ u → ‖z + (u : ℂ)‖ = z.re + u := fun u hu => by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [hy, Real.sqrt_mul_self (by linarith : 0 ≤ z.re + u)]
    have hz_norm : ‖z‖ = z.re := by simpa using hnorm_eq 0 le_rfl
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (N : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / (2 * (z.re + t) ^ 2))) (1 / (z.re + u) ^ 3) u := by
      intro u hu
      rw [Set.uIcc_of_le hN0] at hu
      have hpos : 0 < z.re + u := by linarith [hu.1]
      have hd1 := (hasDerivAt_const u (1 : ℝ)).fun_div
        ((((hasDerivAt_const u z.re).fun_add (hasDerivAt_id u)).pow 2).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hpos.ne'))
      refine hd1.fun_neg.congr_deriv ?_
      simp only [Pi.pow_apply, id_eq]; field_simp [hpos.ne']; ring
    have hint : IntervalIntegrable (fun u : ℝ => 1 / (z.re + u) ^ 3) volume (0 : ℝ) (N : ℝ) := by
      refine ContinuousOn.intervalIntegrable fun u hu => ?_
      rw [Set.uIcc_of_le hN0] at hu
      exact (continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 3)
        (pow_ne_zero 3 (by linarith [hu.1] : z.re + u ≠ 0))).continuousWithinAt
    have hcongr : EqOn (fun u : ℝ => 1 / ‖z + (u : ℂ)‖ ^ 3) (fun u : ℝ => 1 / (z.re + u) ^ 3)
        (Set.uIcc (0 : ℝ) (N : ℝ)) := fun u hu => by
      rw [Set.uIcc_of_le hN0] at hu; dsimp only; rw [hnorm_eq u hu.1]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hz_norm]
    have hnn : 0 ≤ 1 / (2 * (z.re + (N : ℝ)) ^ 2) := by positivity
    have heq : 1 / (2 * (z.re + 0) ^ 2) = 1 / (z.re * (z.re + z.re)) := by ring
    linarith
  · -- Nonzero imaginary part `y ≠ 0`: exact antiderivative `(x + u) / (y^2 * √((x + u)^2 + y^2))`
    let F : ℝ → ℝ := fun u => (z.re + u) / (z.im ^ 2 * Real.sqrt ((z.re + u) ^ 2 + z.im ^ 2))
    have hy2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hy
    have hnorm_sq : ∀ u : ℝ, ‖z + (u : ℂ)‖ = Real.sqrt ((z.re + u) ^ 2 + z.im ^ 2) := fun u => by
      rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
    have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) (N : ℝ),
        HasDerivAt F (1 / ‖z + (u : ℂ)‖ ^ 3) u := by
      intro u _
      have hr_pos : 0 < (z.re + u) ^ 2 + z.im ^ 2 := by positivity
      have hsq_pos : 0 < Real.sqrt ((z.re + u) ^ 2 + z.im ^ 2) := Real.sqrt_pos.mpr hr_pos
      have hlin : HasDerivAt (fun t : ℝ => z.re + t) 1 u := by
        simpa using (hasDerivAt_const u z.re).fun_add (hasDerivAt_id u)
      have hrad : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * (z.re + u)) u := by
        simpa using (hlin.pow 2).add_const (z.im ^ 2)
      have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt ((z.re + t) ^ 2 + z.im ^ 2))
          ((z.re + u) / Real.sqrt ((z.re + u) ^ 2 + z.im ^ 2)) u := by
        refine (hrad.sqrt hr_pos.ne').congr_deriv ?_; ring
      have hd := hlin.fun_div (hsqrt.const_mul (z.im ^ 2)) (mul_ne_zero hy2.ne' hsq_pos.ne')
      refine hd.congr_deriv ?_
      rw [hnorm_sq u]
      have hsq2 : Real.sqrt ((z.re + u) ^ 2 + z.im ^ 2) ^ 2 = (z.re + u) ^ 2 + z.im ^ 2 :=
        Real.sq_sqrt hr_pos.le
      field_simp [hy2.ne', hsq_pos.ne']
      rw [hsq2]; ring
    have hint : IntervalIntegrable (fun u : ℝ => 1 / ‖z + (u : ℂ)‖ ^ 3) volume (0 : ℝ) (N : ℝ) := by
      refine ContinuousOn.intervalIntegrable fun u _ => ?_
      have hne : ‖z + (u : ℂ)‖ ≠ 0 := by rw [hnorm_sq u]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
      exact (continuousAt_const.div
        (((continuousAt_const.add Complex.continuous_ofReal.continuousAt).norm).pow 3)
        (pow_ne_zero 3 hne)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    dsimp [F]
    have hFN_le : (z.re + (N : ℝ)) / (z.im ^ 2 * Real.sqrt ((z.re + (N : ℝ)) ^ 2 + z.im ^ 2)) ≤ 1 / z.im ^ 2 := by
      have hle : z.re + (N : ℝ) ≤ Real.sqrt ((z.re + (N : ℝ)) ^ 2 + z.im ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg z.im])
      have hsq_pos : 0 < Real.sqrt ((z.re + (N : ℝ)) ^ 2 + z.im ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_div_iff₀ (mul_pos hy2 hsq_pos) hy2]
      nlinarith
    have hnorm0 : Real.sqrt ((z.re + 0) ^ 2 + z.im ^ 2) = ‖z‖ := by
      simpa using (hnorm_sq 0).symm
    rw [hnorm0, add_zero]
    have hnorm_ge : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hz hnorm_ge
    have hsq_z : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have halg : 1 / z.im ^ 2 - z.re / (z.im ^ 2 * ‖z‖) = 1 / (‖z‖ * (‖z‖ + z.re)) := by
      field_simp [hy2.ne', hnorm_pos.ne', (show ‖z‖ + z.re ≠ 0 by linarith)]
      nlinarith [hsq_z]
    linarith

/-- Exact Euler–Maclaurin complex bound on `Complex.digamma z - Complex.log z` for `0 < z.re`. -/
theorem norm_digamma_sub_log_add_inv_two_le {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.digamma z - Complex.log z + 1 / (2 * z)‖ ≤ 1 / (4 * ‖z‖ * (‖z‖ + z.re)) := by
  have hz_ne : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  rw [digamma_eq_gaussDigamma hz]
  -- Let `S_N` be the partial sum of `digamma` minus `log z - 1 / (2 z)`
  let gTerm : ℕ → ℂ := fun k => ((k + 1 : ℕ) : ℂ)⁻¹ - (z + (k : ℂ))⁻¹
  have hgSum : Summable gTerm := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => ‖z - 1‖ * ((k : ℝ) ^ 2)⁻¹)
      ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hzk : z + (k : ℂ) ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
    have heq : gTerm k = (z - 1) / (((k + 1 : ℕ) : ℂ) * (z + (k : ℂ))) := by
      dsimp [gTerm]; field_simp [hk1, hzk]; push_cast; ring
    rw [heq, norm_div, norm_mul, Complex.norm_natCast, div_eq_mul_inv]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : (k : ℝ) ≤ ‖z + (k : ℂ)‖ := by
      calc (k : ℝ) ≤ (z + (k : ℂ)).re := by simp; linarith
        _ ≤ ‖z + (k : ℂ)‖ := Complex.re_le_norm _
    have hprod : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := by
      calc (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) := sq _
        _ ≤ _ := mul_le_mul h1 h2 hk_pos.le (by positivity)
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hk_pos 2) hprod) (norm_nonneg _)
  let seq : ℕ → ℂ := fun N =>
    (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range N, gTerm k) - Complex.log z + 1 / (2 * z)
  have htend_seq : Tendsto seq atTop (𝓝 ((-(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, gTerm k) -
      Complex.log z + 1 / (2 * z))) :=
    (((tendsto_const_nhds.add hgSum.hasSum.tendsto_sum_nat).sub tendsto_const_nhds).add tendsto_const_nhds)
  -- Express `seq N` via Euler-Maclaurin telescoping
  have hseq_eq : ∀ N : ℕ, 1 ≤ N →
      seq N =
        (((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ) +
        (Complex.log (N : ℂ) - Complex.log (z + (N : ℂ))) +
        1 / (2 * (z + (N : ℂ))) -
        ∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlogN : ((Real.log (N : ℝ) : ℝ) : ℂ) = Complex.log (N : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hN_pos.le]
    have hharm : ((harmonic N : ℝ) : ℂ) = ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ)⁻¹ := by
      unfold harmonic; push_cast; rfl
    have htel_log : ∑ k ∈ Finset.range N, (Complex.log (z + ((k + 1 : ℕ) : ℂ)) - Complex.log (z + (k : ℂ))) =
        Complex.log (z + (N : ℂ)) - Complex.log z := by
      simpa using Finset.sum_range_sub (fun k : ℕ => Complex.log (z + (k : ℂ))) N
    have htel_inv : ∑ k ∈ Finset.range N, ((z + ((k + 1 : ℕ) : ℂ))⁻¹ - (z + (k : ℂ))⁻¹) =
        (z + (N : ℂ))⁻¹ - z⁻¹ := by
      simpa using Finset.sum_range_sub (fun k : ℕ => (z + (k : ℂ))⁻¹) N
    have hsum_em :
        (Complex.log (z + (N : ℂ)) - Complex.log z) -
          ((∑ k ∈ Finset.range N, (z + (k : ℂ))⁻¹) + ((z + (N : ℂ))⁻¹ - z⁻¹) / 2) =
        -∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)) := by
      have h1 : ∑ k ∈ Finset.range N,
          ((Complex.log (z + ((k + 1 : ℕ) : ℂ)) - Complex.log (z + (k : ℂ))) -
            ((z + (k : ℂ))⁻¹ + (z + ((k + 1 : ℕ) : ℂ))⁻¹) / 2) =
          -∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => eulerMaclaurin_inv_step hz k
      have h2 : ∑ k ∈ Finset.range N, ((z + (k : ℂ))⁻¹ + (z + ((k + 1 : ℕ) : ℂ))⁻¹) / 2 =
          (∑ k ∈ Finset.range N, (z + (k : ℂ))⁻¹) + ((z + (N : ℂ))⁻¹ - z⁻¹) / 2 := by
        have hstep : ∀ k : ℕ, ((z + (k : ℂ))⁻¹ + (z + ((k + 1 : ℕ) : ℂ))⁻¹) / 2 =
            (z + (k : ℂ))⁻¹ + ((z + ((k + 1 : ℕ) : ℂ))⁻¹ - (z + (k : ℂ))⁻¹) / 2 := fun k => by ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_div, htel_inv]
      rw [Finset.sum_sub_distrib, htel_log, h2] at h1
      exact h1
    dsimp [seq, gTerm]
    rw [Finset.sum_sub_distrib, Complex.ofReal_sub, Complex.ofReal_sub, hharm, hlogN]
    have hinv1 : 1 / (2 * z) = z⁻¹ / 2 := by rw [one_div, mul_inv, mul_comm, ← div_eq_mul_inv]
    have hinv2 : 1 / (2 * (z + (N : ℂ))) = (z + (N : ℂ))⁻¹ / 2 := by
      rw [one_div, mul_inv, mul_comm, ← div_eq_mul_inv]
    rw [hinv1, hinv2]
    linear_combination hsum_em
  -- Bound the tail sum of integrals by `1 / (4 * ‖z‖ * (‖z‖ + z.re))`
  have hrem_bound : ∀ N : ℕ,
      ‖∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3))‖ ≤
        1 / (4 * ‖z‖ * (‖z‖ + z.re)) := by
    intro N
    have hstep : ∀ k : ℕ,
        ‖∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3))‖ ≤
        (1 / 4) * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 := by
      intro k
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc _ ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
              ‖((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hk_le
        _ ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 / 4) * ((1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3) := by
            have hlin_c : Continuous (fun u : ℝ => z + (u : ℂ)) :=
              continuous_const.add Complex.continuous_ofReal
            have hzu_ne_k : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), z + (u : ℂ) ≠ 0 := fun u hu =>
              Complex.ne_zero_of_re_pos (by
                rw [Set.uIcc_of_le hk_le] at hu; simp; linarith [Nat.cast_nonneg (α := ℝ) k, hu.1])
            have hcont1 : ContinuousOn (fun u : ℝ =>
                ‖((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3))‖)
                (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
              refine ContinuousOn.norm ?_
              have hc1 : ContinuousOn (fun u : ℝ => (((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ))
                  (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
                (Complex.continuous_ofReal.comp
                  (((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).div_const 2)).continuousOn
              have hc2 : ContinuousOn (fun u : ℝ => (2 : ℂ) / (z + (u : ℂ)) ^ 3)
                  (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
                simp_rw [div_eq_mul_inv]
                exact continuousOn_const.mul ((hlin_c.pow 3).continuousOn.inv₀ fun u hu => pow_ne_zero 3 (hzu_ne_k u hu))
              exact hc1.mul hc2
            have hcont2 : ContinuousOn (fun u : ℝ => (1 / 4 : ℝ) * ((1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3))
                (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
              simp_rw [one_div]
              exact continuousOn_const.mul
                (((hlin_c.norm).pow 3).continuousOn.inv₀ fun u hu => pow_ne_zero 3 (norm_ne_zero_iff.mpr (hzu_ne_k u hu)))
            refine intervalIntegral.integral_mono_on hk_le (hcont1.intervalIntegrable (μ := volume))
              (hcont2.intervalIntegrable (μ := volume)) fun u hu => ?_
            have hquad : (u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 ≤ 1 / 8 := by
              push_cast; nlinarith [sq_nonneg (u - (k : ℝ) - 1 / 2)]
            have hquad_nn : 0 ≤ (u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 :=
              div_nonneg (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])) (by norm_num)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hquad_nn, norm_div, norm_pow,
              Complex.norm_ofNat]
            calc ((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2) * (2 / ‖z + (u : ℂ)‖ ^ 3)
                ≤ (1 / 8) * (2 / ‖z + (u : ℂ)‖ ^ 3) :=
                  mul_le_mul_of_nonneg_right hquad (by positivity)
              _ = (1 / 4) * (1 / ‖z + (u : ℂ)‖ ^ 3) := by ring
        _ = (1 / 4) * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 :=
            intervalIntegral.integral_const_mul _ _
    have hsum_int : ∀ n : ℕ, ∑ k ∈ Finset.range n, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 =
        ∫ u in (0 : ℝ)..(n : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (Nat.cast_nonneg m)] at hu
          exact (continuousAt_const.div (((continuousAt_const.add Complex.continuous_ofReal.continuousAt).norm).pow 3)
            (pow_ne_zero 3 (norm_ne_zero_iff.mpr (Complex.ne_zero_of_re_pos (by simp; linarith [hu.1]))))).continuousWithinAt
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (by push_cast; linarith : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))] at hu
          exact (continuousAt_const.div (((continuousAt_const.add Complex.continuous_ofReal.continuousAt).norm).pow 3)
            (pow_ne_zero 3 (norm_ne_zero_iff.mpr (Complex.ne_zero_of_re_pos (by
              simp; linarith [Nat.cast_nonneg (α := ℝ) m, hu.1]))))).continuousWithinAt
    calc _ ≤ ∑ k ∈ Finset.range N, ‖∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
              ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (1 / 4) * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = (1 / 4) * ∫ u in (0 : ℝ)..(N : ℝ), (1 : ℝ) / ‖z + (u : ℂ)‖ ^ 3 := by
          rw [← Finset.mul_sum, hsum_int N]
      _ ≤ (1 / 4) * (1 / (‖z‖ * (‖z‖ + z.re))) :=
          mul_le_mul_of_nonneg_left (integral_inv_norm_cube_le hz N) (by norm_num)
      _ = 1 / (4 * ‖z‖ * (‖z‖ + z.re)) := by rw [one_div_mul_one_div]; congr 1; ring
  -- Show the 3 boundary error terms vanish as `N → ∞`
  have ht1 : Tendsto (fun N : ℕ => ‖(((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ)‖)
      atTop (𝓝 0) := by
    have h := Real.tendsto_harmonic_sub_log.sub (tendsto_const_nhds (x := Real.eulerMascheroniConstant))
    rw [sub_self] at h
    simpa only [Complex.norm_real, norm_zero] using h.norm
  have ht2 : Tendsto (fun N : ℕ => ‖Complex.log (N : ℂ) - Complex.log (z + (N : ℂ))‖) atTop (𝓝 0) := by
    have hrat : Tendsto (fun N : ℕ => (z + (N : ℂ)) / (N : ℂ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun N : ℕ => z * ((N : ℂ))⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ‖((N : ℂ))⁻¹‖) atTop (𝓝 0) := by
          simpa [Function.comp_def, norm_inv, Complex.norm_natCast] using
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr h1).const_mul z
      have hcongr : (fun N : ℕ => z * ((N : ℂ))⁻¹ + 1) =ᶠ[atTop] fun N : ℕ => (z + (N : ℂ)) / (N : ℂ) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN0]
      simpa using (hinv.add tendsto_const_nhds).congr' hcongr
    have hlog_rat : Tendsto (fun N : ℕ => Complex.log ((z + (N : ℂ)) / (N : ℂ))) atTop (𝓝 0) := by
      have hc : ContinuousAt Complex.log (1 : ℂ) :=
        (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))).continuousAt
      simpa [Function.comp_def, Complex.log_one] using hc.tendsto.comp hrat
    have hdiff_eq : (fun N : ℕ => ‖Complex.log ((z + (N : ℂ)) / (N : ℂ))‖) =ᶠ[atTop]
        fun N : ℕ => ‖Complex.log (N : ℂ) - Complex.log (z + (N : ℂ))‖ := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hlog_div : Complex.log ((z + (N : ℂ)) / (N : ℂ)) = Complex.log (z + (N : ℂ)) - Complex.log (N : ℂ) := by
        have hre_pos : 0 < ((z + (N : ℂ)) / (N : ℂ)).re := by
          rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
          exact div_pos (by simp; linarith) hN_pos
        have hmul_eq : (z + (N : ℂ)) = ((z + (N : ℂ)) / (N : ℂ)) * (N : ℂ) := by
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hN0]
        have hN_arg : ((N : ℂ)).arg = 0 := by
          rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hN_pos.le]
        have harg_mem : (((z + (N : ℂ)) / (N : ℂ)).arg + ((N : ℂ)).arg) ∈ Set.Ioc (-Real.pi) Real.pi := by
          rw [hN_arg, add_zero]
          exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
        have hadd := Complex.log_mul (Complex.ne_zero_of_re_pos hre_pos)
          (Nat.cast_ne_zero.mpr (by omega)) harg_mem
        rw [← hmul_eq] at hadd
        linear_combination -hadd
      rw [hlog_div, norm_sub_rev]
    have hnorm0 : Tendsto (fun N : ℕ => ‖Complex.log ((z + (N : ℂ)) / (N : ℂ))‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hlog_rat.norm
    exact hnorm0.congr' hdiff_eq
  have ht3 : Tendsto (fun N : ℕ => ‖1 / (2 * (z + (N : ℂ)))‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * ((N : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hge : (N : ℝ) ≤ ‖z + (N : ℂ)‖ := by
      calc (N : ℝ) ≤ (z + (N : ℂ)).re := by simp; linarith
        _ ≤ ‖z + (N : ℂ)‖ := Complex.re_le_norm _
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    have : 1 / (2 * ‖z + (N : ℂ)‖) ≤ 1 / (2 * (N : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [show 1 / (2 * (N : ℝ)) = (1 / 2 : ℝ) * ((N : ℝ))⁻¹ by ring]
  have hlim_rhs : Tendsto (fun N : ℕ =>
      ‖(((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ)‖ +
      ‖Complex.log (N : ℂ) - Complex.log (z + (N : ℂ))‖ +
      ‖1 / (2 * (z + (N : ℂ)))‖ + 1 / (4 * ‖z‖ * (‖z‖ + z.re))) atTop
      (𝓝 (1 / (4 * ‖z‖ * (‖z‖ + z.re)))) := by
    simpa using (((ht1.add ht2).add ht3).add tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto (htend_seq.norm) hlim_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  rw [hseq_eq N hN]
  have t1 := norm_sub_le
    ((((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ) +
      (Complex.log (N : ℂ) - Complex.log (z + (N : ℂ))) + 1 / (2 * (z + (N : ℂ))))
    (∑ k ∈ Finset.range N, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      ((((u - (k : ℝ)) * (((k + 1 : ℕ) : ℝ) - u) / 2 : ℝ) : ℂ) * (2 / (z + (u : ℂ)) ^ 3)))
  have t2 := norm_add_le
    ((((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ) +
      (Complex.log (N : ℂ) - Complex.log (z + (N : ℂ)))) (1 / (2 * (z + (N : ℂ))))
  have t3 := norm_add_le
    (((harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ)
    (Complex.log (N : ℂ) - Complex.log (z + (N : ℂ)))
  linarith [hrem_bound N]

/-- **Sharp Real-Part Digamma Upper Bound**: for every `z : ℂ` with `1 / 2 ≤ z.re`,
    `(Complex.digamma z).re ≤ Real.log ‖z‖`! -/
theorem re_digamma_le_log_norm {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    (Complex.digamma z).re ≤ Real.log ‖z‖ := by
  have hz_pos : 0 < z.re := by linarith
  have hnorm_ge : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hz_pos hnorm_ge
  have hb := (Complex.re_le_norm _).trans (norm_digamma_sub_log_add_inv_two_le hz_pos)
  have hre_split : (Complex.digamma z - Complex.log z + 1 / (2 * z)).re =
      (Complex.digamma z).re - Real.log ‖z‖ + z.re / (2 * ‖z‖ ^ 2) := by
    simp only [add_re, sub_re, Complex.log_re]
    congr 1
    rw [show (1 : ℂ) / (2 * z) = ((1 / 2 : ℝ) : ℂ) * z⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul, Complex.inv_re, Complex.sq_norm]
    ring
  rw [hre_split] at hb
  have hneg : 1 / (4 * ‖z‖ * (‖z‖ + z.re)) - z.re / (2 * ‖z‖ ^ 2) ≤ 0 := by
    have hden : 0 < 4 * ‖z‖ ^ 2 * (‖z‖ + z.re) := by positivity
    rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- **Logarithmic Digamma Norm Bound**: for every `z : ℂ` with `1 / 2 ≤ z.re`,
    `‖Complex.digamma z‖ ≤ 4 + Real.log (1 + ‖z‖)`. -/
theorem norm_digamma_le_log {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ 4 + Real.log (1 + ‖z‖) := by
  have hz_pos : 0 < z.re := by linarith
  have hnorm_ge : 1 / 2 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hnorm_pos : 0 < ‖z‖ := by linarith
  have hb := norm_digamma_sub_log_add_inv_two_le hz_pos
  have hsplit : Complex.digamma z =
      (Complex.digamma z - Complex.log z + 1 / (2 * z)) + Complex.log z - 1 / (2 * z) := by ring
  rw [hsplit]
  have htri1 := norm_sub_le ((Complex.digamma z - Complex.log z + 1 / (2 * z)) + Complex.log z) (1 / (2 * z))
  have htri2 := norm_add_le (Complex.digamma z - Complex.log z + 1 / (2 * z)) (Complex.log z)
  have hinv : ‖1 / (2 * z)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_one (by positivity)]
    linarith
  have hrem : 1 / (4 * ‖z‖ * (‖z‖ + z.re)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlog : ‖Complex.log z‖ ≤ Real.log (1 + ‖z‖) + 5 / 2 := by
    have hre_abs : |Real.log ‖z‖| ≤ Real.log (1 + ‖z‖) + 7 / 10 := by
      rw [abs_le]
      constructor
      · have h1 : -Real.log 2 ≤ Real.log ‖z‖ := by
          rw [← Real.log_inv]
          exact Real.log_le_log (by norm_num) (by linarith)
        have h2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
        have h3 : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith)
        linarith
      · exact (Real.log_le_log hnorm_pos (by linarith : ‖z‖ ≤ 1 + ‖z‖)).trans (by linarith)
    have him_abs : |(Complex.log z).im| ≤ Real.pi / 2 := by
      rw [Complex.log_im]
      exact Complex.abs_arg_le_pi_div_two_iff.mpr (Or.inl hz_pos)
    have hpi : Real.pi / 2 ≤ 18 / 10 := by
      have : Real.pi < 3.15 := Real.pi_lt_d2
      linarith
    have hnorm_le : ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
      Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    rw [Complex.log_re] at hnorm_le
    linarith
  linarith

/-! ### GRH Poisson Zero-Density Bound (`α ∈ (1/2, 5/2]`, Clamped `G_α ≥ 0`, Rigor Fix #3) -/

/-- Exact positive Dirichlet series `-(ζ'/ζ)(σ) = ∑' n, Λ(n) / n^σ` for `σ > 1`. -/
def dirichletLogDeriv (σ : ℝ) : ℝ :=
  ∑' n : ℕ, Λ n / (n : ℝ) ^ σ

/-- **Rigor Fix #3**: Literally clamped `G_α = max 0 (2 * D_σ + 1 / (3 * σ^2) - log (628 / 100)) ≥ 0`
    matching `zero_count_constant(alpha)` in `verify_42p83_to_661.py`! -/
def clampedGAlpha (α : ℝ) : ℝ :=
  max 0 (2 * dirichletLogDeriv (1 / 2 + α) + 1 / (3 * (1 / 2 + α) ^ 2) - Real.log (628 / 100))

theorem clampedGAlpha_nonneg (α : ℝ) : 0 ≤ clampedGAlpha α :=
  le_max_left 0 _

section LSeriesLogDeriv
open scoped LSeries.notation

private lemma norm_logDeriv_LFunction_le_dirichletLogDeriv {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) {σ y : ℝ} (hσ : 1 < σ) :
    ‖deriv (DirichletCharacter.LFunction ψ) ((σ : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      dirichletLogDeriv σ := by
  set s : ℂ := (σ : ℂ) + (y : ℂ) * I
  have hs_re : 1 < s.re := by simp [s, hσ]
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs_re
  rw [← DirichletCharacter.LFunction_eq_LSeries ψ hs_re,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hs_re] at hL
  have heq : deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
      -LSeries (↗ψ * ↗Λ) s := by rw [hL, neg_div, neg_neg]
  rw [heq, norm_neg]
  have hsum_L := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs_re).norm
  have hsum_ζ : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ σ) := by
    have hZ := (ArithmeticFunction.LSeriesSummable_vonMangoldt (show (1 : ℝ) < (σ : ℂ).re by simp [hσ])).norm
    have hterm : (fun n : ℕ => ‖LSeries.term (↗Λ) (σ : ℂ) n‖) = fun n : ℕ => Λ n / (n : ℝ) ^ σ := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.ofReal_re]
    exact hterm ▸ hZ
  calc ‖LSeries (↗ψ * ↗Λ) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (↗ψ * ↗Λ) s n‖ := norm_tsum_le_tsum_norm hsum_L
    _ ≤ ∑' n : ℕ, Λ n / (n : ℝ) ^ σ := by
        refine Summable.tsum_le_tsum (fun n => ?_) hsum_L hsum_ζ
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · simp only [LSeries.term_of_ne_zero hn0, Pi.mul_apply, norm_div, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          have h1 : ‖ψ n‖ * Λ n ≤ 1 * Λ n :=
            mul_le_mul_of_nonneg_right (ψ.norm_le_one n) ArithmeticFunction.vonMangoldt_nonneg
          rw [one_mul] at h1
          exact div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)

/-- Helper: `dirichletLogDeriv σ ≤ dirichletLogDeriv (3 / 2)` for all `σ ≥ 3 / 2`. -/
private lemma dirichletLogDeriv_antitone {σ : ℝ} (hσ : 3 / 2 ≤ σ) :
    dirichletLogDeriv σ ≤ dirichletLogDeriv (3 / 2) := by
  have hsum_32 : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    have hZ := (ArithmeticFunction.LSeriesSummable_vonMangoldt (show (1 : ℝ) < (3 / 2 : ℂ).re by norm_num)).norm
    have hterm : (fun n : ℕ => ‖LSeries.term (↗Λ) (3 / 2 : ℂ) n‖) =
        fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ) := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; norm_num
    exact hterm ▸ hZ
  have hsum_σ : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ σ) := by
    have hZ := (ArithmeticFunction.LSeriesSummable_vonMangoldt (show (1 : ℝ) < (σ : ℂ).re by simp; linarith)).norm
    have hterm : (fun n : ℕ => ‖LSeries.term (↗Λ) (σ : ℂ) n‖) = fun n : ℕ => Λ n / (n : ℝ) ^ σ := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.ofReal_re]
    exact hterm ▸ hZ
  refine Summable.tsum_le_tsum (fun n => ?_) hsum_σ hsum_32
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hn1 hσ)

end LSeriesLogDeriv

private lemma norm_logDeriv_gammaFactor_re_ge_one {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s‖ ≤
      3 + (1 / 2) * Real.log (1 + (‖s‖ + 1) / 2) := by
  have hlogpi : ‖-(Real.log Real.pi : ℂ) / 2‖ ≤ 3 / 4 := by
    rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    have hpi : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
    have h4 : Real.log 4 ≤ 7 / 5 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num; linarith [Real.log_two_lt_d9]
    linarith
  have hstep : ∀ (w : ℂ), 1 ≤ w.re → ‖w‖ ≤ ‖s‖ + 1 →
      ‖deriv Gammaℝ w / Gammaℝ w‖ ≤ 3 + (1 / 2) * Real.log (1 + (‖s‖ + 1) / 2) := by
    intro w hw hw_norm
    rw [logDeriv_Gammaℝ_eq (by linarith)]
    have hw2_re : 1 / 2 ≤ (w / 2).re := by rw [div_ofNat_re]; linarith
    have hdig := norm_digamma_le_log hw2_re
    have htri := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma (w / 2))
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at htri
    have hlog_mono : Real.log (1 + ‖w / 2‖) ≤ Real.log (1 + (‖s‖ + 1) / 2) := by
      apply Real.log_le_log (by positivity)
      rw [norm_div, Complex.norm_ofNat]
      linarith
    linarith
  rcases ψ.even_or_odd with hψ | hψ
  · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext hψ.gammaFactor_def]
    exact hstep s hs (by linarith)
  · have hd : deriv (DirichletCharacter.gammaFactor ψ) s = deriv Gammaℝ (s + 1) := by
      rw [show DirichletCharacter.gammaFactor ψ = fun w => Gammaℝ (w + 1) from funext hψ.gammaFactor_def,
        deriv_comp_add_const]
    have hv : DirichletCharacter.gammaFactor ψ s = Gammaℝ (s + 1) := hψ.gammaFactor_def s
    rw [hd, hv]
    have htri : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa [norm_one] using norm_add_le s (1 : ℂ)
    exact hstep (s + 1) (by simp; linarith) htri

private lemma re_logDeriv_gammaFactor_le {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {σ y : ℝ} (hσ1 : 1 < σ) (hσ3 : σ ≤ 3) :
    (deriv (DirichletCharacter.gammaFactor ψ) ((σ : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.gammaFactor ψ ((σ : ℂ) + (y : ℂ) * I)).re ≤
      -(1 / 2) * Real.log (628 / 100) + (1 / 2) * Real.log (4 + |y|) := by
  have hpi : (628 / 100 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
  have hlog2pi : Real.log (628 / 100) ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) hpi
  have hstep : ∀ (κ : ℝ), 0 ≤ κ → κ ≤ 1 →
      (deriv Gammaℝ (((σ + κ : ℝ) : ℂ) + (y : ℂ) * I) /
        Gammaℝ (((σ + κ : ℝ) : ℂ) + (y : ℂ) * I)).re ≤
      -(1 / 2) * Real.log (628 / 100) + (1 / 2) * Real.log (4 + |y|) := by
    intro κ hκ0 hκ1
    set w : ℂ := ((σ + κ : ℝ) : ℂ) + (y : ℂ) * I
    have hw_re : 1 < w.re := by simp [w]; linarith
    rw [logDeriv_Gammaℝ_eq (by linarith), show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num]
    simp only [add_re, div_ofNat_re, neg_re, ofReal_re, Complex.re_ofReal_mul]
    have hw2_re : 1 / 2 ≤ (w / 2).re := by rw [div_ofNat_re]; linarith
    have hdig := re_digamma_le_log_norm hw2_re
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by linarith))
    have hlog_w2 : Real.log ‖w / 2‖ = Real.log ‖w‖ - Real.log 2 := by
      rw [norm_div, Complex.norm_ofNat, Real.log_div hw_norm_pos.ne' (by norm_num)]
    have hw_le : ‖w‖ ≤ 4 + |y| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im w
      have hre : w.re = σ + κ := by simp [w]
      have him : w.im = y := by simp [w]
      rw [hre, him, abs_of_pos (by linarith)] at h1
      linarith
    have hlog_w : Real.log ‖w‖ ≤ Real.log (4 + |y|) := Real.log_le_log hw_norm_pos hw_le
    have hlog_2pi_split : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
      Real.log_mul (by norm_num) Real.pi_pos.ne'
    linarith
  rcases ψ.even_or_odd with hψ | hψ
  · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext hψ.gammaFactor_def]
    simpa [add_zero] using hstep 0 le_rfl zero_le_one
  · have hd : deriv (DirichletCharacter.gammaFactor ψ) ((σ : ℂ) + (y : ℂ) * I) =
        deriv Gammaℝ ((((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      rw [show DirichletCharacter.gammaFactor ψ = fun w => Gammaℝ (w + 1) from funext hψ.gammaFactor_def,
        deriv_comp_add_const]
      congr 1; push_cast; ring
    have hv : DirichletCharacter.gammaFactor ψ ((σ : ℂ) + (y : ℂ) * I) =
        Gammaℝ ((((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      rw [hψ.gammaFactor_def]; congr 1; push_cast; ring
    rw [hd, hv]
    exact hstep 1 zero_le_one le_rfl

private lemma completedLFunction_neg_logDeriv_one_sub' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {w : ℂ} (hw : DirichletCharacter.completedLFunction ψ w ≠ 0) :
    -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) =
      (Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  set z : ℂ := 1 - w
  have h1z : 1 - z = w := by dsimp [z]; ring
  have hfe_fun : (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) =
      fun u : ℂ => ((f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) *
        DirichletCharacter.completedLFunction ψ⁻¹ u := by
    ext u; simpa [mul_assoc] using hprim.completedLFunction_one_sub u
  have hlhs_ld : logDeriv (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) z =
      -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) := by
    have hcomp := logDeriv_comp (f := DirichletCharacter.completedLFunction ψ)
      (g := fun u : ℂ => 1 - u) (x := z)
      (DirichletCharacter.differentiable_completedLFunction hψ (1 - z))
      ((differentiableAt_const 1).sub differentiableAt_id)
    have hd_sub : deriv (fun u : ℂ => (1 : ℂ) - u) z = -1 :=
      (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).congr_deriv (zero_sub 1)).deriv
    change logDeriv (DirichletCharacter.completedLFunction ψ ∘ fun u : ℂ => 1 - u) z = _
    rw [hcomp, hd_sub, h1z, logDeriv_apply]; ring
  have hrhs_ne : (((f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ) *
      DirichletCharacter.completedLFunction ψ⁻¹ z) ≠ 0 := by
    have hval := congrFun hfe_fun z; rwa [← h1z, hval] at hw
  have hp1_ne : (f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ ≠ 0 :=
    fun h0 => hrhs_ne (by rw [h0, zero_mul])
  have hp2_ne : DirichletCharacter.completedLFunction ψ⁻¹ z ≠ 0 :=
    fun h0 => hrhs_ne (by rw [h0, mul_zero])
  have hr_ne : DirichletCharacter.rootNumber ψ ≠ 0 := fun h0 => hp1_ne (by rw [h0, mul_zero])
  have hpow_ne : (f : ℂ) ^ (z - 1 / 2) ≠ 0 := fun h0 => hp1_ne (by rw [h0, zero_mul])
  have hd_pow : HasDerivAt (fun u : ℂ => (f : ℂ) ^ (u - 1 / 2))
      ((f : ℂ) ^ (z - 1 / 2) * (Real.log (f : ℝ) : ℂ)) z := by
    refine (((hasDerivAt_id z).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hf_ne)).congr_deriv ?_
    dsimp only [id]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg f)]; ring
  have hrhs_ld : logDeriv (fun u : ℂ => ((f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) *
      DirichletCharacter.completedLFunction ψ⁻¹ u) z =
      (Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.completedLFunction ψ⁻¹) z /
          DirichletCharacter.completedLFunction ψ⁻¹ z := by
    rw [logDeriv_fun_mul z hp1_ne hp2_ne (hd_pow.differentiableAt.mul_const _)
        (DirichletCharacter.differentiable_completedLFunction hψinv z),
      logDeriv_mul_const z _ hr_ne, logDeriv_apply, hd_pow.deriv,
      mul_div_cancel_left₀ _ hpow_ne, logDeriv_apply]
  rw [← hlhs_ld, hfe_fun, hrhs_ld]

private lemma completedLFunction_logDeriv_eq_right' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hL_ne : DirichletCharacter.LFunction ψ s ≠ 0) :
    deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
      deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s := by
  have hf1 : f ≠ 1 := by rintro rfl; exact hψ (Subsingleton.elim ψ 1)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg_ne : ∀ w : ℂ, 0 < w.re → DirichletCharacter.gammaFactor ψ w ≠ 0 := fun w hw => by
    rcases ψ.even_or_odd with h | h
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hw
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 s]
      fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w := by
    filter_upwards [hopen.mem_nhds hs] with w hw
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hf1)
    exact ((eq_div_iff (hg_ne w hw)).mp h1).symm
  have hd_g : DifferentiableAt ℂ (DirichletCharacter.gammaFactor ψ) s := by
    have hGR : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ Gammaℝ w := fun w hw => by
      have hw2 : 0 < (w / 2).re := by rw [div_ofNat_re]; linarith
      have hm : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := fun m h => by
        have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [show Gammaℝ = fun u => (Real.pi : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2) from funext Gammaℝ_def]
      exact (((differentiableAt_id.neg).div_const 2).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).mul
        ((Complex.differentiableAt_Gamma (w / 2) hm).comp w (differentiableAt_id.div_const 2))
    rcases ψ.even_or_odd with h | h
    · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext h.gammaFactor_def]
      exact hGR s hs
    · rw [show DirichletCharacter.gammaFactor ψ = fun u => Gammaℝ (u + 1) from funext h.gammaFactor_def]
      exact (hGR (s + 1) (by simp; linarith)).comp s (differentiableAt_id.add_const 1)
  change logDeriv (DirichletCharacter.completedLFunction ψ) s = _
  have hld : logDeriv (DirichletCharacter.completedLFunction ψ) s =
      logDeriv (fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s hL_ne (hg_ne s hs) (DirichletCharacter.differentiable_LFunction hψ s) hd_g,
    logDeriv_apply, logDeriv_apply]

private lemma completedLFunction_eq_zero_iff_crit' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) (s : ℂ) :
    DirichletCharacter.completedLFunction ψ s = 0 ↔
      s.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ s = 0 := by
  have hf1 : f ≠ 1 := by rintro rfl; exact hψ (Subsingleton.elim ψ 1)
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hg_ne : ∀ {χ : DirichletCharacter ℂ f} {w : ℂ}, 0 < w.re → DirichletCharacter.gammaFactor χ w ≠ 0 := by
    intro χ w hw
    rcases χ.even_or_odd with h | h
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hw
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  constructor
  · intro hc0
    by_cases hre : 0 < s.re
    · have hLz : DirichletCharacter.LFunction ψ s = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1), hc0, zero_div]
      have hlt1 : s.re < 1 := by
        by_contra hge; push Not at hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hge hLz
      exact ⟨hPrimLine f ψ hprim s hre hlt1 hLz, hLz⟩
    · push Not at hre
      have h1s : 1 ≤ (1 - s).re := by simp; linarith
      have hL_ne := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) h1s
      have hcomp_inv_ne : DirichletCharacter.completedLFunction ψ⁻¹ (1 - s) ≠ 0 := by
        intro hz
        have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (Or.inr hf1)
        rw [hz, zero_div] at this; exact hL_ne this
      have hfe := hprim.completedLFunction_one_sub (1 - s)
      rw [sub_sub_cancel, hc0] at hfe
      have hf_ne : (f : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl (NeZero.ne f)
      have hroot_ne : DirichletCharacter.rootNumber ψ ≠ 0 := by
        have hL2 := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (s := 2) (by norm_num)
        have hc2 : DirichletCharacter.completedLFunction ψ 2 ≠ 0 := by
          intro hz
          have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ 2 (Or.inr hf1)
          rw [hz, zero_div] at this; exact hL2 this
        have hfe2 := hprim.completedLFunction_one_sub (-1 : ℂ)
        rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe2
        intro hr0; rw [hr0, mul_zero, zero_mul] at hfe2; exact hc2 hfe2
      exact absurd hfe.symm (mul_ne_zero (mul_ne_zero hf_ne hroot_ne) hcomp_inv_ne)
  · rintro ⟨hhalf, hLz⟩
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1)
    rw [hLz] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right (hg_ne (by linarith))

private lemma analyticOrderNatAt_completedLFunction_eq' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) {ρ : ℂ} (hρ : 0 < ρ.re) :
    analyticOrderNatAt (DirichletCharacter.completedLFunction ψ) ρ =
      analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ := by
  have hf1 : f ≠ 1 := by rintro rfl; exact hψ (Subsingleton.elim ψ 1)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg_ne : ∀ w : ℂ, 0 < w.re → DirichletCharacter.gammaFactor ψ w ≠ 0 := fun w hw => by
    rcases ψ.even_or_odd with h | h
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hw
    · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 ρ]
      fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w := by
    filter_upwards [hopen.mem_nhds hρ] with w hw
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hf1)
    exact ((eq_div_iff (hg_ne w hw)).mp h1).symm
  have hanL : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) ρ :=
    (DirichletCharacter.differentiable_LFunction hψ).analyticAt ρ
  have hanG : AnalyticAt ℂ (DirichletCharacter.gammaFactor ψ) ρ := by
    have hdG : DifferentiableOn ℂ (DirichletCharacter.gammaFactor ψ) {w : ℂ | 0 < w.re} := by
      intro w hw
      have hGR : ∀ u : ℂ, 0 < u.re → DifferentiableAt ℂ Gammaℝ u := fun u hu => by
        have hu2 : 0 < (u / 2).re := by rw [div_ofNat_re]; linarith
        have hm : ∀ m : ℕ, u / 2 ≠ -(m : ℂ) := fun m h => by
          have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
        rw [show Gammaℝ = fun v => (Real.pi : ℂ) ^ (-v / 2) * Complex.Gamma (v / 2) from funext Gammaℝ_def]
        exact (((differentiableAt_id.neg).div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).mul
          ((Complex.differentiableAt_Gamma (u / 2) hm).comp u (differentiableAt_id.div_const 2))
      rcases ψ.even_or_odd with h | h
      · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext h.gammaFactor_def]
        exact (hGR w hw).differentiableWithinAt
      · rw [show DirichletCharacter.gammaFactor ψ = fun u => Gammaℝ (u + 1) from funext h.gammaFactor_def]
        exact ((hGR (w + 1) (by simp; linarith [Set.mem_ofPred.mp hw])).comp w (differentiableAt_id.add_const 1)).differentiableWithinAt
    exact (hdG.analyticOnNhd hopen) ρ hρ
  have hord := analyticOrderAt_mul hanL hanG
  have hordG : analyticOrderAt (DirichletCharacter.gammaFactor ψ) ρ = 0 :=
    hanG.analyticOrderAt_eq_zero.mpr (hg_ne ρ hρ)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev]
  change (analyticOrderAt (DirichletCharacter.LFunction ψ * DirichletCharacter.gammaFactor ψ) ρ).toNat = _
  rw [hord, hordG, add_zero]

private lemma LFunction_inv_eq_conj' {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction ψ⁻¹ s = starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ s)) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hg_diff : Differentiable ℂ (fun w : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w))) := by
    intro w
    have hd := (DirichletCharacter.differentiable_LFunction hψ (starRingEnd ℂ w)).hasDerivAt
    simpa [Function.comp_def] using (hd.conj_conj).differentiableAt
  have han1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ⁻¹) Set.univ :=
    (DirichletCharacter.differentiable_LFunction hψinv).differentiableOn.analyticOnNhd isOpen_univ
  have han2 : AnalyticOnNhd ℂ (fun w : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w))) Set.univ :=
    hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have heq_right : ∀ w : ℂ, 1 < w.re →
      DirichletCharacter.LFunction ψ⁻¹ w = starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w)) := by
    intro w hw
    have hw' : 1 < (starRingEnd ℂ w).re := by simpa using hw
    rw [DirichletCharacter.LFunction_eq_LSeries ψ⁻¹ hw, DirichletCharacter.LFunction_eq_LSeries ψ hw']
    unfold LSeries
    rw [Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, map_div₀]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hcpow : (starRingEnd ℂ) ((n : ℂ) ^ (starRingEnd ℂ w)) = (n : ℂ) ^ w := by
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          ← Complex.exp_conj, map_mul, Complex.conj_conj, ← Complex.ofReal_log hn_pos.le, Complex.conj_ofReal]
      rw [hcpow]
      congr 1
      by_cases hu : IsUnit (n : ZMod f)
      · have hnorm : ‖ψ (n : ZMod f)‖ = 1 := by
          have := ψ.norm_le_one (n : ZMod f)
          have hinv := (ψ⁻¹).norm_le_one (n : ZMod f)
          have hmul : ψ (n : ZMod f) * ψ⁻¹ (n : ZMod f) = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
          have hn1 : ‖ψ (n : ZMod f)‖ * ‖ψ⁻¹ (n : ZMod f)‖ = 1 := by
            rw [← norm_mul, hmul, norm_one]
          nlinarith [norm_nonneg (ψ (n : ZMod f)), norm_nonneg (ψ⁻¹ (n : ZMod f))]
        have hmul1 : ψ (n : ZMod f) * starRingEnd ℂ (ψ (n : ZMod f)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
        have hmul2 : ψ (n : ZMod f) * ψ⁻¹ (n : ZMod f) = 1 := by
          rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
        have hne : ψ (n : ZMod f) ≠ 0 := by intro h; rw [h, zero_mul] at hmul2; exact zero_ne_one hmul2
        exact mul_left_cancel₀ hne (hmul2.trans hmul1.symm)
      · rw [MulChar.map_nonunit ψ hu, MulChar.map_nonunit ψ⁻¹ hu, _root_.map_zero]
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ),
      DirichletCharacter.LFunction ψ⁻¹ w = starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w)) := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by simp
    exact ((eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hmem)).mono fun w hw => heq_right w hw).frequently
  exact han1.eqOn_of_preconnected_of_frequently_eq han2 isPreconnected_univ (Set.mem_univ (2 : ℂ)) hfreq (Set.mem_univ s)

private lemma deriv_LFunction_inv_eq_conj' {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) (s : ℂ) :
    deriv (DirichletCharacter.LFunction ψ⁻¹) s =
      starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ s)) := by
  have hd : HasDerivAt (fun w : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w)))
      (starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ s))) s := by
    simpa [Function.comp_def] using
      (DirichletCharacter.differentiable_LFunction hψ (starRingEnd ℂ s)).hasDerivAt.conj_conj
  have hfun : (fun w : ℂ => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ w))) =
      DirichletCharacter.LFunction ψ⁻¹ := funext fun w => (LFunction_inv_eq_conj' ψ hψ w).symm
  rw [hfun] at hd
  exact hd.deriv

private lemma log_one_add_le_sqrt' {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ≤ Real.sqrt u := by
  have hmono : MonotoneOn (fun x : ℝ => x - Real.log (1 + x ^ 2)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1 - 2 * x / (1 + x ^ 2))
      (convex_Ici 0) ?_ ?_ ?_
    · intro x _
      exact (continuousAt_id.sub ((Real.continuousAt_log (by dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]; positivity)).comp
        (continuousAt_const.add (continuousAt_id.pow 2)))).continuousWithinAt
    · intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
      exact ((hasDerivAt_id x).fun_sub (h1.log (by positivity))).hasDerivWithinAt
    · intro x _
      have hpos : 0 < 1 + x ^ 2 := by positivity
      rw [sub_nonneg, div_le_one hpos]
      nlinarith [sq_nonneg (x - 1)]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Real.sqrt_nonneg u)) (Real.sqrt_nonneg u)
  dsimp only at h
  rw [Real.sq_sqrt hu] at h
  norm_num at h
  linarith

private lemma grh_poisson_good_height
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hLine_ψ : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2)
    {β : ℝ} (hβ : 8 ≤ β) {M : ℕ} (hM : 4 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x η : ℝ), 1 / 2 - β ≤ x → x ≤ 1 / 2 + β → (η = T' ∨ η = -T') →
        DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (η : ℂ) * I) /
            DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I)‖ ≤
          Real.log (f : ℝ) + dirichletLogDeriv (3 / 2) + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  set D0 : ℝ := dirichletLogDeriv (3 / 2)
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
  obtain ⟨T', hT1, hT2, hTψ⟩ := exists_good_shift_height_LFunction ψ hψ hLine_ψ hM2
  refine ⟨T', hT1, hT2, fun x η hx1 hx2 hη => ?_⟩
  have hright_bound : ∀ (χ : DirichletCharacter ℂ f), χ ≠ 1 →
      ∀ (η' : ℝ), (η' = T' ∨ η' = -T') →
      (∀ u : ℝ, 1 / 2 ≤ u → u ≤ 3 / 2 →
        DirichletCharacter.LFunction χ ((u : ℂ) + (η' : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((u : ℂ) + (η' : ℂ) * I) /
          DirichletCharacter.LFunction χ ((u : ℂ) + (η' : ℂ) * I)‖ ≤
          3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2) →
      ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 1 / 2 + β →
        DirichletCharacter.completedLFunction χ ((u : ℂ) + (η' : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.completedLFunction χ) ((u : ℂ) + (η' : ℂ) * I) /
            DirichletCharacter.completedLFunction χ ((u : ℂ) + (η' : ℂ) * I)‖ ≤
          D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
    intro χ hχ η' hη' hχ_mid u hu1 hu2
    set s : ℂ := (u : ℂ) + (η' : ℂ) * I
    have hs_re : s.re = u := by
      simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
    have hs_im : s.im = η' := by
      simp only [s, add_im, ofReal_im, ofReal_re, mul_im, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
    have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have hL_ne_and_bd : DirichletCharacter.LFunction χ s ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
          D0 + 3000 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
      by_cases hu32 : u ≤ 3 / 2
      · obtain ⟨hne, hbd⟩ := hχ_mid u hu1 hu32
        refine ⟨hne, ?_⟩
        have h680 : Real.log (680 * ((M : ℝ) + 3)) ≤ 15 + (M : ℝ) + β := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hp : (680 : ℝ) ≤ Real.exp 10 := by
            have hpow : (680 : ℝ) ≤ (Real.exp 1) ^ (10 : ℕ) :=
              le_trans (by norm_num : (680 : ℝ) ≤ 2 ^ 10) (pow_le_pow_left₀ (by norm_num) h2e 10)
            rwa [← Real.exp_nat_mul, show (10 : ℕ) * (1 : ℝ) = 10 by norm_num] at hpow
          have hl680 : Real.log 680 ≤ 10 := (Real.log_le_iff_le_exp (by norm_num)).mpr hp
          rw [Real.log_mul (by norm_num) (by positivity)]
          have hlM : Real.log ((M : ℝ) + 3) ≤ (M : ℝ) + 2 := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < (M : ℝ) + 3 by positivity)]
          linarith [hl680, hlM, hβ]
        have hl680_nn : 0 ≤ Real.log (680 * ((M : ℝ) + 3)) :=
          Real.log_nonneg (by linarith [hM2])
        have hsq : (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 ≤
            (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hlogf_nn, hl680_nn]) (by linarith [h680]) 2
        linarith [hbd, hsq, hD0_nn]
      · push Not at hu32
        have hne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (s := s)
          (by linarith [hs_re, hu32])
        have hbd := (norm_logDeriv_LFunction_le_dirichletLogDeriv χ (by linarith [hu32] : 1 < u) (y := η')).trans
          (dirichletLogDeriv_antitone hu32.le)
        refine ⟨hne, ?_⟩
        have hnn : (0 : ℝ) ≤ 3000 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by positivity
        linarith [hbd, hnn]
    have hcomp_ne : DirichletCharacter.completedLFunction χ s ≠ 0 := by
      intro hc0
      have hf1 : f ≠ 1 := by rintro rfl; exact hχ (Subsingleton.elim χ 1)
      have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hf1)
      rw [hc0, zero_div] at h1
      exact hL_ne_and_bd.1 h1
    refine ⟨hcomp_ne, ?_⟩
    rw [completedLFunction_logDeriv_eq_right' χ hχ (by linarith [hs_re, hu1]) hL_ne_and_bd.1]
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
      (deriv (DirichletCharacter.gammaFactor χ) s / DirichletCharacter.gammaFactor χ s)
    have hη'_le : |η'| ≤ (M : ℝ) + 1 := by
      rcases hη' with rfl | rfl
      · rw [abs_of_pos (by linarith [hT1, hM2])]; exact hT2
      · rw [abs_neg, abs_of_pos (by linarith [hT1, hM2])]; exact hT2
    have hG_bd : ‖deriv (DirichletCharacter.gammaFactor χ) s / DirichletCharacter.gammaFactor χ s‖ ≤
        10 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
      have hG1 : ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 3 / 2 + β → |w.im| ≤ (M : ℝ) + 1 →
          ‖deriv Gammaℝ w / Gammaℝ w‖ ≤ 10 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
        intro w hw1 hw2 hwim
        rw [logDeriv_Gammaℝ_eq (by linarith [hw1])]
        have hdig := norm_digamma_le_of_quarter_le_re (z := w / 2)
          (by rw [div_ofNat_re]; linarith [hw1])
        have hw_norm : ‖w / 2 - 1‖ ≤ (3 / 2 + β + (M : ℝ) + 1) / 2 + 1 := by
          have h1 := norm_sub_le (w / 2) (1 : ℂ)
          rw [norm_one, norm_div, Complex.norm_ofNat] at h1
          have h2 := Complex.norm_le_abs_re_add_abs_im w
          rw [abs_of_pos (by linarith [hw1])] at h2
          linarith [h1, h2, hw2, hwim]
        have hlogpi : ‖-(Real.log Real.pi : ℂ) / 2‖ ≤ 1 := by
          rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat,
            Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
          have h1 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
          have h2 : Real.log 4 ≤ 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
            norm_num; linarith [Real.log_two_lt_d9]
          linarith [h1, h2]
        have ht := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma (w / 2))
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at ht
        have hsum_ge : 1 ≤ Real.log (f : ℝ) + 15 + (M : ℝ) + β := by linarith [hlogf_nn, hM2, hβ]
        have hlin_bd : ‖-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (w / 2)‖ ≤
            10 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) := by
          linarith [ht, hdig, hw_norm, hlogpi, hlogf_nn, hM2, hβ]
        have hsq_ge : Real.log (f : ℝ) + 15 + (M : ℝ) + β ≤
            (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 := by
          nlinarith [hsum_ge]
        linarith [hlin_bd, hsq_ge]
      rcases χ.even_or_odd with h | h
      · rw [show DirichletCharacter.gammaFactor χ = Gammaℝ from funext h.gammaFactor_def]
        exact hG1 s (by linarith [hs_re, hu1]) (by linarith [hs_re, hu2]) (by rw [hs_im]; exact hη'_le)
      · have hd : deriv (DirichletCharacter.gammaFactor χ) s = deriv Gammaℝ (s + 1) := by
          rw [show DirichletCharacter.gammaFactor χ = fun w => Gammaℝ (w + 1) from funext h.gammaFactor_def,
            deriv_comp_add_const]
        rw [hd, h.gammaFactor_def]
        have hs1_re : (s + 1).re = u + 1 := by simp only [add_re, hs_re, one_re]
        have hs1_im : (s + 1).im = η' := by simp only [add_im, hs_im, one_im, add_zero]
        exact hG1 (s + 1) (by linarith [hs1_re, hu1]) (by linarith [hs1_re, hu2]) (by rw [hs1_im]; exact hη'_le)
    linarith [htri, hL_ne_and_bd.2, hG_bd]
  have hmid_ψ : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 3 / 2 →
      DirichletCharacter.LFunction ψ ((u : ℂ) + (η : ℂ) * I) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction ψ) ((u : ℂ) + (η : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((u : ℂ) + (η : ℂ) * I)‖ ≤
        3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := fun u hu1 hu2 =>
    hTψ u η (by linarith [hu1]) hu2 hη
  have hmid_inv : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 3 / 2 →
      DirichletCharacter.LFunction ψ⁻¹ ((u : ℂ) + ((-η : ℝ) : ℂ) * I) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction ψ⁻¹) ((u : ℂ) + ((-η : ℝ) : ℂ) * I) /
        DirichletCharacter.LFunction ψ⁻¹ ((u : ℂ) + ((-η : ℝ) : ℂ) * I)‖ ≤
        3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    intro u hu1 hu2
    have hstar : starRingEnd ℂ ((u : ℂ) + ((-η : ℝ) : ℂ) * I) = (u : ℂ) + (η : ℂ) * I := by
      apply Complex.ext <;> simp
    obtain ⟨hne, hbd⟩ := hTψ u η (by linarith [hu1]) hu2 hη
    rw [LFunction_inv_eq_conj' ψ hψ, deriv_LFunction_inv_eq_conj' ψ hψ, hstar]
    refine ⟨by simpa using hne, ?_⟩
    rw [← map_div₀, Complex.norm_conj]
    exact hbd
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  by_cases hx_half : 1 / 2 ≤ x
  · obtain ⟨hne, hbd⟩ := hright_bound ψ hψ η hη hmid_ψ x hx_half hx2
    exact ⟨hne, by linarith [hbd, hlogf_nn]⟩
  · push Not at hx_half
    have h1x_lo : 1 / 2 ≤ 1 - x := by linarith [hx_half]
    have h1x_hi : 1 - x ≤ 1 / 2 + β := by linarith [hx1]
    have hη_neg : (-η = T' ∨ -η = -T') := by
      rcases hη with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg T')
    have hinv_res := hright_bound ψ⁻¹ hψinv (-η) hη_neg hmid_inv (1 - x) h1x_lo h1x_hi
    have h1eq : (1 : ℂ) - ((x : ℂ) + (η : ℂ) * I) = ((1 - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hcomp_ne : DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I) ≠ 0 := by
      intro hc0
      have hfe := hprim.completedLFunction_one_sub (1 - ((x : ℂ) + (η : ℂ) * I))
      rw [sub_sub_cancel, hc0, h1eq] at hfe
      have hf_ne : (f : ℂ) ^ ((((1 - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I) - 1 / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl (NeZero.ne f)
      have hroot_ne : DirichletCharacter.rootNumber ψ ≠ 0 := by
        have hL2 := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (s := 2) (by norm_num)
        have hf1 : f ≠ 1 := by rintro rfl; exact hψ (Subsingleton.elim ψ 1)
        have hc2 : DirichletCharacter.completedLFunction ψ 2 ≠ 0 := by
          intro hz; have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ 2 (Or.inr hf1)
          rw [hz, zero_div] at this; exact hL2 this
        have hfe2 := hprim.completedLFunction_one_sub (-1 : ℂ)
        rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe2
        intro hr0; rw [hr0, mul_zero, zero_mul] at hfe2; exact hc2 hfe2
      exact absurd hfe.symm (mul_ne_zero (mul_ne_zero hf_ne hroot_ne) hinv_res.1)
    refine ⟨hcomp_ne, ?_⟩
    rw [← norm_neg, completedLFunction_neg_logDeriv_one_sub' ψ hprim hψ hcomp_ne, h1eq]
    have htri := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (((1 - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ (((1 - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I))
    rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn] at htri
    linarith [htri, hinv_res.2]

private lemma grh_poisson_vertical_integrals {A : ℝ} (hA_pos : 0 < A) (y : ℝ) :
    (∀ T' : ℝ, 0 ≤ T' → ∫ t in (-T')..T', (1 : ℝ) / (A ^ 2 + (t - y) ^ 2) ≤ Real.pi / A) ∧
    (∀ T' : ℝ, |y| ≤ T' → ∫ t in (-T')..T', Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2) ≤ 8 / Real.sqrt A) := by
  refine ⟨?_, ?_⟩
  · intro T' _
    have hd : ∀ t ∈ Set.uIcc (-T') T',
        HasDerivAt (fun u : ℝ => Real.arctan ((u - y) / A) / A) ((1 : ℝ) / (A ^ 2 + (t - y) ^ 2)) t := by
      intro t _
      have hlin : HasDerivAt (fun u : ℝ => (u - y) / A) (1 / A) t := by
        simpa using ((hasDerivAt_id t).sub_const y).div_const A
      refine ((hlin.arctan).div_const A).congr_deriv ?_
      field_simp [hA_pos.ne']
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (A ^ 2 + (t - y) ^ 2)) (Set.uIcc (-T') T') := by
      refine continuousOn_const.div (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).pow 2)) ?_
      intro t _; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hA_pos) (sq_nonneg (t - y))).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    have h1 := (Real.arctan_lt_pi_div_two ((T' - y) / A)).le
    have h2 := (Real.neg_pi_div_two_lt_arctan ((-T' - y) / A)).le
    have hsub : Real.arctan ((T' - y) / A) - Real.arctan ((-T' - y) / A) ≤ Real.pi := by linarith
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hsub hA_pos.le
  · intro T' hT'y
    have hyl : -T' ≤ y := by linarith [neg_abs_le y]
    have hyr : y ≤ T' := (le_abs_self y).trans hT'y
    have hpw : ∀ v : ℝ, 0 ≤ v →
        Real.sqrt v / (A ^ 2 + v ^ 2) ≤ 2 / ((A + v) * Real.sqrt (A + v)) := by
      intro v hv
      have hAv_pos : 0 < A + v := by linarith
      have hden_pos : 0 < (A + v) * Real.sqrt (A + v) := mul_pos hAv_pos (Real.sqrt_pos.mpr hAv_pos)
      rw [div_le_div_iff₀ (by positivity) hden_pos,
        ← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hden_pos.le) (by positivity)]
      rw [mul_pow, Real.sq_sqrt hv, mul_pow, Real.sq_sqrt hAv_pos.le]
      nlinarith [sq_nonneg (2 * A ^ 2 - A * v), sq_nonneg (A - v), sq_nonneg v]
    have hc_l : ContinuousOn (fun t : ℝ => Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)) (Set.uIcc (-T') y) :=
      ((Real.continuous_sqrt.comp (continuous_abs.comp (continuous_id.sub continuous_const))).div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        fun _ => by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]; positivity).continuousOn
    have hc_r : ContinuousOn (fun t : ℝ => Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)) (Set.uIcc y T') :=
      ((Real.continuous_sqrt.comp (continuous_abs.comp (continuous_id.sub continuous_const))).div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        fun _ => by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]; positivity).continuousOn
    rw [← intervalIntegral.integral_add_adjacent_intervals hc_l.intervalIntegrable hc_r.intervalIntegrable]
    have hR_le : ∫ t in y..T', Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2) ≤ 4 / Real.sqrt A := by
      have hd : ∀ t ∈ Set.uIcc y T',
          HasDerivAt (fun u : ℝ => -(4 / Real.sqrt (A + u - y)))
            (2 / ((A + (t - y)) * Real.sqrt (A + (t - y)))) t := fun t ht => by
        rw [Set.uIcc_of_le hyr] at ht
        have hpos : 0 < A + t - y := by linarith [ht.1]
        have hlin : HasDerivAt (fun u : ℝ => A + u - y) 1 t := by
          simpa using ((hasDerivAt_const t A).add (hasDerivAt_id t)).sub_const y
        have hsq := hlin.sqrt hpos.ne'
        have hd1 := ((hasDerivAt_const t (4 : ℝ)).fun_div hsq (Real.sqrt_pos.mpr hpos).ne').neg
        refine hd1.congr_deriv ?_
        have hsq2 : Real.sqrt (A + t - y) ^ 2 = A + t - y := Real.sq_sqrt hpos.le
        have hrew : A + (t - y) = A + t - y := by ring
        rw [hrew]
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
        rw [hsq2]; ring
      have hcr : ContinuousOn (fun t : ℝ => 2 / ((A + (t - y)) * Real.sqrt (A + (t - y)))) (Set.uIcc y T') := by
        rw [Set.uIcc_of_le hyr]; intro t ht
        have hpos : 0 < A + (t - y) := by linarith [ht.1]
        exact (continuousAt_const.div ((continuousAt_const.add (continuousAt_id.sub continuousAt_const)).mul
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_id.sub continuousAt_const))))
          (mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne')).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hyr (hc_r.intervalIntegrable (μ := volume))
        (hcr.intervalIntegrable (μ := volume))
        fun t ht => by
          rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - y)]
          exact hpw (t - y) (by linarith [ht.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcr.intervalIntegrable] at hmono
      have hnn : 0 ≤ 4 / Real.sqrt (A + T' - y) := by positivity
      rw [add_sub_cancel_right] at hmono
      linarith
    have hL_le : ∫ t in (-T')..y, Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2) ≤ 4 / Real.sqrt A := by
      have hd : ∀ t ∈ Set.uIcc (-T') y,
          HasDerivAt (fun u : ℝ => 4 / Real.sqrt (A + y - u))
            (2 / ((A + (y - t)) * Real.sqrt (A + (y - t)))) t := fun t ht => by
        rw [Set.uIcc_of_le hyl] at ht
        have hpos : 0 < A + y - t := by linarith [ht.2]
        have hlin : HasDerivAt (fun u : ℝ => A + y - u) (-1) t := by
          simpa using (hasDerivAt_const t (A + y)).fun_sub (hasDerivAt_id t)
        have hsq := hlin.sqrt hpos.ne'
        have hd1 := (hasDerivAt_const t (4 : ℝ)).fun_div hsq (Real.sqrt_pos.mpr hpos).ne'
        refine hd1.congr_deriv ?_
        have hsq2 : Real.sqrt (A + y - t) ^ 2 = A + y - t := Real.sq_sqrt hpos.le
        have hrew : A + (y - t) = A + y - t := by ring
        rw [hrew]
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
        rw [hsq2]; ring
      have hcl : ContinuousOn (fun t : ℝ => 2 / ((A + (y - t)) * Real.sqrt (A + (y - t)))) (Set.uIcc (-T') y) := by
        rw [Set.uIcc_of_le hyl]; intro t ht
        have hpos : 0 < A + (y - t) := by linarith [ht.2]
        exact (continuousAt_const.div ((continuousAt_const.add (continuousAt_const.sub continuousAt_id)).mul
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_const.sub continuousAt_id))))
          (mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne')).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hyl (hc_l.intervalIntegrable (μ := volume))
        (hcl.intervalIntegrable (μ := volume))
        fun t ht => by
          have habs : |t - y| = y - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
          have hsq : (t - y) ^ 2 = (y - t) ^ 2 := by ring
          rw [habs, hsq]
          exact hpw (y - t) (by linarith [ht.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcl.intervalIntegrable] at hmono
      have hnn : 0 ≤ 4 / Real.sqrt (A + y - (-T')) := by positivity
      rw [add_sub_cancel_right] at hmono
      linarith
    calc (∫ x in (-T')..y, Real.sqrt |x - y| / (A ^ 2 + (x - y) ^ 2)) +
          (∫ x in y..T', Real.sqrt |x - y| / (A ^ 2 + (x - y) ^ 2))
        ≤ 4 / Real.sqrt A + 4 / Real.sqrt A := add_le_add hL_le hR_le
      _ = 8 / Real.sqrt A := by ring

private lemma grh_poisson_rect_residue
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (y : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0)
    {β : ℝ} (hβ : 8 ≤ β) {M : ℕ} {T' : ℝ}
    (hTM1 : (M : ℝ) ≤ T') (hTM2 : T' ≤ (M : ℝ) + 1)
    (hT'_y : |y| + α + 2 ≤ T')
    (hS_M : ∀ ρ ∈ S, |ρ.im| < (M : ℝ))
    (hTM_hor_ne : ∀ (x η : ℝ), 1 / 2 - β ≤ x → x ≤ 1 / 2 + β → (η = T' ∨ η = -T') →
      DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I) ≠ 0) :
    let σ : ℝ := 1 / 2 + α
    let s0 : ℂ := (σ : ℂ) + (y : ℂ) * I
    let w0 : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (y : ℂ) * I
    let c0 : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
    let ε : ℝ := 1 / β ^ 3
    let K : ℂ → ℂ := fun w => 1 / (s0 - w) - 1 / (w0 - w)
    let E : ℂ → ℂ := fun w => Complex.exp ((ε : ℂ) * (w - c0) ^ 2)
    let F : ℂ → ℂ := fun w =>
      (deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) *
        K w * E w
    let mainRHS : ℝ :=
      Real.log (f : ℝ) +
        (deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0).re +
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0)).re
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) ≤
      mainRHS * Real.exp (ε * α ^ 2) + ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F‖ / (2 * Real.pi) := by
  classical
  intro σ s0 w0 c0 ε K E F mainRHS
  have hα_pos : 0 < α := by linarith
  have hT'_pos : 0 < T' := by linarith [abs_nonneg y]
  have hs0_ne : DirichletCharacter.completedLFunction ψ s0 ≠ 0 := by
    intro hc0
    have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s0).mp hc0).1
    simp [s0, σ] at this; linarith
  have hw0_ne : DirichletCharacter.completedLFunction ψ w0 ≠ 0 := by
    intro hc0
    have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine w0).mp hc0).1
    simp [w0] at this; linarith
  have hK_eq : ∀ w : ℂ, w ≠ s0 → w ≠ w0 → K w = -(2 * (α : ℂ)) / ((s0 - w) * (w0 - w)) := by
    intro w hs hw
    have h1 : s0 - w ≠ 0 := sub_ne_zero.mpr hs.symm
    have h2 : w0 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    dsimp [K]; field_simp [h1, h2]; dsimp [s0, w0, σ]; push_cast; ring
  have hK_crit : ∀ γ : ℝ, K ((1 / 2 : ℂ) + (γ : ℂ) * I) = ((2 * α / (α ^ 2 + (γ - y) ^ 2) : ℝ) : ℂ) := by
    intro γ
    set w : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
    have hs : w ≠ s0 := fun h => by have := congrArg Complex.re h; simp [w, s0, σ] at this; linarith
    have hw : w ≠ w0 := fun h => by have := congrArg Complex.re h; simp [w, w0] at this; linarith
    rw [hK_eq w hs hw]
    have hden : (s0 - w) * (w0 - w) = -(((α ^ 2 + (γ - y) ^ 2 : ℝ) : ℂ)) := by
      dsimp [s0, w0, w, σ]; apply Complex.ext <;> simp [sq] <;> ring
    rw [hden, neg_div_neg_eq]; push_cast; rfl
  have hE_diff : Differentiable ℂ E :=
    Complex.differentiable_exp.comp ((differentiable_id.sub_const c0).pow 2 |>.const_mul (ε : ℂ))
  have hE_s0 : E s0 = ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) := by
    dsimp [E, s0, c0, σ]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hE_w0 : E w0 = ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) := by
    dsimp [E, w0, c0]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hE_crit : ∀ γ : ℝ, E ((1 / 2 : ℂ) + (γ : ℂ) * I) = ((Real.exp (-ε * (γ - y) ^ 2) : ℝ) : ℂ) := by
    intro γ; dsimp [E, c0]; rw [Complex.ofReal_exp]; congr 1; apply Complex.ext <;> simp [sq]
  let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := fun n ρ hb hz =>
    Finset.mem_filter.mpr ⟨((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hz⟩, hb⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => 1 / 2 - β < ρ.re ∧ ρ.re < 1 / 2 + β ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0)
  have hS_zeros_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (1 / 2 - β < ρ.re ∧ ρ.re < 1 / 2 + β ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨_, _, him1, him2, hc0⟩
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp hc0 with ⟨hhalf, hLz⟩
    have hfl : Int.floor ρ.im ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
      rw [Finset.mem_Icc]
      constructor
      · by_contra hlt; push Not at hlt
        have hle : Int.floor ρ.im + 1 ≤ -(M : ℤ) - 1 := by omega
        have hreal : (Int.floor ρ.im : ℝ) + 1 ≤ -(M : ℝ) - 1 := by exact_mod_cast hle
        linarith [Int.lt_floor_add_one ρ.im]
      · by_contra hgt; push Not at hgt
        have hge : (M : ℤ) + 1 ≤ Int.floor ρ.im := by omega
        have hreal : (M : ℝ) + 1 ≤ (Int.floor ρ.im : ℝ) := by exact_mod_cast hge
        linarith [Int.floor_le ρ.im]
    have hcb : ρ ∈ closedBall ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) := by
      rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, im_ofNat, mul_im, zero_add]
      rw [hhalf]
      have h1 : (Int.floor ρ.im : ℝ) ≤ ρ.im := Int.floor_le ρ.im
      have h2 : ρ.im < (Int.floor ρ.im : ℝ) + 1 := Int.lt_floor_add_one ρ.im
      nlinarith [sq_nonneg (ρ.im - ((Int.floor ρ.im : ℝ) + 1 / 2))]
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, hfl, hZ_strip_mem (Int.floor ρ.im) ρ hcb hLz⟩
  have hS_sub : S ⊆ S_zeros := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hhalf, hLz⟩
    have him := abs_lt.mp (lt_of_lt_of_le (hS_M ρ hρ) hTM1)
    have hc0 := (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mpr ⟨hhalf, hLz⟩
    exact (hS_zeros_iff ρ).mpr ⟨by linarith, by linarith, him.1, him.2, hc0⟩
  have hs0_not_Z : s0 ∉ S_zeros := fun h => hs0_ne ((hS_zeros_iff s0).mp h).2.2.2.2
  have hw0_not_Z : w0 ∉ S_zeros := fun h => hw0_ne ((hS_zeros_iff w0).mp h).2.2.2.2
  have hs0_ne_w0 : s0 ≠ w0 := fun h => by
    have := congrArg Complex.re h; simp [s0, w0, σ] at this; linarith
  let P_poles : Finset ℂ := insert s0 (insert w0 S_zeros)
  let res : ℂ → ℂ := fun p =>
    if p = s0 then
      -(deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0) * E s0
    else if p = w0 then
      (deriv (DirichletCharacter.completedLFunction ψ) w0 / DirichletCharacter.completedLFunction ψ w0) * E w0
    else
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * K p * E p
  have hP_in : ∀ p ∈ P_poles, 1 / 2 - β < p.re ∧ p.re < 1 / 2 + β ∧ -T' < p.im ∧ p.im < T' := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · simp [s0, σ]; exact ⟨by linarith, by linarith, by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    · rcases Finset.mem_insert.mp hp' with rfl | hpZ
      · simp [w0]; exact ⟨by linarith, by linarith, by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      · have hz := (hS_zeros_iff p).mp hpZ
        exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩
  have hF_diff : DifferentiableOn ℂ F ((Set.Icc (1 / 2 - β) (1 / 2 + β) ×ℂ Set.Icc (-T') T') \ (P_poles : Set ℂ)) := by
    rintro w ⟨hwR, hwP⟩
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hwR
    rcases hwR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hw_ne_s0 : w ≠ s0 := fun h => hwP (h ▸ Finset.mem_coe.mpr (Finset.mem_insert_self s0 _))
    have hw_ne_w0 : w ≠ w0 := fun h => hwP (h ▸ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self w0 _)))
    have hw_ne_zero : DirichletCharacter.completedLFunction ψ w ≠ 0 := by
      intro hc0
      rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine w).mp hc0 with ⟨hhalf, _⟩
      rcases eq_or_lt_of_le hy1 with hyeq | hylt1
      · have hw_eq : w = (w.re : ℂ) + ((-T' : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [hyeq]
        exact hTM_hor_ne w.re (-T') hx1 hx2 (Or.inr rfl) (hw_eq ▸ hc0)
      · rcases eq_or_lt_of_le hy2 with hyeq | hylt2
        · have hw_eq : w = (w.re : ℂ) + (T' : ℂ) * I := by apply Complex.ext <;> simp [hyeq]
          exact hTM_hor_ne w.re T' hx1 hx2 (Or.inl rfl) (hw_eq ▸ hc0)
        · exact hwP (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((hS_zeros_iff w).mpr ⟨by linarith, by linarith, hylt1, hylt2, hc0⟩))))
    have hd_L : DifferentiableAt ℂ (fun u => deriv (DirichletCharacter.completedLFunction ψ) u /
        DirichletCharacter.completedLFunction ψ u) w :=
      (((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt w).deriv.differentiableAt).fun_div
        (DirichletCharacter.differentiable_completedLFunction hψ w) hw_ne_zero
    have hd_K : DifferentiableAt ℂ K w :=
      ((differentiableAt_const _).fun_div ((differentiableAt_const _).sub differentiableAt_id)
        (sub_ne_zero.mpr hw_ne_s0.symm)).sub
      ((differentiableAt_const _).fun_div ((differentiableAt_const _).sub differentiableAt_id)
        (sub_ne_zero.mpr hw_ne_w0.symm))
    exact ((hd_L.mul hd_K).mul (hE_diff w)).differentiableWithinAt
  have hP_res : ∀ p ∈ P_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p, F w = res p / (w - p) + g w := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · let h1 : ℂ → ℂ := fun w =>
        -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) * E w
      let h2 : ℂ → ℂ := fun w =>
        -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) *
          (1 / (w0 - w)) * E w
      have han_ld : AnalyticAt ℂ (fun w => deriv (DirichletCharacter.completedLFunction ψ) w /
          DirichletCharacter.completedLFunction ψ w) s0 :=
        ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt s0).deriv.div
          ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt s0) hs0_ne
      have han_h1 : AnalyticAt ℂ h1 s0 := (han_ld.neg).mul (hE_diff.analyticAt s0)
      have han_h2 : AnalyticAt ℂ h2 s0 :=
        ((han_ld.neg).mul (analyticAt_const.div (analyticAt_const.sub analyticAt_id)
          (sub_ne_zero.mpr hs0_ne_w0.symm))).mul (hE_diff.analyticAt s0)
      have hdslope : AnalyticAt ℂ (dslope h1 s0) s0 := han_h1.dslope s0
      refine ⟨fun w => dslope h1 s0 w + h2 w, hdslope.add han_h2, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ s0)
      have hsub_ne : w - s0 ≠ 0 := sub_ne_zero.mpr hw
      have hds : h1 w = h1 s0 + (w - s0) * dslope h1 s0 w := by
        rw [dslope_of_ne h1 hw, slope_def_field, mul_div_cancel₀ _ hsub_ne]; ring
      have hres_s0 : res s0 = h1 s0 := by simp only [res, ↓reduceIte, h1]
      have hF_split : F w = h1 w / (w - s0) + h2 w := by
        dsimp [F, K, h1, h2]
        rw [show s0 - w = -(w - s0) by ring, div_neg]
        ring
      rw [hF_split, hds, hres_s0, add_div, mul_div_cancel_left₀ _ hsub_ne]
      ring
    · rcases Finset.mem_insert.mp hp' with rfl | hpZ
      · let h1 : ℂ → ℂ := fun w =>
          (deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) * E w
        let h2 : ℂ → ℂ := fun w =>
          (deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) *
            (1 / (s0 - w)) * E w
        have han_ld : AnalyticAt ℂ (fun w => deriv (DirichletCharacter.completedLFunction ψ) w /
            DirichletCharacter.completedLFunction ψ w) w0 :=
          ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt w0).deriv.div
            ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt w0) hw0_ne
        have han_h1 : AnalyticAt ℂ h1 w0 := han_ld.mul (hE_diff.analyticAt w0)
        have han_h2 : AnalyticAt ℂ h2 w0 :=
          (han_ld.mul (analyticAt_const.div (analyticAt_const.sub analyticAt_id)
            (sub_ne_zero.mpr hs0_ne_w0))).mul (hE_diff.analyticAt w0)
        have hdslope : AnalyticAt ℂ (dslope h1 w0) w0 := han_h1.dslope w0
        refine ⟨fun w => dslope h1 w0 w + h2 w, hdslope.add han_h2, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ w0)
        have hsub_ne : w - w0 ≠ 0 := sub_ne_zero.mpr hw
        have hds : h1 w = h1 w0 + (w - w0) * dslope h1 w0 w := by
          rw [dslope_of_ne h1 hw, slope_def_field, mul_div_cancel₀ _ hsub_ne]; ring
        have hres_w0 : res w0 = h1 w0 := by simp only [res, hs0_ne_w0.symm, ↓reduceIte, h1]
        have hF_split : F w = h1 w / (w - w0) + h2 w := by
          dsimp [F, K, h1, h2]
          rw [show w0 - w = -(w - w0) by ring, div_neg]
          ring
        rw [hF_split, hds, hres_w0, add_div, mul_div_cancel_left₀ _ hsub_ne]
        ring
      · have hp_ne_s0 : p ≠ s0 := fun h => hs0_not_Z (h ▸ hpZ)
        have hp_ne_w0 : p ≠ w0 := fun h => hw0_not_Z (h ▸ hpZ)
        have hpc0 : DirichletCharacter.completedLFunction ψ p = 0 := ((hS_zeros_iff p).mp hpZ).2.2.2.2
        have hp_half : p.re = 1 / 2 := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine p).mp hpc0).1
        have hnot_zero : ¬ (∀ᶠ w in 𝓝 p, DirichletCharacter.completedLFunction ψ w = 0) := by
          intro hev
          have han := (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
          have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ p) hev
          exact hs0_ne (hall (Set.mem_univ s0))
        obtain ⟨h_ld, hh_an, hh_ev⟩ := logDeriv_eq_order_div_add_analytic
          (DirichletCharacter.completedLFunction ψ) p
          ((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt p) hnot_zero
        have han_KE : AnalyticAt ℂ (fun w => K w * E w) p :=
          (((analyticAt_const.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hp_ne_s0.symm)).sub
            (analyticAt_const.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hp_ne_w0.symm)))).mul
            (hE_diff.analyticAt p)
        obtain ⟨g, hg_an, hg_ev⟩ := pos_mul_eq_residue_div_add_analytic hh_an han_KE (hh_ev.mono fun _ h => h.2)
        refine ⟨g, hg_an, ?_⟩
        filter_upwards [hg_ev] with w hw
        have hres_p : res p = ((analyticOrderNatAt (DirichletCharacter.completedLFunction ψ) p : ℂ) * (K p * E p)) := by
          simp only [res, hp_ne_s0, hp_ne_w0, ↓reduceIte]
          rw [analyticOrderNatAt_completedLFunction_eq' ψ hψ (by linarith)]
          ring
        rw [hres_p]
        simpa [F, mul_assoc] using hw
  have hrect := residue_rectangle_simple_poles F (1 / 2 - β) (1 / 2 + β) (-T') T' P_poles res
    (by linarith) (by linarith) hP_in hF_diff hP_res
  have hsum_res : ∑ p ∈ P_poles, res p =
      -( (Real.log (f : ℝ) : ℂ) +
         deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0 +
         deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
           DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0) ) * ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) +
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) * K ρ * E ρ := by
    have hs0_not : s0 ∉ insert w0 S_zeros := by
      rw [Finset.mem_insert]; push Not; exact ⟨hs0_ne_w0, hs0_not_Z⟩
    rw [Finset.sum_insert hs0_not, Finset.sum_insert hw0_not_Z]
    have hrs : res s0 = -(deriv (DirichletCharacter.completedLFunction ψ) s0 /
        DirichletCharacter.completedLFunction ψ s0) * ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) := by
      simp only [res, ↓reduceIte, hE_s0]
    have hrw : res w0 = -((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0)) * ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) := by
      simp only [res, hs0_ne_w0.symm, ↓reduceIte, hE_w0]
      have hfe := completedLFunction_neg_logDeriv_one_sub' ψ hprim hψ hw0_ne
      linear_combination -hfe * ((Real.exp (ε * α ^ 2) : ℝ) : ℂ)
    have hrZ : ∑ ρ ∈ S_zeros, res ρ =
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) * K ρ * E ρ := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have h1 : ρ ≠ s0 := fun h => hs0_not_Z (h ▸ hρ)
      have h2 : ρ ≠ w0 := fun h => hw0_not_Z (h ▸ hρ)
      simp only [res, h1, h2, ↓reduceIte]
    rw [hrs, hrw, hrZ]
    ring
  have hre_zeros : ∀ ρ ∈ S_zeros,
      ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) * K ρ * E ρ).re =
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) := by
    intro ρ hρ
    have hhalf : ρ.re = 1 / 2 :=
      ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp ((hS_zeros_iff ρ).mp hρ).2.2.2.2).1
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * I := by apply Complex.ext <;> simp [hhalf]
    have hK_ρ : K ρ = ((2 * α / (α ^ 2 + (ρ.im - y) ^ 2) : ℝ) : ℂ) := by
      conv_lhs => rw [hρ_eq]
      exact hK_crit ρ.im
    have hE_ρ : E ρ = ((Real.exp (-ε * (ρ.im - y) ^ 2) : ℝ) : ℂ) := by
      conv_lhs => rw [hρ_eq]
      exact hE_crit ρ.im
    rw [hK_ρ, hE_ρ]
    simp only [mul_re, natCast_re, natCast_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have hsum_re :
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
          (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) ≤
        mainRHS * Real.exp (ε * α ^ 2) + ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F‖ / (2 * Real.pi) := by
    have hdiv : ∑ p ∈ P_poles, res p = rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F / (2 * Real.pi * I) := by
      have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      exact eq_div_of_mul_eq h2piI (by rw [mul_comm, hrect])
    have hre_eq := congrArg Complex.re (hsum_res.symm.trans hdiv)
    have hre_rhs : (rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F / (2 * Real.pi * I)).re ≤
        ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F‖ / (2 * Real.pi) := by
      calc (rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F / (2 * Real.pi * I)).re
          ≤ ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F / (2 * Real.pi * I)‖ := Complex.re_le_norm _
        _ = ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F‖ / (2 * Real.pi) := by
            rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
    have hre_lhs :
        (-( (Real.log (f : ℝ) : ℂ) +
           deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0 +
           deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
             DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0) ) * ((Real.exp (ε * α ^ 2) : ℝ) : ℂ) +
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) * K ρ * E ρ).re =
        -mainRHS * Real.exp (ε * α ^ 2) +
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
          (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) := by
      rw [add_re, Complex.re_sum, Finset.sum_congr rfl hre_zeros]
      congr 1
      rw [mul_re, neg_re, add_re, add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    linarith
  have hS_le : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) ≤
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
  exact hS_le.trans hsum_re

private lemma grh_poisson_vert_integrand
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (y : ℝ)
    {β : ℝ} (hβ : 8 ≤ β)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (t : ℝ) :
    let σ : ℝ := 1 / 2 + α
    let s0 : ℂ := (σ : ℂ) + (y : ℂ) * I
    let w0 : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (y : ℂ) * I
    let c0 : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
    let D0 : ℝ := dirichletLogDeriv (3 / 2)
    let ε : ℝ := 1 / β ^ 3
    let A : ℝ := β - α
    let K : ℂ → ℂ := fun w => 1 / (s0 - w) - 1 / (w0 - w)
    let E : ℂ → ℂ := fun w => Complex.exp ((ε : ℂ) * (w - c0) ^ 2)
    let F : ℂ → ℂ := fun w =>
      (deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) *
        K w * E w
    DirichletCharacter.completedLFunction ψ (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 ∧
    ‖F (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (1 / β) *
        ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
          (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2))) := by
  intro σ s0 w0 c0 D0 ε A K E F
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hK_eq : ∀ w : ℂ, w ≠ s0 → w ≠ w0 → K w = -(2 * (α : ℂ)) / ((s0 - w) * (w0 - w)) := by
    intro w hs hw
    have h1 : s0 - w ≠ 0 := sub_ne_zero.mpr hs.symm
    have h2 : w0 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    dsimp [K]; field_simp [h1, h2]; dsimp [s0, w0, σ]; push_cast; ring
  set w : ℂ := ((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I
  have hw_ne0 : DirichletCharacter.completedLFunction ψ w ≠ 0 := by
    intro hc0
    have hre := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine w).mp hc0).1
    simp only [w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at hre
    rcases hsgn with rfl | rfl <;> linarith
  refine ⟨hw_ne0, ?_⟩
  have hE_norm : ‖E w‖ ≤ Real.exp (1 / β) := by
    dsimp [E, w, c0]
    rw [Complex.norm_exp]
    have hre : ((ε : ℂ) * ((((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I) - ((1 / 2 : ℂ) + (y : ℂ) * I)) ^ 2).re =
        ε * ((sgn * β) ^ 2 - (t - y) ^ 2) := by
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sq, sub_re, add_re, sub_im,
        add_im, mul_im, div_ofNat_re, div_ofNat_im, one_re, one_im, zero_div, I_re, I_im,
        mul_zero, mul_one, add_zero, zero_add]
      ring
    rw [hre]
    have hsgn2 : (sgn * β) ^ 2 = β ^ 2 := by rcases hsgn with rfl | rfl <;> ring
    rw [hsgn2]
    have hεβ : ε * β ^ 2 = 1 / β := by dsimp [ε]; field_simp [hβ_pos.ne']
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - y), hε_pos])
  have hK_norm : ‖K w‖ ≤ 2 * α / (A ^ 2 + (t - y) ^ 2) := by
    have hws : w ≠ s0 := fun h => by
      have := congrArg Complex.re h; simp [w, s0, σ] at this; rcases hsgn with rfl | rfl <;> linarith
    have hww : w ≠ w0 := fun h => by
      have := congrArg Complex.re h; simp [w, w0] at this; rcases hsgn with rfl | rfl <;> linarith
    rw [hK_eq w hws hww, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hα_pos.le, norm_mul]
    have hns1 : A ^ 2 + (t - y) ^ 2 ≤ ‖s0 - w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [s0, w, σ, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
      dsimp [A]
      rcases hsgn with rfl | rfl <;> nlinarith
    have hns2 : A ^ 2 + (t - y) ^ 2 ≤ ‖w0 - w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [w0, w, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
      dsimp [A]
      rcases hsgn with rfl | rfl <;> nlinarith
    have hprod : A ^ 2 + (t - y) ^ 2 ≤ ‖s0 - w‖ * ‖w0 - w‖ := by
      have h1 := Real.sqrt_le_sqrt hns1
      have h2 := Real.sqrt_le_sqrt hns2
      rw [Real.sqrt_sq (norm_nonneg _)] at h1 h2
      calc A ^ 2 + (t - y) ^ 2
          = Real.sqrt (A ^ 2 + (t - y) ^ 2) * Real.sqrt (A ^ 2 + (t - y) ^ 2) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ ‖s0 - w‖ * ‖w0 - w‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
  have hLD_norm : ‖deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w‖ ≤
      Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|) + (1 / 2) * Real.sqrt |t - y| := by
    have hlog_gen : ∀ (χ : DirichletCharacter ℂ f), χ ≠ 1 → ∀ (u : ℂ),
        u.re = 1 / 2 + β → |u.im| = |t| →
        ‖deriv (DirichletCharacter.completedLFunction χ) u / DirichletCharacter.completedLFunction χ u‖ ≤
          D0 + 3 + (1 / 2) * Real.log (2 + β + |y|) + (1 / 2) * Real.sqrt |t - y| := by
      intro χ hχ u hure huim
      have hLu_ne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by linarith)
      rw [completedLFunction_logDeriv_eq_right' χ hχ (by linarith) hLu_ne]
      have htri := norm_add_le
        (deriv (DirichletCharacter.LFunction χ) u / DirichletCharacter.LFunction χ u)
        (deriv (DirichletCharacter.gammaFactor χ) u / DirichletCharacter.gammaFactor χ u)
      have hLu : ‖deriv (DirichletCharacter.LFunction χ) u / DirichletCharacter.LFunction χ u‖ ≤ D0 := by
        have hu_eq : u = ((1 / 2 + β : ℝ) : ℂ) + (u.im : ℂ) * I := by
          apply Complex.ext <;> simp [hure]
        rw [hu_eq]
        exact (norm_logDeriv_LFunction_le_dirichletLogDeriv χ (by linarith)).trans
          (dirichletLogDeriv_antitone (by linarith))
      have hGu := norm_logDeriv_gammaFactor_re_ge_one χ (s := u) (by linarith)
      have hu_le : 1 + (‖u‖ + 1) / 2 ≤ (2 + β + |y|) * (1 + |t - y|) := by
        have h1 := Complex.norm_le_abs_re_add_abs_im u
        rw [hure, abs_of_pos (by linarith), huim] at h1
        have ht_le : |t| ≤ |y| + |t - y| := by
          have := abs_add_le y (t - y); rwa [add_sub_cancel] at this
        nlinarith [abs_nonneg y, abs_nonneg (t - y)]
      have hlog_sq : Real.log (1 + |t - y|) ≤ Real.sqrt |t - y| :=
        log_one_add_le_sqrt' (abs_nonneg _)
      have hlog_le : Real.log (1 + (‖u‖ + 1) / 2) ≤ Real.log (2 + β + |y|) + Real.sqrt |t - y| := by
        calc Real.log (1 + (‖u‖ + 1) / 2)
            ≤ Real.log ((2 + β + |y|) * (1 + |t - y|)) := Real.log_le_log (by positivity) hu_le
          _ = Real.log (2 + β + |y|) + Real.log (1 + |t - y|) :=
              Real.log_mul (by linarith [abs_nonneg y]) (by positivity)
          _ ≤ Real.log (2 + β + |y|) + Real.sqrt |t - y| := by linarith
      linarith
    have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    rcases hsgn with rfl | rfl
    · have h := hlog_gen ψ hψ w (by simp [w]) (by simp [w])
      linarith
    · rw [← norm_neg, completedLFunction_neg_logDeriv_one_sub' ψ hprim hψ hw_ne0]
      have htri := norm_add_le (Real.log (f : ℝ) : ℂ)
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w))
      rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn] at htri
      have h := hlog_gen ψ⁻¹ hψinv (1 - w) (by simp [w]; ring) (by simp [w])
      linarith
  dsimp [F]
  rw [norm_mul, norm_mul]
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have hlogβ_nn : 0 ≤ Real.log (2 + β + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  calc ‖deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w‖ *
          ‖K w‖ * ‖E w‖
      ≤ (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|) + (1 / 2) * Real.sqrt |t - y|) *
          (2 * α / (A ^ 2 + (t - y) ^ 2)) * Real.exp (1 / β) := by
        have h1 := mul_le_mul hLD_norm hK_norm (norm_nonneg _) (by positivity)
        exact mul_le_mul h1 hE_norm (norm_nonneg _) (by positivity)
    _ = Real.exp (1 / β) *
        ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
          (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2))) := by ring

private lemma grh_poisson_rect_edges
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (y : ℝ)
    {β : ℝ} (hβ : 8 ≤ β) {M : ℕ} {T' : ℝ}
    (hMy_ge1 : (1 : ℝ) ≤ (M : ℝ) - |y|)
    (hTM1 : (M : ℝ) ≤ T') (hT'_y : |y| + α + 2 ≤ T')
    (hTM_hor : ∀ (x η : ℝ), 1 / 2 - β ≤ x → x ≤ 1 / 2 + β → (η = T' ∨ η = -T') →
      DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I) ≠ 0 ∧
      ‖deriv (DirichletCharacter.completedLFunction ψ) ((x : ℂ) + (η : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((x : ℂ) + (η : ℂ) * I)‖ ≤
        Real.log (f : ℝ) + dirichletLogDeriv (3 / 2) + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) :
    let σ : ℝ := 1 / 2 + α
    let s0 : ℂ := (σ : ℂ) + (y : ℂ) * I
    let w0 : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (y : ℂ) * I
    let c0 : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
    let D0 : ℝ := dirichletLogDeriv (3 / 2)
    let ε : ℝ := 1 / β ^ 3
    let A : ℝ := β - α
    let K : ℂ → ℂ := fun w => 1 / (s0 - w) - 1 / (w0 - w)
    let E : ℂ → ℂ := fun w => Complex.exp ((ε : ℂ) * (w - c0) ^ 2)
    let F : ℂ → ℂ := fun w =>
      (deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) *
        K w * E w
    let C_vert : ℝ := (Real.exp (1 / β) / Real.pi) *
      ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α * Real.pi / A) +
        (1 / 2) * (16 * α / Real.sqrt A))
    let C_hor : ℝ := (2 * β / Real.pi) * (Real.exp (1 / β) * 2 * α)
    let horErr : ℝ :=
      C_hor * (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
        (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2)
    ‖rectBdInt (1 / 2 - β) (1 / 2 + β) (-T') T' F‖ / (2 * Real.pi) ≤ C_vert + horErr := by
  intro σ s0 w0 c0 D0 ε A K E F C_vert C_hor horErr
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hT'_pos : 0 < T' := by linarith [abs_nonneg y]
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hE_diff : Differentiable ℂ E :=
    Complex.differentiable_exp.comp ((differentiable_id.sub_const c0).pow 2 |>.const_mul (ε : ℂ))
  have hK_eq : ∀ w : ℂ, w ≠ s0 → w ≠ w0 → K w = -(2 * (α : ℂ)) / ((s0 - w) * (w0 - w)) := by
    intro w hs hw
    have h1 : s0 - w ≠ 0 := sub_ne_zero.mpr hs.symm
    have h2 : w0 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    dsimp [K]; field_simp [h1, h2]; dsimp [s0, w0, σ]; push_cast; ring
  obtain ⟨hint_lorentz, hint_sqrt⟩ := grh_poisson_vertical_integrals hA_pos y
  unfold rectBdInt
  have hhor_edge : ∀ η : ℝ, (η = T' ∨ η = -T') →
      ‖∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + (η : ℂ) * I)‖ ≤
        (2 * β) * (Real.exp (1 / β) * 2 * α) *
          (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
          (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2) := by
    intro η hη
    have hlen : |(1 / 2 + β) - (1 / 2 - β)| = 2 * β := by rw [show (1 / 2 + β) - (1 / 2 - β) = 2 * β by ring, abs_of_pos (by linarith)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
      (Real.exp (1 / β) * 2 * α) *
        (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
        (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2)) fun x hx => ?_).trans (by rw [hlen]; apply le_of_eq; ring)
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hx1 : 1 / 2 - β ≤ x := hx.1.le
    have hx2 : x ≤ 1 / 2 + β := hx.2
    have hld := (hTM_hor x η hx1 hx2 hη).2
    have hη_dist : (M : ℝ) - |y| ≤ |η - y| := by
      have hη_ge : (M : ℝ) ≤ |η| := by
        rcases hη with rfl | rfl
        · rw [abs_of_pos hT'_pos]; exact hTM1
        · rw [abs_neg, abs_of_pos hT'_pos]; exact hTM1
      have htri := abs_sub_abs_le_abs_sub η y
      linarith
    have hK_hor : ‖K ((x : ℂ) + (η : ℂ) * I)‖ ≤ 2 * α := by
      set w : ℂ := (x : ℂ) + (η : ℂ) * I
      have hws : w ≠ s0 := fun h => by
        have him : η = y := by have := congrArg Complex.im h; simpa [w, s0] using this
        rw [him, sub_self, abs_zero] at hη_dist; linarith
      have hww : w ≠ w0 := fun h => by
        have him : η = y := by have := congrArg Complex.im h; simpa [w, w0] using this
        rw [him, sub_self, abs_zero] at hη_dist; linarith
      rw [hK_eq w hws hww, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hα_pos.le, norm_mul]
      have h1 : 1 ≤ ‖s0 - w‖ := by
        calc (1 : ℝ) ≤ |η - y| := by linarith
          _ = |(s0 - w).im| := by simp [s0, w]; rw [abs_sub_comm]
          _ ≤ ‖s0 - w‖ := Complex.abs_im_le_norm _
      have h2 : 1 ≤ ‖w0 - w‖ := by
        calc (1 : ℝ) ≤ |η - y| := by linarith
          _ = |(w0 - w).im| := by simp [w0, w]; rw [abs_sub_comm]
          _ ≤ ‖w0 - w‖ := Complex.abs_im_le_norm _
      exact div_le_self (by positivity) (by nlinarith only [h1, h2])
    have hE_hor : ‖E ((x : ℂ) + (η : ℂ) * I)‖ ≤ Real.exp (1 / β) * (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2) := by
      dsimp [E, c0]
      rw [Complex.norm_exp]
      have hre : ((ε : ℂ) * (((x : ℂ) + (η : ℂ) * I) - ((1 / 2 : ℂ) + (y : ℂ) * I)) ^ 2).re =
          ε * ((x - 1 / 2) ^ 2 - (η - y) ^ 2) := by
        simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sq, sub_re, add_re, sub_im,
          add_im, mul_im, div_ofNat_re, div_ofNat_im, one_re, one_im, zero_div, I_re, I_im,
          mul_zero, mul_one, add_zero, zero_add]
      rw [hre]
      have hx_sq : (x - 1 / 2) ^ 2 ≤ β ^ 2 := by nlinarith only [hx1, hx2]
      have hη_sq : ((M : ℝ) - |y|) ^ 2 ≤ (η - y) ^ 2 := by
        rw [← sq_abs (η - y)]; exact pow_le_pow_left₀ (by linarith only [hMy_ge1]) hη_dist 2
      have hεβ : ε * β ^ 2 = 1 / β := by dsimp [ε]; field_simp [hβ_pos.ne']
      have hsub : ε * ((x - 1 / 2) ^ 2 - (η - y) ^ 2) ≤ 1 / β - ε * ((M : ℝ) - |y|) ^ 2 := by
        nlinarith only [hx_sq, hη_sq, hεβ, hε_pos]
      have hdec : Real.exp (-(ε * ((M : ℝ) - |y|) ^ 2)) ≤ 2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2 := by
        set z := ε * ((M : ℝ) - |y|) ^ 2
        have hz_pos : 0 < z := by dsimp [z]; positivity
        have htay := Real.sum_le_exp_of_nonneg hz_pos.le 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at htay
        norm_num at htay
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos z) (by positivity)]
        linarith only [htay, hz_pos]
      calc Real.exp (ε * ((x - 1 / 2) ^ 2 - (η - y) ^ 2))
          ≤ Real.exp (1 / β - ε * ((M : ℝ) - |y|) ^ 2) := Real.exp_le_exp.mpr hsub
        _ = Real.exp (1 / β) * Real.exp (-(ε * ((M : ℝ) - |y|) ^ 2)) := by
            rw [sub_eq_add_neg, Real.exp_add]
        _ ≤ Real.exp (1 / β) * (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
    dsimp [F]
    rw [norm_mul, norm_mul]
    have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h1 := mul_le_mul hld hK_hor (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hE_hor (norm_nonneg _) (by positivity)
    exact h2.trans_eq (by ring)
  have hvert_edge : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      ‖∫ t in (-T')..T', F (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Real.pi * C_vert := by
    intro sgn hsgn
    have hcont_F : ContinuousOn (fun t : ℝ => F (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I)) (Set.uIcc (-T') T') := by
      intro t _
      set w : ℂ := ((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I
      have hw_ne0 := (grh_poisson_vert_integrand hPrimLine ψ hprim hψ hα1 hα2 y hβ sgn hsgn t).1
      have hws : w ≠ s0 := fun h => by
        have := congrArg Complex.re h; simp [w, s0, σ] at this; rcases hsgn with rfl | rfl <;> linarith [hβ, hα2]
      have hww : w ≠ w0 := fun h => by
        have := congrArg Complex.re h; simp [w, w0] at this; rcases hsgn with rfl | rfl <;> linarith [hβ, hα2]
      have hd_F : DifferentiableAt ℂ F w := by
        have hd_L : DifferentiableAt ℂ (fun u => deriv (DirichletCharacter.completedLFunction ψ) u /
            DirichletCharacter.completedLFunction ψ u) w :=
          (((DirichletCharacter.differentiable_completedLFunction hψ).analyticAt w).deriv.differentiableAt).fun_div
            (DirichletCharacter.differentiable_completedLFunction hψ w) hw_ne0
        have hd_K : DifferentiableAt ℂ K w :=
          ((differentiableAt_const (1 : ℂ)).fun_div ((differentiableAt_const s0).sub differentiableAt_id)
            (sub_ne_zero.mpr hws.symm)).sub
          ((differentiableAt_const (1 : ℂ)).fun_div ((differentiableAt_const w0).sub differentiableAt_id)
            (sub_ne_zero.mpr hww.symm))
        exact (hd_L.mul hd_K).mul (hE_diff w)
      have hline : Continuous (fun u : ℝ => ((1 / 2 + sgn * β : ℝ) : ℂ) + (u : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hcomp : ContinuousAt (fun u : ℝ => F (((1 / 2 + sgn * β : ℝ) : ℂ) + (u : ℂ) * I)) t :=
        ContinuousAt.comp (g := F) (f := fun u : ℝ => ((1 / 2 + sgn * β : ℝ) : ℂ) + (u : ℂ) * I)
          hd_F.continuousAt (hline.continuousAt (x := t))
      exact hcomp.continuousWithinAt
    have hc1_c : Continuous (fun t : ℝ => (1 : ℝ) / (A ^ 2 + (t - y) ^ 2)) := by
      refine continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) ?_
      intro t; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hA_pos) (sq_nonneg (t - y))).ne'
    have hc2_c : Continuous (fun t : ℝ => Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)) := by
      refine (Real.continuous_sqrt.comp (continuous_abs.comp (continuous_id.sub continuous_const))).div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) ?_
      intro t; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hA_pos) (sq_nonneg (t - y))).ne'
    have hcont_maj : ContinuousOn (fun t : ℝ =>
        Real.exp (1 / β) *
          ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
            (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)))) (Set.uIcc (-T') T') := by
      have heq : (fun t : ℝ => Real.exp (1 / β) *
          ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
            (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)))) =
        fun t => Real.exp (1 / β) *
          ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α) * (1 / (A ^ 2 + (t - y) ^ 2)) +
            α * (Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2))) := by ext t; ring
      rw [heq]
      exact (continuous_const.mul ((continuous_const.mul hc1_c).add (continuous_const.mul hc2_c))).continuousOn
    calc ‖∫ t in (-T')..T', F (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t in (-T')..T', ‖F (((1 / 2 + sgn * β : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith [hT'_pos])
      _ ≤ ∫ t in (-T')..T', Real.exp (1 / β) *
            ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
              (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2))) :=
          intervalIntegral.integral_mono_on (by linarith [hT'_pos])
            (hcont_F.norm.intervalIntegrable (μ := volume))
            (hcont_maj.intervalIntegrable (μ := volume)) fun t _ =>
              (grh_poisson_vert_integrand hPrimLine ψ hprim hψ hα1 hα2 y hβ sgn hsgn t).2
      _ ≤ Real.pi * C_vert := by
          have hrew : (fun t : ℝ => Real.exp (1 / β) *
              ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α / (A ^ 2 + (t - y) ^ 2)) +
                (1 / 2) * (2 * α * Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)))) =
            fun t => Real.exp (1 / β) *
              (((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α)) * (1 / (A ^ 2 + (t - y) ^ 2)) +
                α * (Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2))) := by ext t; ring
          rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
            ((hc1_c.const_mul _).intervalIntegrable _ _)
            ((hc2_c.const_mul _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          have hl := hint_lorentz T' hT'_pos.le
          have hs := hint_sqrt T' (by linarith [hT'_y, hα_pos])
          have hc_nn : 0 ≤ (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α) := by
            have : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
            have : 0 ≤ Real.log (2 + β + |y|) := Real.log_nonneg (by linarith [abs_nonneg y, hβ])
            positivity
          have hinner :
              (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α) *
                  (∫ t in (-T')..T', (1 : ℝ) / (A ^ 2 + (t - y) ^ 2)) +
                α * (∫ t in (-T')..T', Real.sqrt |t - y| / (A ^ 2 + (t - y) ^ 2)) ≤
              (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α * Real.pi / A) +
                (1 / 2) * (16 * α / Real.sqrt A) := by
            have h1 := mul_le_mul_of_nonneg_left hl hc_nn
            have h2 := mul_le_mul_of_nonneg_left hs hα_pos.le
            have hr1 : (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α) * (Real.pi / A) =
                (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α * Real.pi / A) := by ring
            have hr2 : α * (8 / Real.sqrt A) = (1 / 2) * (16 * α / Real.sqrt A) := by ring
            linarith [h1, h2, hr1, hr2]
          have hmul := mul_le_mul_of_nonneg_left hinner (Real.exp_pos (1 / β)).le
          dsimp [C_vert]
          have hpi_cancel : Real.pi * (Real.exp (1 / β) / Real.pi) = Real.exp (1 / β) :=
            mul_div_cancel₀ _ Real.pi_pos.ne'
          conv_rhs => rw [← mul_assoc, hpi_cancel]
          exact hmul
  have htri := norm_sub_le
    ((∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
     (∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + (T' : ℂ) * I)) +
     I * (∫ t in (-T')..T', F (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * I)))
    (I * (∫ t in (-T')..T', F (((1 / 2 - β : ℝ) : ℂ) + (t : ℂ) * I)))
  have htri2 := norm_add_le
    ((∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
     (∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + (T' : ℂ) * I)))
    (I * (∫ t in (-T')..T', F (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * I)))
  have htri3 := norm_sub_le
    (∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I))
    (∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + (T' : ℂ) * I))
  rw [norm_mul, norm_I, one_mul] at htri htri2
  have hv_pos : ‖∫ t in (-T')..T', F (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Real.pi * C_vert := by
    simpa [one_mul] using hvert_edge 1 (Or.inl rfl)
  have hv_neg : ‖∫ t in (-T')..T', F (((1 / 2 - β : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Real.pi * C_vert := by
    simpa [neg_one_mul, sub_eq_add_neg] using hvert_edge (-1) (Or.inr rfl)
  have hh_pos := hhor_edge T' (Or.inl rfl)
  have hh_neg := hhor_edge (-T') (Or.inr rfl)
  have htot_norm :
      ‖((∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ x in (1 / 2 - β)..(1 / 2 + β), F ((x : ℂ) + (T' : ℂ) * I)) +
        I * (∫ t in (-T')..T', F (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * I))) -
        I * (∫ t in (-T')..T', F (((1 / 2 - β : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      2 * Real.pi * (C_vert + horErr) := by
    have hhor_eq : 2 * ((2 * β) * (Real.exp (1 / β) * 2 * α) *
        (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
        (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2)) = 2 * Real.pi * horErr := by
      dsimp [horErr, C_hor]; field_simp [Real.pi_pos.ne']
    linarith [htri, htri2, htri3, hv_pos, hv_neg, hh_pos, hh_neg, hhor_eq]
  rw [div_le_iff₀ (by positivity)]
  exact htot_norm.trans_eq (mul_comm _ _)

private lemma grh_poisson_fixed_beta
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (y : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0)
    {β : ℝ} (hβ : 8 ≤ β) :
    let σ : ℝ := 1 / 2 + α
    let s0 : ℂ := (σ : ℂ) + (y : ℂ) * I
    let w0 : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (y : ℂ) * I
    let mainRHS : ℝ :=
      Real.log (f : ℝ) +
        (deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0).re +
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0)).re
    let D0 : ℝ := dirichletLogDeriv (3 / 2)
    let ε : ℝ := 1 / β ^ 3
    let A : ℝ := β - α
    let C_vert : ℝ := (Real.exp (1 / β) / Real.pi) *
      ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α * Real.pi / A) +
        (1 / 2) * (16 * α / Real.sqrt A))
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-ε * (ρ.im - y) ^ 2) ≤
      mainRHS * Real.exp (ε * α ^ 2) + C_vert := by
  classical
  intro σ s0 w0 mainRHS D0 ε A C_vert
  have hLine_ψ : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    hPrimLine f ψ hprim
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hD0_nn : 0 ≤ D0 := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  let M0 : ℕ := max 4 (Nat.ceil |y| + 4)
  let C_hor : ℝ := (2 * β / Real.pi) * (Real.exp (1 / β) * 2 * α)
  let horErr : ℕ → ℝ := fun M =>
    C_hor * (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
      (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2)
  have hhor_tend : Tendsto horErr atTop (𝓝 0) := by
    have hinv : Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdom : Tendsto (fun M : ℕ => (C_hor * (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + β + 1) ^ 2) *
        (32 / ε ^ 2)) * (((M : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
      have hinv2 : Tendsto (fun M : ℕ => (((M : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa [sq] using hinv.mul hinv
      simpa using hinv2.const_mul _
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [Filter.eventually_ge_atTop (max M0 (Nat.ceil (2 * |y|) + 1))] with M hM
      dsimp [horErr, C_hor]
      have : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (max M0 (Nat.ceil (2 * |y|) + 2))] with M hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have hMy : (M : ℝ) / 2 ≤ (M : ℝ) - |y| := by
        have : 2 * |y| ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * |y|) ≤ M))
        linarith
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      have hnum : Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2 ≤
          (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + β + 1) ^ 2) * (M : ℝ) ^ 2 := by
        have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
        have hlin : Real.log (f : ℝ) + 15 + (M : ℝ) + β ≤ (Real.log (f : ℝ) + 15 + β + 1) * (M : ℝ) := by nlinarith
        have hsq := pow_le_pow_left₀ (by linarith) hlin 2
        rw [mul_pow] at hsq
        nlinarith [sq_nonneg ((M : ℝ) - 1)]
      have hden : (ε * ((M : ℝ) / 2) ^ 2) ^ 2 ≤ (ε * ((M : ℝ) - |y|) ^ 2) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMy 2) hε_pos.le
      have hfrac : 2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2 ≤ (32 / ε ^ 2) / (M : ℝ) ^ 4 := by
        have hrew : (32 / ε ^ 2) / (M : ℝ) ^ 4 = 2 / (ε * ((M : ℝ) / 2) ^ 2) ^ 2 := by
          field_simp [hε_pos.ne', hM_pos.ne']; ring
        rw [hrew]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      dsimp [horErr]
      have hC_nn : 0 ≤ C_hor := by dsimp [C_hor]; positivity
      calc C_hor * (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + (M : ℝ) + β) ^ 2) *
            (2 / (ε * ((M : ℝ) - |y|) ^ 2) ^ 2)
          ≤ C_hor * ((Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + β + 1) ^ 2) * (M : ℝ) ^ 2) *
              ((32 / ε ^ 2) / (M : ℝ) ^ 4) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hnum hC_nn) hfrac (by positivity) (by positivity)
        _ = (C_hor * (Real.log (f : ℝ) + D0 + 3010 * (Real.log (f : ℝ) + 15 + β + 1) ^ 2) *
              (32 / ε ^ 2)) * (((M : ℝ))⁻¹) ^ 2 := by
            field_simp [hM_pos.ne']
  refine ge_of_tendsto (by simpa only [add_zero] using
    (tendsto_const_nhds (x := mainRHS * Real.exp (ε * α ^ 2) + C_vert)).add hhor_tend) ?_
  have hS_in_gen : ∀ (T : Finset ℂ), ∀ᶠ M : ℕ in atTop, ∀ ρ ∈ T, |ρ.im| < (M : ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a.im|, ih] with M ha hs ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρs
      · exact ha
      · exact hs ρ hρs
  filter_upwards [Filter.eventually_ge_atTop (max M0 (Nat.ceil (|y| + α + 2) + 1)), hS_in_gen S] with M hM hS_M
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
  obtain ⟨T', hTM1, hTM2, hTM_hor⟩ := grh_poisson_good_height ψ hprim hψ hLine_ψ hβ hM4
  have hMy_ge1 : (1 : ℝ) ≤ (M : ℝ) - |y| := by
    have : |y| + α + 2 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (|y| + α + 2) ≤ M))
    linarith
  have hT'_y : |y| + α + 2 ≤ T' := by
    have h1 : |y| + α + 2 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (|y| + α + 2) ≤ M))
    linarith
  have hres := grh_poisson_rect_residue hPrimLine ψ hprim hψ hα1 hα2 y S hS hβ hTM1 hTM2 hT'_y hS_M
    (fun x η hx1 hx2 hη => (hTM_hor x η hx1 hx2 hη).1)
  have hedg := grh_poisson_rect_edges hPrimLine ψ hprim hψ hα1 hα2 y hβ hMy_ge1 hTM1 hT'_y hTM_hor
  exact (hres.trans (add_le_add le_rfl hedg)).trans_eq (add_assoc _ _ _).symm

/-- **GRH Poisson Zero-Density Bound for Primitive Characters (`α ∈ (1/2, 5/2]`, Rigor Fix #3)**:
    Directly from `hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise`, for any primitive
    `ψ ≠ 1` modulo `f`, any `α ∈ (1/2, 5/2]`, any `y : ℝ`, and any finite set `S` of critical-line
    zeros of `LFunction ψ`,
    `∑ ρ ∈ S, m_ρ * (2α / (α^2 + (ρ.im - y)^2)) ≤ log f + clampedGAlpha α + log (4 + |y|)`. -/
theorem grh_poisson_zero_density_primitive
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (y : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) ≤
      Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |y|) := by
  classical
  have hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine :=
    CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hα_pos : 0 < α := by linarith
  set σ : ℝ := 1 / 2 + α
  have hσ1 : 1 < σ := by dsimp [σ]; linarith
  have hσ3 : σ ≤ 3 := by dsimp [σ]; linarith
  set s0 : ℂ := (σ : ℂ) + (y : ℂ) * I
  set w0 : ℂ := ((1 / 2 - α : ℝ) : ℂ) + (y : ℂ) * I
  have h1w0 : 1 - w0 = (σ : ℂ) + ((-y : ℝ) : ℂ) * I := by
    dsimp [w0, σ]; apply Complex.ext <;> simp; ring
  have hLs0_ne : DirichletCharacter.LFunction ψ s0 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [s0]; linarith)
  have hLinv_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - w0) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by rw [h1w0]; simp; linarith)
  let mainRHS : ℝ :=
    Real.log (f : ℝ) +
      (deriv (DirichletCharacter.completedLFunction ψ) s0 / DirichletCharacter.completedLFunction ψ s0).re +
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w0) /
        DirichletCharacter.completedLFunction ψ⁻¹ (1 - w0)).re
  have hmainRHS_le : mainRHS ≤ Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |y|) := by
    dsimp [mainRHS]
    rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp [s0]; linarith) hLs0_ne,
      completedLFunction_logDeriv_eq_right' ψ⁻¹ hψinv (by rw [h1w0]; simp; linarith) hLinv_ne,
      add_re, add_re]
    have hL1 := (Complex.re_le_norm _).trans (norm_logDeriv_LFunction_le_dirichletLogDeriv ψ hσ1 (y := y))
    have hL2 : (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - w0) /
        DirichletCharacter.LFunction ψ⁻¹ (1 - w0)).re ≤ dirichletLogDeriv σ := by
      rw [h1w0]
      exact (Complex.re_le_norm _).trans (norm_logDeriv_LFunction_le_dirichletLogDeriv ψ⁻¹ hσ1 (y := -y))
    have hG1 := re_logDeriv_gammaFactor_le ψ hσ1 hσ3 (y := y)
    have hG2 : (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - w0) /
        DirichletCharacter.gammaFactor ψ⁻¹ (1 - w0)).re ≤
        -(1 / 2) * Real.log (628 / 100) + (1 / 2) * Real.log (4 + |y|) := by
      rw [h1w0]
      simpa [abs_neg] using re_logDeriv_gammaFactor_le ψ⁻¹ hσ1 hσ3 (y := -y)
    have hGα : 2 * dirichletLogDeriv σ - Real.log (628 / 100) ≤ clampedGAlpha α := by
      unfold clampedGAlpha
      have hslack : (0 : ℝ) ≤ 1 / (3 * (1 / 2 + α) ^ 2) := by positivity
      calc 2 * dirichletLogDeriv σ - Real.log (628 / 100)
          ≤ 2 * dirichletLogDeriv (1 / 2 + α) + 1 / (3 * (1 / 2 + α) ^ 2) - Real.log (628 / 100) := by
            dsimp [σ]; linarith
        _ ≤ max 0 _ := le_max_right _ _
    linarith
  set D0 : ℝ := dirichletLogDeriv (3 / 2)
  have hlim_lhs : Tendsto (fun k : ℕ =>
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2))
      atTop (𝓝 (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)))) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv3 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) ^ 3))) atTop (𝓝 0) := by
      have h := (hinv.mul hinv).mul hinv
      simp only [mul_zero] at h
      exact h.congr fun k => by ring
    have hterm : ∀ ρ ∈ S, Tendsto (fun k : ℕ =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
          (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2))
        atTop (𝓝 ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
          (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)))) := by
      intro ρ _
      have h0 : Tendsto (fun k : ℕ => -(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2) atTop (𝓝 0) := by
        simpa using (hinv3.neg.mul_const ((ρ.im - y) ^ 2))
      simpa [Function.comp_def, Real.exp_zero, mul_one] using (Real.continuous_exp.tendsto 0 |>.comp h0).const_mul _
    have htend_sum : ∀ (T : Finset ℂ),
        (∀ ρ ∈ T, Tendsto (fun k : ℕ =>
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2))
          atTop (𝓝 ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * α / (α ^ 2 + (ρ.im - y) ^ 2))))) →
        Tendsto (fun k : ℕ =>
          ∑ ρ ∈ T, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2))
          atTop (𝓝 (∑ ρ ∈ T, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)))) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        have heq : (fun k : ℕ =>
            ∑ ρ ∈ insert a t, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
              (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2)) =
          fun k : ℕ =>
            (analyticOrderNatAt (DirichletCharacter.LFunction ψ) a : ℝ) *
              (2 * α / (α ^ 2 + (a.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (a.im - y) ^ 2) +
            ∑ ρ ∈ t, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
              (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) * Real.exp (-(1 / ((k : ℝ) ^ 3)) * (ρ.im - y) ^ 2) := by
          ext k; exact Finset.sum_insert ha
        rw [heq, Finset.sum_insert ha]
        exact (hT a (Finset.mem_insert_self a t)).add (ih fun ρ hρ => hT ρ (Finset.mem_insert_of_mem hρ))
    exact htend_sum S hterm
  have hlim_rhs : Tendsto (fun k : ℕ =>
      let β : ℝ := (k : ℝ)
      let ε : ℝ := 1 / β ^ 3
      let A : ℝ := β - α
      mainRHS * Real.exp (ε * α ^ 2) +
        (Real.exp (1 / β) / Real.pi) *
          ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + β + |y|)) * (2 * α * Real.pi / A) +
            (1 / 2) * (16 * α / Real.sqrt A)))
      atTop (𝓝 mainRHS) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv3 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) ^ 3))) atTop (𝓝 0) := by
      have h := (hinv.mul hinv).mul hinv
      simp only [mul_zero] at h
      exact h.congr fun k => by ring
    have h1 : Tendsto (fun k : ℕ => mainRHS * Real.exp ((1 / (k : ℝ) ^ 3) * α ^ 2)) atTop (𝓝 mainRHS) := by
      have h0 : Tendsto (fun k : ℕ => (1 / (k : ℝ) ^ 3) * α ^ 2) atTop (𝓝 0) := by
        simpa using (hinv3.mul_const (α ^ 2))
      simpa [Function.comp_def, Real.exp_zero, mul_one] using (Real.continuous_exp.tendsto 0 |>.comp h0).const_mul mainRHS
    have hexp_beta : Tendsto (fun k : ℕ => Real.exp (1 / (k : ℝ)) / Real.pi) atTop (𝓝 (1 / Real.pi)) := by
      simpa [Function.comp_def, one_div, Real.exp_zero] using (Real.continuous_exp.tendsto 0 |>.comp hinv).div_const Real.pi
    have hA_inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) - α)) atTop (𝓝 0) := by
      have hAt : Tendsto (fun k : ℕ => (k : ℝ) - α) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hAt
    have hsqrtA_inv : Tendsto (fun k : ℕ => 1 / Real.sqrt ((k : ℝ) - α)) atTop (𝓝 0) := by
      have hAt : Tendsto (fun k : ℕ => (k : ℝ) - α) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hsq : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) - α)) atTop atTop :=
        Filter.tendsto_atTop.mpr fun B => by
          filter_upwards [hAt.eventually_ge_atTop (max 0 B ^ 2)] with k hk
          calc B ≤ max 0 B := le_max_right _ _
            _ = Real.sqrt (max 0 B ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
            _ ≤ Real.sqrt ((k : ℝ) - α) := Real.sqrt_le_sqrt hk
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsq
    have hlog_div_A : Tendsto (fun k : ℕ => Real.log (2 + (k : ℝ) + |y|) / ((k : ℝ) - α)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun k : ℕ => (Real.sqrt (2 + |y|) + 1) * (1 / Real.sqrt ((k : ℝ) - α)) * 2) atTop (𝓝 0) := by
        simpa using (hsqrtA_inv.const_mul _).mul_const 2
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [Filter.eventually_ge_atTop (8 : ℕ)] with k hk
        have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact div_nonneg (Real.log_nonneg (by linarith [abs_nonneg y])) (by linarith)
      · filter_upwards [Filter.eventually_ge_atTop (8 : ℕ)] with k hk
        have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hA_ge : (k : ℝ) / 2 ≤ (k : ℝ) - α := by linarith
        have hlog_le : Real.log (2 + (k : ℝ) + |y|) ≤ Real.sqrt (1 + (k : ℝ) + |y|) := by
          have := log_one_add_le_sqrt' (u := 1 + (k : ℝ) + |y|) (by linarith [abs_nonneg y])
          rwa [show 1 + (1 + (k : ℝ) + |y|) = 2 + (k : ℝ) + |y| by ring] at this
        have hsq_le : Real.sqrt (1 + (k : ℝ) + |y|) ≤ (Real.sqrt (2 + |y|) + 1) * Real.sqrt ((k : ℝ) - α) := by
          have h1 : 1 + (k : ℝ) + |y| ≤ (2 + |y|) * ((k : ℝ) - α) + ((k : ℝ) - α) := by nlinarith [abs_nonneg y]
          have h2 : (2 + |y|) * ((k : ℝ) - α) + ((k : ℝ) - α) ≤ ((Real.sqrt (2 + |y|) + 1) * Real.sqrt ((k : ℝ) - α)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]
            have hsq2 : Real.sqrt (2 + |y|) ^ 2 = 2 + |y| := Real.sq_sqrt (by linarith [abs_nonneg y])
            nlinarith [Real.sqrt_nonneg (2 + |y|)]
          exact (Real.sqrt_le_sqrt (h1.trans h2)).trans (by
            rw [Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _))])
        have hA_pos : 0 < (k : ℝ) - α := by linarith
        have hsqA_pos : 0 < Real.sqrt ((k : ℝ) - α) := Real.sqrt_pos.mpr hA_pos
        calc Real.log (2 + (k : ℝ) + |y|) / ((k : ℝ) - α)
            ≤ ((Real.sqrt (2 + |y|) + 1) * Real.sqrt ((k : ℝ) - α)) / ((k : ℝ) - α) :=
              div_le_div_of_nonneg_right (hlog_le.trans hsq_le) hA_pos.le
          _ = (Real.sqrt (2 + |y|) + 1) * (1 / Real.sqrt ((k : ℝ) - α)) := by
              have hsq : Real.sqrt ((k : ℝ) - α) ^ 2 = (k : ℝ) - α := Real.sq_sqrt hA_pos.le
              field_simp [hsqA_pos.ne']; rw [hsq]
          _ ≤ (Real.sqrt (2 + |y|) + 1) * (1 / Real.sqrt ((k : ℝ) - α)) * 2 := by
              have : 0 ≤ (Real.sqrt (2 + |y|) + 1) * (1 / Real.sqrt ((k : ℝ) - α)) := by positivity
              linarith
    have h2 : Tendsto (fun k : ℕ =>
        (Real.exp (1 / (k : ℝ)) / Real.pi) *
          ((Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + (k : ℝ) + |y|)) * (2 * α * Real.pi / ((k : ℝ) - α)) +
            (1 / 2) * (16 * α / Real.sqrt ((k : ℝ) - α)))) atTop (𝓝 0) := by
      have hinner : Tendsto (fun k : ℕ =>
          ((Real.log (f : ℝ) + D0 + 3) * (2 * α * Real.pi)) * (1 / ((k : ℝ) - α)) +
          ((1 / 2) * (2 * α * Real.pi)) * (Real.log (2 + (k : ℝ) + |y|) / ((k : ℝ) - α)) +
          ((1 / 2) * (16 * α)) * (1 / Real.sqrt ((k : ℝ) - α))) atTop (𝓝 0) := by
        simpa using ((hA_inv.const_mul _).add (hlog_div_A.const_mul _)).add (hsqrtA_inv.const_mul _)
      have hcongr : (fun k : ℕ =>
          ((Real.log (f : ℝ) + D0 + 3) * (2 * α * Real.pi)) * (1 / ((k : ℝ) - α)) +
          ((1 / 2) * (2 * α * Real.pi)) * (Real.log (2 + (k : ℝ) + |y|) / ((k : ℝ) - α)) +
          ((1 / 2) * (16 * α)) * (1 / Real.sqrt ((k : ℝ) - α))) =
        fun k : ℕ =>
          (Real.log (f : ℝ) + D0 + 3 + (1 / 2) * Real.log (2 + (k : ℝ) + |y|)) * (2 * α * Real.pi / ((k : ℝ) - α)) +
            (1 / 2) * (16 * α / Real.sqrt ((k : ℝ) - α)) := by ext k; ring
      rw [hcongr] at hinner
      simpa using hexp_beta.mul hinner
    simpa using h1.add h2
  have hle_main : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) ≤ mainRHS := by
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Filter.eventually_ge_atTop (8 : ℕ)] with k hk
    exact grh_poisson_fixed_beta hPrimLine ψ hprim hψ hα1 hα2 y S hS (by exact_mod_cast hk)
  exact hle_main.trans hmainRHS_le

/-! ## Part 4: Wide-Zero-Bin `arctan` Tail Bounds & Zero-Sum Envelope Assembly -/

/-- Exact shifted-height log-splitting inequality:
    `Real.log (4 + |t + δ|) ≤ Real.log (4 + |t|) + Real.log (1 + |δ| / 4)`. -/
theorem log_four_add_shift_le (t δ : ℝ) :
    Real.log (4 + |t + δ|) ≤ Real.log (4 + |t|) + Real.log (1 + |δ| / 4) := by
  have h1 : 4 + |t + δ| ≤ (4 + |t|) * (1 + |δ| / 4) := by
    have htri := abs_add_le t δ
    nlinarith [abs_nonneg t, abs_nonneg δ]
  calc Real.log (4 + |t + δ|)
      ≤ Real.log ((4 + |t|) * (1 + |δ| / 4)) := Real.log_le_log (by positivity) h1
    _ = Real.log (4 + |t|) + Real.log (1 + |δ| / 4) :=
        Real.log_mul (by positivity) (by positivity)

/-- Pointwise Poisson interval zero-count bound (`zero_interval_count` base branch, line 1300):
    every zero in `[c - span/2, c + span/2]` has Poisson weight `≥ 2α / (α^2 + (span/2)^2)`. -/
theorem zeroIntervalCount_pointwise
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2)
    (c : ℝ) {span : ℝ} (_hspan : 0 ≤ span)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 ∧
      c - span / 2 ≤ ρ.im ∧ ρ.im ≤ c + span / 2) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      ((α ^ 2 + (span / 2) ^ 2) / (2 * α)) *
        (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |c|)) := by
  have hα_pos : 0 < α := by linarith
  have hden_pos : 0 < α ^ 2 + (span / 2) ^ 2 := by positivity
  have hpoiss := grh_poisson_zero_density_primitive hGRH ψ hprim hψ hα1 hα2 c S
    (fun ρ hρ => ⟨(hS ρ hρ).1, (hS ρ hρ).2.1⟩)
  have hlow : (2 * α / (α ^ 2 + (span / 2) ^ 2)) *
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - c) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hmem := (hS ρ hρ).2.2
    have habs : |ρ.im - c| ≤ span / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (ρ.im - c) ^ 2 ≤ (span / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hcomb := hlow.trans hpoiss
  exact ((le_div_iff₀' (by positivity : (0 : ℝ) < 2 * α / (α ^ 2 + (span / 2) ^ 2))).mpr hcomb).trans_eq (by
    field_simp [hα_pos.ne', hden_pos.ne'])

private lemma arctan_ge_pi_div_two_sub_inv {u : ℝ} (hu : 0 < u) :
    Real.pi / 2 - 1 / u ≤ Real.arctan u := by
  have hanti : AntitoneOn (fun x : ℝ => Real.arctan x + 1 / x) (Set.Ici u) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => 1 / (1 + x ^ 2) + -(x ^ 2)⁻¹)
      (convex_Ici u) ?_ ?_ ?_
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hu hx
      exact (Real.continuous_arctan.continuousAt.add
        (continuousAt_const.div continuousAt_id hx_pos.ne')).continuousWithinAt
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hu (interior_subset hx)
      have h1 := Real.hasDerivAt_arctan x
      have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) / t) (-(x ^ 2)⁻¹) x := by
        simpa [one_div] using hasDerivAt_inv hx_pos.ne'
      exact (h1.fun_add h2).hasDerivWithinAt
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hu (interior_subset hx)
      have hle : (1 + x ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hx_pos) (by linarith)
      rw [one_div]
      linarith
  have htend : Tendsto (fun x : ℝ => Real.arctan x + 1 / x) atTop (𝓝 (Real.pi / 2)) := by
    have h1 : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    simpa only [add_zero] using h1.add h2
  have hge : Real.pi / 2 ≤ Real.arctan u + 1 / u := by
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop u] with x hx
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hu := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- **Wide-Zero-Bin `arctan` Tail Bound (`zero_interval_count`, eq. 27, lines 1299–1308)**:
    Integrating the GRH Poisson bound over `[c - span/2 - E, c + span/2 + E]` yields:
    `∑_{ρ ∈ S} m_ρ ≤ ((span + 2 * E) / (2 * kernel)) * (log f + clampedGAlpha α + log (4 + |c| + span/2 + E))`
    where `kernel = 314 / 100 - α / E - α / (span + E) > 0`! -/
theorem zeroIntervalCount_arctan
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2)
    (c : ℝ) {span E : ℝ} (hspan : 0 ≤ span) (hE : 0 < E)
    (hker : 0 < (314 / 100 : ℝ) - α / E - α / (span + E))
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 ∧
      c - span / 2 ≤ ρ.im ∧ ρ.im ≤ c + span / 2) :
    let kernel := (314 / 100 : ℝ) - α / E - α / (span + E)
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      ((span + 2 * E) / (2 * kernel)) *
        (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |c| + span / 2 + E)) := by
  intro kernel
  have hα_pos : 0 < α := by linarith
  set L : ℝ := c - span / 2 - E
  set R : ℝ := c + span / 2 + E
  have hLR : L ≤ R := by dsimp [L, R]; linarith
  have hRL : R - L = span + 2 * E := by dsimp [L, R]; ring
  -- Lower bound `∫_L^R (2α / (α^2 + (γ - y)^2)) dy ≥ 2 * kernel` for every `γ ∈ [c - span/2, c + span/2]`
  have hker_lb : ∀ ρ ∈ S,
      2 * kernel ≤ ∫ y in L..R, 2 * α / (α ^ 2 + (ρ.im - y) ^ 2) := by
    intro ρ hρ
    have hmem := (hS ρ hρ).2.2
    have hd : ∀ y ∈ Set.uIcc L R,
        HasDerivAt (fun u : ℝ => 2 * Real.arctan ((u - ρ.im) / α))
          (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) y := by
      intro y _
      have hlin : HasDerivAt (fun u : ℝ => (u - ρ.im) / α) (1 / α) y := by
        simpa using ((hasDerivAt_id y).sub_const ρ.im).div_const α
      refine (hlin.arctan.const_mul 2).congr_deriv ?_
      field_simp [hα_pos.ne']
      ring
    have hcont : ContinuousOn (fun y : ℝ => 2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) (Set.uIcc L R) := by
      refine continuousOn_const.div (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).pow 2)) ?_
      intro y _; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hα_pos) (sq_nonneg (ρ.im - y))).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    set d1 : ℝ := R - ρ.im
    set d2 : ℝ := ρ.im - L
    have hd1_ge : E ≤ d1 := by dsimp [d1, R]; linarith [hmem.2]
    have hd2_ge : E ≤ d2 := by dsimp [d2, L]; linarith [hmem.1]
    have hd_sum : d1 + d2 = span + 2 * E := by dsimp [d1, d2, L, R]; ring
    have hd1_pos : 0 < d1 := lt_of_lt_of_le hE hd1_ge
    have hd2_pos : 0 < d2 := lt_of_lt_of_le hE hd2_ge
    have ha1 := arctan_ge_pi_div_two_sub_inv (div_pos hd1_pos hα_pos)
    have ha2 := arctan_ge_pi_div_two_sub_inv (div_pos hd2_pos hα_pos)
    have hneg_eq : (L - ρ.im) / α = -(d2 / α) := by dsimp [d2]; ring
    rw [hneg_eq, Real.arctan_neg]
    have hinv_sum : 1 / d1 + 1 / d2 ≤ 1 / E + 1 / (span + E) := by
      have hprod : E * (span + E) ≤ d1 * d2 := by nlinarith
      have hlhs : 1 / d1 + 1 / d2 = (span + 2 * E) / (d1 * d2) := by
        field_simp [hd1_pos.ne', hd2_pos.ne']; linarith
      have hrhs : 1 / E + 1 / (span + E) = (span + 2 * E) / (E * (span + E)) := by
        field_simp [hE.ne', (show span + E ≠ 0 by linarith)]; ring
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) hprod
    have hpi : (314 / 100 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
    have h1a : 1 / (d1 / α) = α / d1 := by field_simp [hα_pos.ne', hd1_pos.ne']
    have h2a : 1 / (d2 / α) = α / d2 := by field_simp [hα_pos.ne', hd2_pos.ne']
    rw [h1a] at ha1; rw [h2a] at ha2
    have hmul : α / d1 + α / d2 ≤ α / E + α / (span + E) := by
      have := mul_le_mul_of_nonneg_left hinv_sum hα_pos.le
      linarith [show α * (1 / d1 + 1 / d2) = α / d1 + α / d2 by ring,
        show α * (1 / E + 1 / (span + E)) = α / E + α / (span + E) by ring]
    dsimp [kernel]
    linarith
  -- Integrate the GRH Poisson bound over `y ∈ [L, R]`
  have hint_term : ∀ ρ ∈ S, IntervalIntegrable
      (fun y : ℝ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2))) volume L R := fun ρ _ => by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).pow 2)) ?_)
    intro y _; exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hα_pos) (sq_nonneg (ρ.im - y))).ne'
  have hint_rhs : IntervalIntegrable
      (fun _ : ℝ => Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |c| + span / 2 + E)) volume L R :=
    intervalIntegrable_const
  have hpointwise : ∀ y ∈ Set.Icc L R,
      (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2))) ≤
      Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |c| + span / 2 + E) := by
    intro y hy
    have hpoiss := grh_poisson_zero_density_primitive hGRH ψ hprim hψ hα1 hα2 y S
      (fun ρ hρ => ⟨(hS ρ hρ).1, (hS ρ hρ).2.1⟩)
    have hy_abs : |y| ≤ |c| + span / 2 + E := by
      have h1 : |y - c| ≤ span / 2 + E := abs_le.mpr ⟨by dsimp [L] at hy; linarith [hy.1], by dsimp [R] at hy; linarith [hy.2]⟩
      have h2 := abs_add_le c (y - c)
      rw [add_sub_cancel] at h2
      linarith
    have hlog : Real.log (4 + |y|) ≤ Real.log (4 + |c| + span / 2 + E) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hint_sum : IntervalIntegrable (fun y : ℝ =>
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2))) volume L R :=
    intervalIntegrable_finset_sum' S hint_term
  have hmono := intervalIntegral.integral_mono_on hLR hint_sum hint_rhs hpointwise
  rw [intervalIntegral_finset_sum' S hint_term, intervalIntegral.integral_const,
    smul_eq_mul, hRL] at hmono
  have hlow : (2 * kernel) * ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      ∑ ρ ∈ S, ∫ y in L..R, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * α / (α ^ 2 + (ρ.im - y) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    rw [intervalIntegral.integral_const_mul, mul_comm (2 * kernel)]
    exact mul_le_mul_of_nonneg_left (hker_lb ρ hρ) (Nat.cast_nonneg _)
  have hcomb := hlow.trans hmono
  have hker_pos : 0 < 2 * kernel := by dsimp [kernel]; linarith
  exact ((le_div_iff₀' hker_pos).mpr hcomb).trans_eq (by
    field_simp [hker_pos.ne'])

/-- Wide-zero-bin `1 / ξ^2` tail bound matching lines 1380–1382 of `verify_42p83_to_661.py`:
    any finite set of critical-line zeros at distance `|ρ.im - t| ≥ E + w` (`E ≥ 1`, `w > 0`),
    matching `end = last_bin_end - width` in `wide_zero_bins` / `zero_bins`, weighted by
    `C / (ρ.im - t)^2`, is bounded by `(2 * factor / w) * C * ((log f + G_α + log(4 + |t|)) / E +
    ((log E + 1) / E + (1 + w / 2) / (2 * E^2)))` where `factor = (α^2 + (w/2)^2) / (2α)`. -/
theorem wideZeroBin_tail_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2)
    {E w C : ℝ} (hE : 1 ≤ E) (hw : 0 < w) (hC : 0 ≤ C) (t : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 ∧
      E + w ≤ |ρ.im - t|) :
    let factor := (α ^ 2 + (w / 2) ^ 2) / (2 * α)
    let tailScale := (2 * factor / w) * C
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
      (tailScale / E) * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) +
        tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) := by
  intro factor tailScale
  classical
  have hα_pos : 0 < α := by linarith
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hfac_nn : 0 ≤ factor := by dsimp [factor]; positivity
  -- Choose `K : ℕ` large enough that every `ρ ∈ S` has `|ρ.im - t| < E + (K + 1) * w`
  have hex_K_gen : ∀ (T : Finset ℂ), ∃ K : ℕ, ∀ ρ ∈ T, |ρ.im - t| < E + ((K : ℝ) + 1) * w := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨K1, hK1⟩ := ih
      obtain ⟨K2, hK2⟩ := exists_nat_gt ((|a.im - t| - E) / w)
      refine ⟨max K1 K2, fun ρ hρ => ?_⟩
      rcases Finset.mem_insert.mp hρ with rfl | hρs
      · have h1 : |ρ.im - t| - E < (K2 : ℝ) * w := (div_lt_iff₀ hw).mp hK2
        have hle : (K2 : ℝ) ≤ ((max K1 K2 : ℕ) : ℝ) := by exact_mod_cast le_max_right K1 K2
        nlinarith
      · have hle : (K1 : ℝ) ≤ ((max K1 K2 : ℕ) : ℝ) := by exact_mod_cast le_max_left K1 K2
        nlinarith [hK1 ρ hρs]
  obtain ⟨K, hK⟩ := hex_K_gen S
  let U : ℕ → Finset ℂ := fun k => S.filter fun ρ =>
    E + ((k : ℝ) + 1) * w ≤ ρ.im - t ∧ ρ.im - t < E + ((k : ℝ) + 2) * w
  let L : ℕ → Finset ℂ := fun k => S.filter fun ρ =>
    E + ((k : ℝ) + 1) * w ≤ t - ρ.im ∧ t - ρ.im < E + ((k : ℝ) + 2) * w
  -- Every `ρ ∈ S` belongs to some `U k` or `L k` for `k < K`
  have hcover : S ⊆ (Finset.range K).biUnion (fun k => U k ∪ L k) := by
    intro ρ hρ
    have hlow := (hS ρ hρ).2.2
    have hhi := hK ρ hρ
    have hk_nn : 0 ≤ (|ρ.im - t| - (E + w)) / w := div_nonneg (by linarith) hw.le
    let k : ℕ := Nat.floor ((|ρ.im - t| - (E + w)) / w)
    have hk_le : (k : ℝ) ≤ (|ρ.im - t| - (E + w)) / w := Nat.floor_le hk_nn
    have hk_lt : (|ρ.im - t| - (E + w)) / w < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt_K : k < K := by
      have h1 : (k : ℝ) < (K : ℝ) := by
        have h2 : (|ρ.im - t| - (E + w)) / w < (K : ℝ) := (div_lt_iff₀ hw).mpr (by linarith)
        linarith
      exact_mod_cast h1
    have hbound1 : E + ((k : ℝ) + 1) * w ≤ |ρ.im - t| := by
      have := (le_div_iff₀ hw).mp hk_le; linarith
    have hbound2 : |ρ.im - t| < E + ((k : ℝ) + 2) * w := by
      have := (div_lt_iff₀ hw).mp hk_lt; linarith
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_K, ?_⟩
    by_cases hpos : 0 ≤ ρ.im - t
    · rw [abs_of_nonneg hpos] at hbound1 hbound2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, hbound1, hbound2⟩)
    · push Not at hpos
      have habs : |ρ.im - t| = t - ρ.im := by rw [abs_of_neg hpos]; ring
      rw [habs] at hbound1 hbound2
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, hbound1, hbound2⟩)
  -- Bound each bin `(U k, L k)` using `zeroIntervalCount_pointwise` + `log_four_add_shift_le`
  set M_base : ℝ := Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)
  have hM_base_nn : 0 ≤ M_base := by
    have h1 : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h2 : 0 ≤ clampedGAlpha α := clampedGAlpha_nonneg α
    have h3 : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    dsimp [M_base]; linarith
  have hbin_bound : ∀ k : ℕ,
      (∑ ρ ∈ U k ∪ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2)) ≤
      (2 * factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
        (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
    intro k
    have hU_sum : ∑ ρ ∈ U k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
        (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
          (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
      have hstep1 : ∑ ρ ∈ U k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
          (C / (E + ((k : ℝ) + 1) * w) ^ 2) * ∑ ρ ∈ U k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        have hlo := (Finset.mem_filter.mp hρ).2.1
        have hpos : 0 < E + ((k : ℝ) + 1) * w := by positivity
        exact div_le_div_of_nonneg_left hC (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hlo 2)
      have hcnt := zeroIntervalCount_pointwise hGRH ψ hprim hψ hα1 hα2
        (t + E + ((k : ℝ) + 3 / 2) * w) hw.le (U k) fun ρ hρ => by
          obtain ⟨hρS, h1, h2⟩ := Finset.mem_filter.mp hρ
          exact ⟨(hS ρ hρS).1, (hS ρ hρS).2.1, by linarith, by linarith⟩
      have hlog := log_four_add_shift_le t (E + ((k : ℝ) + 3 / 2) * w)
      have hrew : t + E + ((k : ℝ) + 3 / 2) * w = t + (E + ((k : ℝ) + 3 / 2) * w) := by ring
      rw [hrew] at hcnt
      rw [abs_of_pos (by positivity : 0 < E + ((k : ℝ) + 3 / 2) * w)] at hlog
      have hcnt2 : ∑ ρ ∈ U k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
          factor * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
        dsimp [factor, M_base]
        have hinner : Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t + (E + ((k : ℝ) + 3 / 2) * w)|) ≤
            Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|) + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) := by linarith
        exact hcnt.trans (mul_le_mul_of_nonneg_left (by linarith) hfac_nn)
      calc _ ≤ (C / (E + ((k : ℝ) + 1) * w) ^ 2) *
              (factor * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4))) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hcnt2 (by positivity))
        _ = (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
              (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by ring
    have hL_sum : ∑ ρ ∈ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
        (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
          (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
      have hstep1 : ∑ ρ ∈ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
          (C / (E + ((k : ℝ) + 1) * w) ^ 2) * ∑ ρ ∈ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        have hlo := (Finset.mem_filter.mp hρ).2.1
        have hpos : 0 < E + ((k : ℝ) + 1) * w := by positivity
        have hsq : (E + ((k : ℝ) + 1) * w) ^ 2 ≤ (ρ.im - t) ^ 2 := by
          rw [show (ρ.im - t) ^ 2 = (t - ρ.im) ^ 2 by ring]
          exact pow_le_pow_left₀ hpos.le hlo 2
        exact div_le_div_of_nonneg_left hC (sq_pos_of_pos hpos) hsq
      have hcnt := zeroIntervalCount_pointwise hGRH ψ hprim hψ hα1 hα2
        (t + (-(E + ((k : ℝ) + 3 / 2) * w))) hw.le (L k) fun ρ hρ => by
          obtain ⟨hρS, h1, h2⟩ := Finset.mem_filter.mp hρ
          exact ⟨(hS ρ hρS).1, (hS ρ hρS).2.1, by linarith, by linarith⟩
      have hlog := log_four_add_shift_le t (-(E + ((k : ℝ) + 3 / 2) * w))
      rw [abs_neg, abs_of_pos (by positivity : 0 < E + ((k : ℝ) + 3 / 2) * w)] at hlog
      have hcnt2 : ∑ ρ ∈ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
          factor * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
        dsimp [factor, M_base]
        exact hcnt.trans (mul_le_mul_of_nonneg_left (by linarith) hfac_nn)
      calc _ ≤ (C / (E + ((k : ℝ) + 1) * w) ^ 2) *
              (factor * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4))) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hcnt2 (by positivity))
        _ = (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
              (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by ring
    have hunion : ∑ ρ ∈ U k ∪ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
        (∑ ρ ∈ U k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2)) +
        (∑ ρ ∈ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2)) := by
      have h1 := Finset.sum_union_inter (s₁ := U k) (s₂ := L k)
        (f := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2))
      have h2 : 0 ≤ ∑ ρ ∈ U k ∩ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have h2fac :
        (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) +
        (factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) =
        (2 * factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) * (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
      ring
    linarith [hunion, hU_sum, hL_sum, h2fac]
  -- Compare the finite sum over `k < K` against the exact integrals on `[E, E + K * w]`
  have hsum_inv : ∑ k ∈ Finset.range K, w / (E + ((k : ℝ) + 1) * w) ^ 2 ≤ 1 / E := by
    have hstep : ∀ k : ℕ, w / (E + ((k : ℝ) + 1) * w) ^ 2 ≤
        ∫ u in (E + (k : ℝ) * w)..(E + ((k : ℝ) + 1) * w), (1 : ℝ) / u ^ 2 := by
      intro k
      have hle : E + (k : ℝ) * w ≤ E + ((k : ℝ) + 1) * w := by linarith
      have hc : ContinuousOn (fun u : ℝ => (1 : ℝ) / u ^ 2) (Set.uIcc (E + (k : ℝ) * w) (E + ((k : ℝ) + 1) * w)) := by
        rw [Set.uIcc_of_le hle]; intro u hu
        have hu0 : u ≠ 0 := by linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
        (hc.intervalIntegrable (μ := volume))
        (f := fun _ => (1 : ℝ) / (E + ((k : ℝ) + 1) * w) ^ 2) fun u hu => by
          have hu_pos : 0 < u := by linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]
          exact one_div_le_one_div_of_le (sq_pos_of_pos hu_pos) (pow_le_pow_left₀ hu_pos.le hu.2 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hdiff : E + ((k : ℝ) + 1) * w - (E + (k : ℝ) * w) = w := by ring
      rw [hdiff] at hmono; linarith [show w * (1 / (E + ((k : ℝ) + 1) * w) ^ 2) = w / (E + ((k : ℝ) + 1) * w) ^ 2 by ring]
    have hjoin_gen : ∀ n : ℕ, ∑ k ∈ Finset.range n, ∫ u in (E + (k : ℝ) * w)..(E + ((k : ℝ) + 1) * w), (1 : ℝ) / u ^ 2 =
        ∫ u in E..(E + (n : ℝ) * w), (1 : ℝ) / u ^ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show E + ((m + 1 : ℕ) : ℝ) * w = E + ((m : ℝ) + 1) * w by push_cast; ring]
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) ≤ (m : ℝ) * w by positivity] : E ≤ E + (m : ℝ) * w)] at hu
          have hu0 : u ≠ 0 := by linarith [hu.1]
          exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith : E + (m : ℝ) * w ≤ E + ((m : ℝ) + 1) * w)] at hu
          have hu0 : u ≠ 0 := by linarith [hu.1, show (0 : ℝ) ≤ (m : ℝ) * w by positivity]
          exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
    calc ∑ k ∈ Finset.range K, w / (E + ((k : ℝ) + 1) * w) ^ 2
        ≤ ∑ k ∈ Finset.range K, ∫ u in (E + (k : ℝ) * w)..(E + ((k : ℝ) + 1) * w), (1 : ℝ) / u ^ 2 :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = ∫ u in E..(E + (K : ℝ) * w), (1 : ℝ) / u ^ 2 := hjoin_gen K
      _ = 1 / E - 1 / (E + (K : ℝ) * w) :=
          integral_inv_sq_Icc hE_pos (by linarith [show (0 : ℝ) ≤ (K : ℝ) * w by positivity])
      _ ≤ 1 / E := by
          have hnn : 0 ≤ 1 / (E + (K : ℝ) * w) := by positivity
          linarith
  have hsum_log : ∑ k ∈ Finset.range K,
      (w / (E + ((k : ℝ) + 1) * w) ^ 2) * Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) ≤
      (Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2) := by
    let maj : ℝ → ℝ := fun u => (Real.log u + (1 + w / 2) / u) / u ^ 2
    have hstep : ∀ k : ℕ,
        (w / (E + ((k : ℝ) + 1) * w) ^ 2) * Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) ≤
        ∫ u in (E + (k : ℝ) * w)..(E + ((k : ℝ) + 1) * w), maj u := by
      intro k
      have hle : E + (k : ℝ) * w ≤ E + ((k : ℝ) + 1) * w := by linarith
      have hc : ContinuousOn maj (Set.uIcc (E + (k : ℝ) * w) (E + ((k : ℝ) + 1) * w)) := by
        rw [Set.uIcc_of_le hle]; intro u hu
        have hu_pos : 0 < u := by linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]
        exact (((Real.continuousAt_log hu_pos.ne').add (continuousAt_const.div continuousAt_id hu_pos.ne')).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 hu_pos.ne')).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
        (hc.intervalIntegrable (μ := volume))
        (f := fun _ => Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) / (E + ((k : ℝ) + 1) * w) ^ 2)
        fun u hu => by
          have hu_pos : 0 < u := by linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]
          have harg : 1 + (E + ((k : ℝ) + 3 / 2) * w) / 4 ≤ u * (1 + (1 + w / 2) / u) := by
            have hu_eq : u * (1 + (1 + w / 2) / u) = u + 1 + w / 2 := by field_simp [hu_pos.ne']; ring
            rw [hu_eq]
            linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]
          have hlog_le : Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) ≤ Real.log u + (1 + w / 2) / u := by
            calc Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)
                ≤ Real.log (u * (1 + (1 + w / 2) / u)) := Real.log_le_log (by positivity) harg
              _ = Real.log u + Real.log (1 + (1 + w / 2) / u) := Real.log_mul hu_pos.ne' (by positivity)
              _ ≤ Real.log u + (1 + w / 2) / u := by
                  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (1 + w / 2) / u by positivity)]
          exact div_le_div₀ (by have : 0 ≤ Real.log u := Real.log_nonneg (by linarith [hu.1, show (0 : ℝ) ≤ (k : ℝ) * w by positivity]); positivity)
            hlog_le (sq_pos_of_pos hu_pos) (pow_le_pow_left₀ hu_pos.le hu.2 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hdiff : E + ((k : ℝ) + 1) * w - (E + (k : ℝ) * w) = w := by ring
      rw [hdiff] at hmono
      linarith [show w * (Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) / (E + ((k : ℝ) + 1) * w) ^ 2) =
        (w / (E + ((k : ℝ) + 1) * w) ^ 2) * Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4) by ring]
    have hjoin_gen : ∀ n : ℕ, ∑ k ∈ Finset.range n, ∫ u in (E + (k : ℝ) * w)..(E + ((k : ℝ) + 1) * w), maj u =
        ∫ u in E..(E + (n : ℝ) * w), maj u := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show E + ((m + 1 : ℕ) : ℝ) * w = E + ((m : ℝ) + 1) * w by push_cast; ring]
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) ≤ (m : ℝ) * w by positivity] : E ≤ E + (m : ℝ) * w)] at hu
          have hu0 : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
          exact (((Real.continuousAt_log hu0).add (continuousAt_const.div continuousAt_id hu0)).div
            (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
        · refine ContinuousOn.intervalIntegrable fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith : E + (m : ℝ) * w ≤ E + ((m : ℝ) + 1) * w)] at hu
          have hu0 : u ≠ 0 := (by linarith [hu.1, show (0 : ℝ) ≤ (m : ℝ) * w by positivity] : 0 < u).ne'
          exact (((Real.continuousAt_log hu0).add (continuousAt_const.div continuousAt_id hu0)).div
            (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
    have hftc : ∫ u in E..(E + (K : ℝ) * w), maj u ≤ (Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2) := by
      let F : ℝ → ℝ := fun u => -((Real.log u + 1) / u + (1 + w / 2) / (2 * u ^ 2))
      have hd : ∀ u ∈ Set.uIcc E (E + (K : ℝ) * w), HasDerivAt F (maj u) u := by
        intro u hu
        rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) ≤ (K : ℝ) * w by positivity])] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hE_pos hu.1).ne'
        have hd1 := ((Real.hasDerivAt_log hu0).add_const 1).fun_div (hasDerivAt_id u) hu0
        have hd2 := (hasDerivAt_const u (1 + w / 2)).fun_div ((hasDerivAt_pow 2 u).const_mul 2)
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu0))
        refine (hd1.fun_add hd2).fun_neg.congr_deriv ?_
        dsimp [maj]; field_simp [hu0]; ring
      have hc : ContinuousOn maj (Set.uIcc E (E + (K : ℝ) * w)) := by
        rw [Set.uIcc_of_le (by linarith [show (0 : ℝ) ≤ (K : ℝ) * w by positivity])]; intro u hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le hE_pos hu.1).ne'
        exact (((Real.continuousAt_log hu0).add (continuousAt_const.div continuousAt_id hu0)).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
      dsimp [F]
      have hEK1 : 1 ≤ E + (K : ℝ) * w := by linarith [show (0 : ℝ) ≤ (K : ℝ) * w by positivity]
      have hnn : 0 ≤ (Real.log (E + (K : ℝ) * w) + 1) / (E + (K : ℝ) * w) + (1 + w / 2) / (2 * (E + (K : ℝ) * w) ^ 2) := by
        have := Real.log_nonneg hEK1; positivity
      linarith
    exact (Finset.sum_le_sum fun k _ => hstep k).trans ((hjoin_gen K) ▸ hftc)
  -- Final assembly
  have hS_le : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) ≤
      ∑ k ∈ Finset.range K,
        ∑ ρ ∈ U k ∪ L k, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (C / (ρ.im - t) ^ 2) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity).trans
      (sum_biUnion_le_of_nonneg (Finset.range K) (fun k => U k ∪ L k) fun _ => by positivity)
  calc _ ≤ ∑ k ∈ Finset.range K,
            (2 * factor * C / (E + ((k : ℝ) + 1) * w) ^ 2) *
              (M_base + Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) :=
        hS_le.trans (Finset.sum_le_sum fun k _ => hbin_bound k)
    _ = tailScale * M_base * (∑ k ∈ Finset.range K, w / (E + ((k : ℝ) + 1) * w) ^ 2) +
        tailScale * (∑ k ∈ Finset.range K,
          (w / (E + ((k : ℝ) + 1) * w) ^ 2) * Real.log (1 + (E + ((k : ℝ) + 3 / 2) * w) / 4)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [tailScale]; field_simp [hw.ne']
    _ ≤ tailScale * M_base * (1 / E) + tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) := by
        have ht_nn : 0 ≤ tailScale := by dsimp [tailScale]; positivity
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv (mul_nonneg ht_nn hM_base_nn))
          (mul_le_mul_of_nonneg_left hsum_log ht_nn)
    _ = (tailScale / E) * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) +
        tailScale * ((Real.log E + 1) / E + (1 + w / 2) / (2 * E ^ 2)) := by
        dsimp [M_base]; ring

end
end BuchstabSwitchingK2.FiniteSlabs
