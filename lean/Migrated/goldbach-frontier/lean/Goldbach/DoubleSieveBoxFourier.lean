import Mathlib

/-!
# Double sieve, module B, stage 2: window functions and Parseval on an interval

Everything is in logarithmic coordinates. A function `a : ℝ → ℂ` is `Tame` if it is measurable,
bounded, zero on the left of `c₀` and constant on the right of `c₁` (the distribution function of a
finite complex measure carried by `[c₀, c₁]`). Its window function is `win a θ y = a (y + θ) - a y`
and `wtr a θ ξ = ∫ e^{-iξy} win a θ y dy`.

* `wtr_a0`: for the unit step, `wtr = kap θ ξ = ∫_{-θ}^0 e^{-iξy} dy`, `|kap| ≤ min (θ, 2/|ξ|)`.
* `wtr_atom_step`, `wtr_cont_step`: convolution with finitely many atoms, or with a bounded density
  in the multiplicative variable, multiplies `wtr` by the corresponding Dirichlet polynomial or
  Mellin integral.
* `Tame.parseval`: Parseval for Fourier series on an interval of length `4π` containing the support
  of the window function: `∫ |win|² = (4π)⁻¹ Σ_n |wtr (n/2)|²`.
* `win_sq_integral_le`: if `wtr a θ ξ = D ξ · kap θ ξ` with `|D ξ|² ≤ B₁ + B₂/(1+|ξ|)²` for
  `|ξ| ≤ T₀` and `|D ξ|² ≤ B₃` always, then `∫ |win a θ|² ≤ θ B₁ + θ² B₂ + 3 B₃ / T₀`.

This replaces the Fejér identity of PLAN §2.6, Step 2 (Fourier inversion for the triangle function)
by Parseval for Fourier series; the frequencies are the half-integers.
-/

open MeasureTheory Finset

namespace Goldbach.DSBox

noncomputable section

/-- The oscillation `e^{-iξy}`. -/
def osc (ξ y : ℝ) : ℂ := Complex.exp (((-(ξ * y) : ℝ) : ℂ) * Complex.I)

theorem norm_osc (ξ y : ℝ) : ‖osc ξ y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem osc_add (ξ y z : ℝ) : osc ξ (y + z) = osc ξ y * osc ξ z := by
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem continuous_osc (ξ : ℝ) : Continuous (osc ξ) := by
  unfold osc
  fun_prop

theorem measurable_osc (ξ : ℝ) : Measurable (osc ξ) := (continuous_osc ξ).measurable

/-- A bounded measurable function, zero on the left of `c₀` and constant on the right of `c₁`. -/
structure Tame (a : ℝ → ℂ) (c₀ c₁ B : ℝ) : Prop where
  meas : Measurable a
  bound : ∀ y, ‖a y‖ ≤ B
  left : ∀ y, y < c₀ → a y = 0
  right : ∀ y, c₁ ≤ y → a y = a c₁

/-- The window function. -/
def win (a : ℝ → ℂ) (θ y : ℝ) : ℂ := a (y + θ) - a y

/-- Fourier transform of the window function. -/
def wtr (a : ℝ → ℂ) (θ ξ : ℝ) : ℂ := ∫ y, osc ξ y * win a θ y

section tame

variable {a : ℝ → ℂ} {c₀ c₁ B : ℝ}

theorem Tame.B_nonneg (ha : Tame a c₀ c₁ B) : 0 ≤ B := (norm_nonneg _).trans (ha.bound 0)

theorem Tame.measurable_win (ha : Tame a c₀ c₁ B) (θ : ℝ) : Measurable (win a θ) := by
  unfold win
  exact (ha.meas.comp (measurable_id.add_const θ)).sub ha.meas

theorem Tame.norm_win_le (ha : Tame a c₀ c₁ B) (θ y : ℝ) : ‖win a θ y‖ ≤ 2 * B := by
  unfold win
  calc ‖a (y + θ) - a y‖ ≤ ‖a (y + θ)‖ + ‖a y‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (ha.bound _) (ha.bound _)
    _ = 2 * B := by ring

theorem Tame.win_eq_zero (ha : Tame a c₀ c₁ B) {θ : ℝ} (hθ : 0 ≤ θ) {y : ℝ}
    (hy : y < c₀ - θ ∨ c₁ ≤ y) : win a θ y = 0 := by
  unfold win
  rcases hy with hy | hy
  · rw [ha.left _ (by linarith), ha.left _ (by linarith), sub_zero]
  · rw [ha.right _ (by linarith), ha.right _ hy, sub_self]

theorem Tame.mono (ha : Tame a c₀ c₁ B) {d₀ d₁ B' : ℝ} (h₀ : d₀ ≤ c₀) (h₁ : c₁ ≤ d₁)
    (hB : B ≤ B') : Tame a d₀ d₁ B' where
  meas := ha.meas
  bound y := (ha.bound y).trans hB
  left y hy := ha.left y (lt_of_lt_of_le hy h₀)
  right y hy := by rw [ha.right y (h₁.trans hy), ha.right d₁ h₁]

/-- A bounded measurable function supported in a bounded interval is integrable. -/
theorem integrable_of_bounded_support {f : ℝ → ℂ} (hf : Measurable f) {C u v : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) (hsupp : ∀ y, y ∉ Set.Icc u v → f y = 0) : Integrable f := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hmaj : Integrable (Set.indicator (Set.Icc u v) (fun _ : ℝ => C)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp))
  refine hmaj.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Set.Icc u v
  · rw [Set.indicator_of_mem hy]
    exact hC y
  · rw [Set.indicator_of_notMem hy, hsupp y hy, norm_zero]

theorem Tame.integrable_shift (ha : Tame a c₀ c₁ B) {θ : ℝ} (hθ : 0 ≤ θ) (ξ lam : ℝ) :
    Integrable (fun y => osc ξ y * win a θ (y - lam)) := by
  refine integrable_of_bounded_support (C := 2 * B) (u := c₀ - θ + lam) (v := c₁ + lam)
    ((measurable_osc ξ).mul ((ha.measurable_win θ).comp (measurable_id.sub_const lam)))
    (fun y => ?_) (fun y hy => ?_)
  · rw [norm_mul, norm_osc, one_mul]
    exact ha.norm_win_le θ _
  · rw [ha.win_eq_zero hθ, mul_zero]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with hy | hy
    · left; linarith
    · right; linarith

theorem Tame.integrable_osc_win (ha : Tame a c₀ c₁ B) {θ : ℝ} (hθ : 0 ≤ θ) (ξ : ℝ) :
    Integrable (fun y => osc ξ y * win a θ y) := by
  simpa using ha.integrable_shift hθ ξ 0

/-- Translation of the window function multiplies the transform by a phase. -/
theorem integral_shift (a : ℝ → ℂ) (θ ξ lam : ℝ) :
    ∫ y, osc ξ y * win a θ (y - lam) = osc ξ lam * wtr a θ ξ := by
  have h := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ => osc ξ (y + lam) * win a θ y) lam
  simp only [sub_add_cancel] at h
  rw [h, wtr, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [osc_add]
  ring

theorem Tame.sq_integrable_win (ha : Tame a c₀ c₁ B) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun y => ‖win a θ y‖ ^ 2) := by
  have h : Integrable (fun y => ((‖win a θ y‖ ^ 2 : ℝ) : ℂ)) := by
    refine integrable_of_bounded_support (C := (2 * B) ^ 2) (u := c₀ - θ) (v := c₁)
      (Complex.measurable_ofReal.comp ((ha.measurable_win θ).norm.pow_const 2))
      (fun y => ?_) (fun y hy => ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (ha.norm_win_le θ y) 2
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rw [ha.win_eq_zero hθ (by rcases hy with hy | hy; · left; exact hy
                                · right; exact hy.le)]
      simp
  exact h.re.congr (Filter.Eventually.of_forall fun y => by
    simp [-Complex.ofReal_pow])

end tame

/-! ### The unit step -/

/-- The unit step at `0`. -/
def a0 (y : ℝ) : ℂ := if 0 ≤ y then 1 else 0

theorem tame_a0 : Tame a0 0 0 1 where
  meas := Measurable.ite measurableSet_Ici measurable_const measurable_const
  bound y := by
    unfold a0
    split_ifs <;> simp
  left y hy := by
    unfold a0
    rw [if_neg (not_le.mpr hy)]
  right y hy := by
    unfold a0
    rw [if_pos hy, if_pos le_rfl]

/-- The transform of the window of the unit step. -/
def kap (θ ξ : ℝ) : ℂ := ∫ y in (-θ)..0, osc ξ y

theorem win_a0 {θ : ℝ} (hθ : 0 ≤ θ) (y : ℝ) :
    win a0 θ y = Set.indicator (Set.Ico (-θ) 0) (fun _ => (1 : ℂ)) y := by
  unfold win a0
  by_cases h1 : 0 ≤ y
  · rw [if_pos h1, if_pos (by linarith), sub_self, Set.indicator_of_notMem]
    simp only [Set.mem_Ico, not_and, not_lt]
    exact fun _ => h1
  · by_cases h2 : 0 ≤ y + θ
    · rw [if_pos h2, if_neg h1, sub_zero, Set.indicator_of_mem]
      exact ⟨by linarith, not_le.mp h1⟩
    · rw [if_neg h2, if_neg h1, sub_zero, Set.indicator_of_notMem]
      simp only [Set.mem_Ico, not_and, not_lt]
      intro h3
      exact absurd (by linarith) h2

theorem wtr_a0 {θ : ℝ} (hθ : 0 ≤ θ) (ξ : ℝ) : wtr a0 θ ξ = kap θ ξ := by
  unfold wtr kap
  have h : ∀ y, osc ξ y * win a0 θ y = Set.indicator (Set.Ico (-θ) 0) (osc ξ) y := by
    intro y
    rw [win_a0 hθ]
    by_cases hy : y ∈ Set.Ico (-θ) 0
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  simp only [h]
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]

theorem win_a0_sq_integral {θ : ℝ} (hθ : 0 ≤ θ) : ∫ y, ‖win a0 θ y‖ ^ 2 = θ := by
  have h : ∀ y, ‖win a0 θ y‖ ^ 2 = Set.indicator (Set.Ico (-θ) 0) (fun _ => (1 : ℝ)) y := by
    intro y
    rw [win_a0 hθ]
    by_cases hy : y ∈ Set.Ico (-θ) 0
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      simp
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      simp
  simp only [h]
  rw [integral_indicator measurableSet_Ico]
  simp [hθ]

theorem norm_kap_le {θ : ℝ} (hθ : 0 ≤ θ) (ξ : ℝ) : ‖kap θ ξ‖ ≤ θ := by
  unfold kap
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -θ) (b := 0) (C := 1)
    (f := osc ξ) (fun y _ => (norm_osc ξ y).le)
  rw [one_mul, zero_sub, neg_neg, abs_of_nonneg hθ] at h
  exact h

theorem norm_kap_le' (θ : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) : ‖kap θ ξ‖ ≤ 2 / |ξ| := by
  unfold kap
  have hc : (-(ξ : ℂ) * Complex.I) ≠ 0 := by
    simp [hξ]
  have h1 : ∀ y : ℝ, osc ξ y = Complex.exp ((-(ξ : ℂ) * Complex.I) * (y : ℂ)) := by
    intro y
    unfold osc
    congr 1
    push_cast
    ring
  simp only [h1]
  rw [integral_exp_mul_complex hc, norm_div]
  have hn : ‖-(ξ : ℂ) * Complex.I‖ = |ξ| := by
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  rw [hn]
  have hpos : 0 < |ξ| := abs_pos.mpr hξ
  apply div_le_div_of_nonneg_right _ hpos.le
  have e1 : ∀ r : ℝ, ‖Complex.exp ((-(ξ : ℂ) * Complex.I) * (r : ℂ))‖ = 1 := by
    intro r
    have : (-(ξ : ℂ) * Complex.I) * (r : ℂ) = ((-(ξ * r) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I _
  calc _ ≤ ‖Complex.exp ((-(ξ : ℂ) * Complex.I) * ((0 : ℝ) : ℂ))‖ +
        ‖Complex.exp ((-(ξ : ℂ) * Complex.I) * ((-θ : ℝ) : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [e1, e1]; norm_num

/-! ### Atoms -/

section steps

variable {a : ℝ → ℂ} {c₀ c₁ B : ℝ}

theorem Tame.atom_step {ι : Type*} (S : Finset ι) (c : ι → ℂ) (lam : ι → ℝ) {l₀ l₁ : ℝ}
    (hl : ∀ p ∈ S, l₀ ≤ lam p ∧ lam p ≤ l₁) (ha : Tame a c₀ c₁ B) :
    Tame (fun y => ∑ p ∈ S, c p * a (y - lam p)) (c₀ + l₀) (c₁ + l₁)
      ((∑ p ∈ S, ‖c p‖) * B) where
  meas := Finset.measurable_sum S fun p _ =>
    (ha.meas.comp (measurable_id.sub_const (lam p))).const_mul (c p)
  bound y := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha.bound _) (norm_nonneg _)
  left y hy := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [ha.left _ (by linarith [(hl p hp).1]), mul_zero]
  right y hy := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ha.right _ (by linarith [(hl p hp).2]), ha.right (c₁ + l₁ - lam p)
      (by linarith [(hl p hp).2])]

theorem wtr_atom_step {ι : Type*} (S : Finset ι) (c : ι → ℂ) (lam : ι → ℝ)
    (ha : Tame a c₀ c₁ B) {θ : ℝ} (hθ : 0 ≤ θ) (ξ : ℝ) :
    wtr (fun y => ∑ p ∈ S, c p * a (y - lam p)) θ ξ =
      (∑ p ∈ S, c p * osc ξ (lam p)) * wtr a θ ξ := by
  have h1 : ∀ y, osc ξ y * win (fun y => ∑ p ∈ S, c p * a (y - lam p)) θ y =
      ∑ p ∈ S, c p * (osc ξ y * win a θ (y - lam p)) := by
    intro y
    simp only [win]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show y + θ - lam p = y - lam p + θ by ring]
    ring
  unfold wtr
  simp only [h1]
  rw [integral_finsetSum _ fun p _ => (ha.integrable_shift hθ ξ (lam p)).const_mul (c p),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, integral_shift, wtr]
  ring

/-! ### A bounded density in the multiplicative variable -/

theorem Tame.cont_step {α β G : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {g : ℝ → ℂ} (hgm : Measurable g)
    (hgb : ∀ t ∈ Set.Ioc α β, ‖g t‖ ≤ G) (ha : Tame a c₀ c₁ B) :
    Tame (fun y => ∫ t in α..β, a (y - Real.log t) * g t) (c₀ + Real.log α)
      (c₁ + Real.log β) (B * G * (β - α)) := by
  have hlog : ∀ t ∈ Set.Ioc α β, Real.log α < Real.log t ∧ Real.log t ≤ Real.log β :=
    fun t ht => ⟨Real.log_lt_log hα ht.1, Real.log_le_log (hα.trans ht.1) ht.2⟩
  have hmeas2 : Measurable (Function.uncurry fun (y t : ℝ) => a (y - Real.log t) * g t) :=
    (ha.meas.comp (measurable_fst.sub (Real.measurable_log.comp measurable_snd))).mul
      (hgm.comp measurable_snd)
  refine ⟨?_, fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · simp only [intervalIntegral.integral_of_le hαβ]
    exact (hmeas2.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Set.Ioc α β))).measurable
  · rw [intervalIntegral.integral_of_le hαβ]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc α β)
      (C := B * G) (f := fun t => a (y - Real.log t) * g t) (by simp)
      (fun t ht => by
        rw [norm_mul]
        exact mul_le_mul (ha.bound _) (hgb t ht) (norm_nonneg _) ha.B_nonneg)
    simpa [Real.volume_real_Ioc_of_le hαβ] using h
  · rw [intervalIntegral.integral_of_le hαβ]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [ha.left _ (by linarith [(hlog t ht).1]), zero_mul]
  · rw [intervalIntegral.integral_of_le hαβ, intervalIntegral.integral_of_le hαβ]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [ha.right _ (by linarith [(hlog t ht).2]),
      ha.right (c₁ + Real.log β - Real.log t) (by linarith [(hlog t ht).2])]

theorem wtr_cont_step {α β G : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {g : ℝ → ℂ} (hgm : Measurable g)
    (hgb : ∀ t ∈ Set.Ioc α β, ‖g t‖ ≤ G) (ha : Tame a c₀ c₁ B) {θ : ℝ} (hθ : 0 ≤ θ)
    (ξ : ℝ) :
    wtr (fun y => ∫ t in α..β, a (y - Real.log t) * g t) θ ξ =
      (∫ t in α..β, g t * osc ξ (Real.log t)) * wtr a θ ξ := by
  have hB := ha.B_nonneg
  have hlog : ∀ t ∈ Set.Ioc α β, Real.log α < Real.log t ∧ Real.log t ≤ Real.log β :=
    fun t ht => ⟨Real.log_lt_log hα ht.1, Real.log_le_log (hα.trans ht.1) ht.2⟩
  set ν : Measure ℝ := volume.restrict (Set.Ioc α β) with hν
  -- the integrand on the product
  set H : ℝ → ℝ → ℂ := fun y t =>
    osc ξ y * win a θ (y - Real.log t) * Set.indicator (Set.Ioc α β) g t with hH
  have hHmeas : Measurable (Function.uncurry H) :=
    (((measurable_osc ξ).comp measurable_fst).mul
      ((ha.measurable_win θ).comp
        (measurable_fst.sub (Real.measurable_log.comp measurable_snd)))).mul
      ((hgm.indicator measurableSet_Ioc).comp measurable_snd)
  have hG0 : ∀ t ∈ Set.Ioc α β, 0 ≤ G := fun t ht => (norm_nonneg _).trans (hgb t ht)
  have hHint : Integrable (Function.uncurry H) (volume.prod ν) := by
    have hmaj : Integrable (fun z : ℝ × ℝ =>
        Set.indicator (Set.Icc (c₀ - θ + Real.log α) (c₁ + Real.log β))
          (fun _ : ℝ => 2 * B * |G|) z.1 * (1 : ℝ)) (volume.prod ν) :=
      Integrable.mul_prod
        ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp)))
        (integrable_const (1 : ℝ))
    refine hmaj.mono' hHmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    obtain ⟨y, t⟩ := z
    simp only [Function.uncurry_apply_pair, hH, mul_one]
    by_cases ht : t ∈ Set.Ioc α β
    · rw [Set.indicator_of_mem ht]
      by_cases hy : y ∈ Set.Icc (c₀ - θ + Real.log α) (c₁ + Real.log β)
      · rw [Set.indicator_of_mem hy, norm_mul, norm_mul, norm_osc, one_mul]
        exact mul_le_mul (ha.norm_win_le θ _) ((hgb t ht).trans (le_abs_self G))
          (norm_nonneg _) (by positivity)
      · rw [Set.indicator_of_notMem hy]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        rw [ha.win_eq_zero hθ, mul_zero, zero_mul, norm_zero]
        rcases hy with hy | hy
        · left; linarith [(hlog t ht).1]
        · right; linarith [(hlog t ht).2]
    · rw [Set.indicator_of_notMem ht, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  -- the window of the new function as an integral
  have hwin : ∀ y, osc ξ y * win (fun y => ∫ t in α..β, a (y - Real.log t) * g t) θ y =
      ∫ t, H y t ∂ν := by
    intro y
    have hi : ∀ y' : ℝ, IntegrableOn (fun t => a (y' - Real.log t) * g t) (Set.Ioc α β) := by
      intro y'
      refine Measure.integrableOn_of_bounded (M := B * |G|) (by simp)
        ((ha.meas.comp (measurable_const.sub Real.measurable_log)).mul hgm).aestronglyMeasurable
        ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
      rw [norm_mul]
      exact mul_le_mul (ha.bound _) ((hgb t ht).trans (le_abs_self G)) (norm_nonneg _) hB
    simp only [win]
    rw [intervalIntegral.integral_of_le hαβ, intervalIntegral.integral_of_le hαβ,
      ← integral_sub (hi _) (hi _), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [hH]
    rw [Set.indicator_of_mem ht, show y + θ - Real.log t = y - Real.log t + θ by ring]
    simp only [win]
    ring
  unfold wtr
  simp only [hwin]
  rw [integral_integral_swap hHint]
  have hinner : ∀ t, ∫ y, H y t =
      Set.indicator (Set.Ioc α β) g t * osc ξ (Real.log t) * wtr a θ ξ := by
    intro t
    simp only [hH]
    rw [integral_mul_const, integral_shift]
    ring
  simp only [hinner]
  rw [integral_mul_const, intervalIntegral.integral_of_le hαβ]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [Set.indicator_of_mem ht]

end steps

/-! ### Parseval on an interval of length `4π` -/

section parseval

variable {a : ℝ → ℂ} {c₀ c₁ B : ℝ}

theorem fourier_neg_eq_osc (n : ℤ) (x : ℝ) {T : ℝ} (hT : T = 4 * Real.pi) :
    (fourier (-n)) (x : AddCircle T) = osc ((n : ℝ) / 2) x := by
  subst hT
  rw [fourier_coe_apply]
  unfold osc
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- Parseval for the window function of a tame function with short support. -/
theorem Tame.parseval (ha : Tame a c₀ c₁ B) {θ : ℝ} (hθ : 0 ≤ θ)
    (hΛ : c₁ - c₀ + θ + 1 ≤ 4 * Real.pi) :
    HasSum (fun n : ℤ => ‖wtr a θ ((n : ℝ) / 2)‖ ^ 2 / (4 * Real.pi) ^ 2)
      ((4 * Real.pi)⁻¹ * ∫ y, ‖win a θ y‖ ^ 2) := by
  set A : ℝ := c₀ - θ - 1 with hA
  have hpi := Real.pi_pos
  have hAB : A < A + 4 * Real.pi := by linarith
  have hsupp : ∀ y, y ∉ Set.Ioc A (A + 4 * Real.pi) → win a θ y = 0 := by
    intro y hy
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
    apply ha.win_eq_zero hθ
    rcases hy with hy | hy
    · left; linarith
    · right; linarith
  have hL2 : MemLp (win a θ) 2 (volume.restrict (Set.Ioc A (A + 4 * Real.pi))) :=
    MemLp.of_bound (ha.measurable_win θ).aestronglyMeasurable (2 * B)
      (Filter.Eventually.of_forall fun y => ha.norm_win_le θ y)
  have h := hasSum_sq_fourierCoeffOn hAB hL2
  have hlen : A + 4 * Real.pi - A = 4 * Real.pi := by ring
  have hcoef : ∀ n : ℤ, fourierCoeffOn hAB (win a θ) n =
      ((4 * Real.pi)⁻¹ : ℝ) • wtr a θ ((n : ℝ) / 2) := by
    intro n
    have e1 : ∫ x in A..(A + 4 * Real.pi),
        (fourier (-n)) (x : AddCircle (A + 4 * Real.pi - A)) • win a θ x =
        wtr a θ ((n : ℝ) / 2) := by
      rw [intervalIntegral.integral_of_le hAB.le, wtr,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc A (A + 4 * Real.pi))
          (f := fun y => osc ((n : ℝ) / 2) y * win a θ y)
          (fun y hy => by rw [hsupp y hy, mul_zero])]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      simp only [smul_eq_mul]
      rw [fourier_neg_eq_osc n x hlen]
    rw [fourierCoeffOn_eq_integral, e1, hlen, one_div]
  have hval : (A + 4 * Real.pi - A)⁻¹ • ∫ x in A..(A + 4 * Real.pi), ‖win a θ x‖ ^ 2 =
      (4 * Real.pi)⁻¹ * ∫ y, ‖win a θ y‖ ^ 2 := by
    rw [hlen, smul_eq_mul, intervalIntegral.integral_of_le hAB.le]
    congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun y => ‖win a θ y‖ ^ 2)
      fun y hy => ?_
    rw [hsupp y hy, norm_zero]
    norm_num
  rw [hval] at h
  have hfun : (fun n : ℤ => ‖wtr a θ ((n : ℝ) / 2)‖ ^ 2 / (4 * Real.pi) ^ 2) =
      fun i : ℤ => ‖fourierCoeffOn hAB (win a θ) i‖ ^ 2 := by
    funext n
    rw [hcoef n, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  rw [hfun]
  exact h

/-- Sums over finite sets of integers of a function of `|n|`. -/
theorem sum_int_le_two_mul {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) {F : ℝ}
    (hF : ∀ N, ∑ m ∈ range N, f m ≤ F) (s : Finset ℤ) :
    ∑ n ∈ s, f n.natAbs ≤ 2 * F := by
  have key : ∀ t : Finset ℤ, Set.InjOn Int.natAbs (t : Set ℤ) → ∑ n ∈ t, f n.natAbs ≤ F := by
    intro t ht
    rw [← Finset.sum_image (f := f) ht]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_range_sup_succ (t.image Int.natAbs)) (fun m _ _ => hf m)).trans (hF _)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n : ℤ => 0 ≤ n), two_mul]
  refine add_le_add (key _ ?_) (key _ ?_)
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have := Int.natAbs_of_nonneg hx.2
    have := Int.natAbs_of_nonneg hy.2
    omega
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter, not_le] at hx hy
    omega

theorem sum_range_le_of_telescope {f u : ℕ → ℝ} (hu : ∀ m, 0 ≤ u m)
    (h : ∀ m, f m ≤ u m - u (m + 1)) (N : ℕ) : ∑ m ∈ range N, f m ≤ u 0 := by
  calc ∑ m ∈ range N, f m ≤ ∑ m ∈ range N, (u m - u (m + 1)) :=
        Finset.sum_le_sum fun m _ => h m
    _ = u 0 - u N := Finset.sum_range_sub' u N
    _ ≤ u 0 := by linarith [hu N]

/-- `Σ_n 1/(1 + |n|/2)² ≤ 8` over any finite set of integers. -/
theorem sum_rho_le (s : Finset ℤ) :
    ∑ n ∈ s, 1 / (1 + |(n : ℝ)| / 2) ^ 2 ≤ 8 := by
  have htel : ∀ m : ℕ, (1 : ℝ) / (1 + (m : ℝ) / 2) ^ 2 ≤
      4 / ((m : ℝ) + 1) - 4 / (((m + 1 : ℕ) : ℝ) + 1) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have e1 : (1 : ℝ) / (1 + (m : ℝ) / 2) ^ 2 = 4 / ((m : ℝ) + 2) ^ 2 := by
      field_simp
      ring
    have e2 : (4 : ℝ) / ((m : ℝ) + 1) - 4 / (((m + 1 : ℕ) : ℝ) + 1) =
        4 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      push_cast
      field_simp
      ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have h := sum_int_le_two_mul (f := fun m : ℕ => 1 / (1 + (m : ℝ) / 2) ^ 2)
    (fun m => by positivity) (F := 4)
    (fun N => (sum_range_le_of_telescope (f := fun m : ℕ => 1 / (1 + (m : ℝ) / 2) ^ 2)
      (u := fun m : ℕ => 4 / ((m : ℝ) + 1)) (fun m => by positivity) htel N).trans_eq
        (by norm_num)) s
  have e : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := fun n => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [e] at h
  linarith

/-- `Σ_{|n| > 2T} 16/n² ≤ 32/T` over any finite set of integers. -/
theorem sum_tail_le {T : ℝ} (hT : 1 ≤ T) (s : Finset ℤ) :
    ∑ n ∈ s, (if 2 * T < |(n : ℝ)| then 16 / (n : ℝ) ^ 2 else 0) ≤ 32 / T := by
  have hT0 : 0 < T := by linarith
  have hupos : ∀ m : ℕ, 0 ≤ 16 / max ((m : ℝ) - 1) T := by
    intro m
    have : 0 < max ((m : ℝ) - 1) T := lt_max_of_lt_right hT0
    positivity
  have htel : ∀ m : ℕ, (if 2 * T < (m : ℝ) then 16 / (m : ℝ) ^ 2 else 0) ≤
      16 / max ((m : ℝ) - 1) T - 16 / max (((m + 1 : ℕ) : ℝ) - 1) T := by
    intro m
    have hpos1 : 0 < max ((m : ℝ) - 1) T := lt_max_of_lt_right hT0
    have hpos2 : 0 < max (((m + 1 : ℕ) : ℝ) - 1) T := lt_max_of_lt_right hT0
    split_ifs with hm
    · have hm1 : T ≤ (m : ℝ) - 1 := by linarith
      have hm2 : T ≤ ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      rw [max_eq_left hm1, max_eq_left hm2]
      have hm0 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hm' : (0 : ℝ) < m := by linarith
      have e2 : (16 : ℝ) / ((m : ℝ) - 1) - 16 / (((m + 1 : ℕ) : ℝ) - 1) =
          16 / (((m : ℝ) - 1) * (m : ℝ)) := by
        push_cast
        rw [add_sub_cancel_right]
        field_simp
        ring
      rw [e2]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    · rw [sub_nonneg]
      apply div_le_div_of_nonneg_left (by norm_num) hpos1
      apply max_le_max _ le_rfl
      push_cast
      linarith
  have hu0 : (16 : ℝ) / max ((((0 : ℕ) : ℝ)) - 1) T = 16 / T := by
    rw [max_eq_right (by push_cast; linarith)]
  have h := sum_int_le_two_mul
    (f := fun m : ℕ => if 2 * T < (m : ℝ) then 16 / (m : ℝ) ^ 2 else 0)
    (fun m => by split_ifs <;> positivity) (F := 16 / T)
    (fun N => (sum_range_le_of_telescope
      (f := fun m : ℕ => if 2 * T < (m : ℝ) then 16 / (m : ℝ) ^ 2 else 0)
      (u := fun m : ℕ => 16 / max ((m : ℝ) - 1) T) hupos htel N).trans_eq hu0) s
  have e : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := fun n => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have e2 : ∀ n : ℤ, |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := fun n => sq_abs _
  simp only [e, e2] at h
  calc _ ≤ 2 * (16 / T) := h
    _ = 32 / T := by ring

/-- **The Parseval bound.** If the transform of the window factors as `D ξ · kap θ ξ`, with
`|D|² ≤ B₁ + B₂/(1+|ξ|)²` up to height `T₀` and `|D|² ≤ B₃` always, then
`∫ |win|² ≤ θ B₁ + θ² B₂ + 3 B₃ / T₀`. -/
theorem win_sq_integral_le (ha : Tame a c₀ c₁ B) {θ : ℝ} (hθ : 0 ≤ θ)
    (hΛ : c₁ - c₀ + θ + 1 ≤ 4 * Real.pi) (hθ' : θ + 1 ≤ 4 * Real.pi) {D : ℝ → ℂ}
    (hD : ∀ ξ, wtr a θ ξ = D ξ * kap θ ξ) {B₁ B₂ B₃ T₀ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hB₃ : 0 ≤ B₃) (hT₀ : 1 ≤ T₀)
    (h₁ : ∀ ξ, |ξ| ≤ T₀ → ‖D ξ‖ ^ 2 ≤ B₁ + B₂ / (1 + |ξ|) ^ 2)
    (h₂ : ∀ ξ, ‖D ξ‖ ^ 2 ≤ B₃) :
    ∫ y, ‖win a θ y‖ ^ 2 ≤ θ * B₁ + θ ^ 2 * B₂ + 3 * B₃ / T₀ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hT0 : 0 < T₀ := by linarith
  have P := ha.parseval hθ hΛ
  have P0 := tame_a0.parseval hθ (by linarith)
  simp only [wtr_a0 hθ] at P0
  rw [win_a0_sq_integral hθ] at P0
  -- termwise bound
  have hterm : ∀ n : ℤ, ‖wtr a θ ((n : ℝ) / 2)‖ ^ 2 ≤
      B₁ * ‖kap θ ((n : ℝ) / 2)‖ ^ 2 + B₂ * θ ^ 2 * (1 / (1 + |(n : ℝ)| / 2) ^ 2) +
        B₃ * (if 2 * T₀ < |(n : ℝ)| then 16 / (n : ℝ) ^ 2 else 0) := by
    intro n
    have habs : |(n : ℝ) / 2| = |(n : ℝ)| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hk := norm_kap_le hθ ((n : ℝ) / 2)
    have hk0 := norm_nonneg (kap θ ((n : ℝ) / 2))
    have hk2 : ‖kap θ ((n : ℝ) / 2)‖ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hk0 hk 2
    rw [hD, norm_mul, mul_pow]
    by_cases hn : 2 * T₀ < |(n : ℝ)|
    · rw [if_pos hn]
      have hne : (n : ℝ) / 2 ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at habs
        linarith
      have hk' := norm_kap_le' θ hne
      rw [habs] at hk'
      have hk3 : ‖kap θ ((n : ℝ) / 2)‖ ^ 2 ≤ 16 / (n : ℝ) ^ 2 := by
        calc ‖kap θ ((n : ℝ) / 2)‖ ^ 2 ≤ (2 / (|(n : ℝ)| / 2)) ^ 2 := pow_le_pow_left₀ hk0 hk' 2
          _ = 16 / (n : ℝ) ^ 2 := by
            rw [div_pow, div_pow, sq_abs]
            field_simp
            norm_num
      have t1 : 0 ≤ B₁ * ‖kap θ ((n : ℝ) / 2)‖ ^ 2 := by positivity
      have t2 : 0 ≤ B₂ * θ ^ 2 * (1 / (1 + |(n : ℝ)| / 2) ^ 2) := by positivity
      calc ‖D ((n : ℝ) / 2)‖ ^ 2 * ‖kap θ ((n : ℝ) / 2)‖ ^ 2
          ≤ B₃ * (16 / (n : ℝ) ^ 2) := mul_le_mul (h₂ _) hk3 (by positivity) hB₃
        _ ≤ _ := by linarith
    · rw [if_neg hn, mul_zero, add_zero]
      have hξ : |(n : ℝ) / 2| ≤ T₀ := by
        rw [habs]
        linarith [not_lt.mp hn]
      have hd := h₁ _ hξ
      rw [habs] at hd
      have hρ : 0 ≤ B₂ / (1 + |(n : ℝ)| / 2) ^ 2 := by positivity
      calc ‖D ((n : ℝ) / 2)‖ ^ 2 * ‖kap θ ((n : ℝ) / 2)‖ ^ 2
          ≤ (B₁ + B₂ / (1 + |(n : ℝ)| / 2) ^ 2) * ‖kap θ ((n : ℝ) / 2)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = B₁ * ‖kap θ ((n : ℝ) / 2)‖ ^ 2 +
              B₂ / (1 + |(n : ℝ)| / 2) ^ 2 * ‖kap θ ((n : ℝ) / 2)‖ ^ 2 := by ring
        _ ≤ B₁ * ‖kap θ ((n : ℝ) / 2)‖ ^ 2 + B₂ / (1 + |(n : ℝ)| / 2) ^ 2 * θ ^ 2 := by
            gcongr
        _ = _ := by ring
  -- finite sums
  have hsum : ∀ s : Finset ℤ, ∑ n ∈ s, ‖wtr a θ ((n : ℝ) / 2)‖ ^ 2 / (4 * Real.pi) ^ 2 ≤
      (B₁ * (4 * Real.pi * θ) + B₂ * θ ^ 2 * 8 + B₃ * (32 / T₀)) / (4 * Real.pi) ^ 2 := by
    intro s
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hkap : ∑ n ∈ s, ‖kap θ ((n : ℝ) / 2)‖ ^ 2 ≤ 4 * Real.pi * θ := by
      have h := sum_le_hasSum s (fun n _ => by positivity) P0
      rw [← Finset.sum_div, div_le_iff₀ (by positivity)] at h
      calc _ ≤ (4 * Real.pi)⁻¹ * θ * (4 * Real.pi) ^ 2 := h
        _ = 4 * Real.pi * θ := by
          field_simp
    calc ∑ n ∈ s, ‖wtr a θ ((n : ℝ) / 2)‖ ^ 2
        ≤ ∑ n ∈ s, (B₁ * ‖kap θ ((n : ℝ) / 2)‖ ^ 2 +
            B₂ * θ ^ 2 * (1 / (1 + |(n : ℝ)| / 2) ^ 2) +
            B₃ * (if 2 * T₀ < |(n : ℝ)| then 16 / (n : ℝ) ^ 2 else 0)) :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = B₁ * ∑ n ∈ s, ‖kap θ ((n : ℝ) / 2)‖ ^ 2 +
            B₂ * θ ^ 2 * ∑ n ∈ s, 1 / (1 + |(n : ℝ)| / 2) ^ 2 +
            B₃ * ∑ n ∈ s, (if 2 * T₀ < |(n : ℝ)| then 16 / (n : ℝ) ^ 2 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
      _ ≤ B₁ * (4 * Real.pi * θ) + B₂ * θ ^ 2 * 8 + B₃ * (32 / T₀) := by
          have := sum_rho_le s
          have := sum_tail_le hT₀ s
          gcongr
  have hfin := hasSum_le_of_sum_le P hsum
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  rw [inv_mul_le_iff₀ h4] at hfin
  have hsimp : 4 * Real.pi * ((B₁ * (4 * Real.pi * θ) + B₂ * θ ^ 2 * 8 + B₃ * (32 / T₀)) /
      (4 * Real.pi) ^ 2) = θ * B₁ + (B₂ * θ ^ 2 * 8 + B₃ * (32 / T₀)) / (4 * Real.pi) := by
    field_simp
    ring
  rw [hsimp] at hfin
  have h8 : (B₂ * θ ^ 2 * 8 + B₃ * (32 / T₀)) / (4 * Real.pi) ≤ θ ^ 2 * B₂ + 3 * B₃ / T₀ := by
    rw [div_le_iff₀ h4]
    have e1 : 0 ≤ B₂ * θ ^ 2 := by positivity
    have e2 : 0 ≤ B₃ / T₀ := by positivity
    have e3 : B₃ * (32 / T₀) = 32 * (B₃ / T₀) := by ring
    have e4 : 3 * B₃ / T₀ = 3 * (B₃ / T₀) := by ring
    rw [e3, e4]
    nlinarith
  linarith

end parseval

end

end Goldbach.DSBox
