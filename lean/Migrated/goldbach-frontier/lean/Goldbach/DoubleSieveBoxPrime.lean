import Goldbach.DoubleSieveBoxChain

/-!
# Double sieve, module B, stage 1: prime polynomials on dyadic intervals (PLAN §2.6, Step 1)

`TwistBound K` is the conclusion of Lemma T (`ds_twisted_prefix`) with constant `K`. From it, for
`2 ≤ a ≤ b ≤ 2a`, every character `χ` mod `q` and every real `ξ`:

* `primePoly_bound`:
  `|Σ_{a < p ≤ b} χ(p) p^{-iξ} - [χ = 1] ∫_a^b t^{-iξ} dt / log t| ≤ (9K + 5) √a log²(4 q a (|ξ| + 2))`
  (Abel summation with the weight `1 / log t`; the main terms match by one integration by parts;
  prime powers by `ψ - θ ≤ 2 √x log x`);
* `norm_mainInt_le`: `|∫_a^b t^{-iξ} dt / log t| ≤ 21 a / (1 + |ξ|)` (the same integration by parts).
-/

open MeasureTheory Finset

namespace Goldbach.DSBox

noncomputable section

/-- The conclusion of Lemma T (`ds_twisted_prefix`) with constant `K`. -/
def TwistBound (K : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ u : ℝ), 2 ≤ u →
    ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) *
          (n : ℂ) ^ (-(τ * Complex.I))) -
        (if χ = 1 then (u : ℂ) ^ (1 - τ * Complex.I) / (1 - τ * Complex.I) else 0)‖ ≤
      K * Real.sqrt u * Real.log (2 * q * u * (|τ| + 2)) ^ 2

/-- `t^{-iξ}` as a complex power. -/
theorem osc_log_eq_cpow (ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    osc ξ (Real.log t) = (t : ℂ) ^ (-(ξ * Complex.I)) := by
  unfold osc
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log ht.le]
  congr 1
  push_cast
  ring

/-! ### The weight `1 / log t` and the main term -/

/-- The derivative of `gl`. -/
def gl' (t : ℝ) : ℂ := ((-(t⁻¹) / (Real.log t) ^ 2 : ℝ) : ℂ)

theorem hasDerivAt_gl {t : ℝ} (ht : 1 < t) : HasDerivAt gl (gl' t) t := by
  have h0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  exact ((Real.hasDerivAt_log h0).inv hl).ofReal_comp

theorem continuousOn_gl' {a b : ℝ} (ha : 1 < a) : ContinuousOn gl' (Set.Icc a b) := by
  unfold gl'
  apply Complex.continuous_ofReal.comp_continuousOn
  apply ContinuousOn.div
  · exact (continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [ht.1]).neg
  · exact (Real.continuousOn_log.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [ht.1]).pow 2
  · intro t ht
    exact pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'

theorem log_two_ge : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

theorem norm_gl_le_two {t : ℝ} (ht : 2 ≤ t) : ‖gl t‖ ≤ 3 / 2 := by
  have h := norm_gl_le (a := 2) (by norm_num) ht
  have h2 := log_two_ge
  have h3 : (Real.log 2)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

theorem norm_gl'_le {a t : ℝ} (ha : 2 ≤ a) (ht : a ≤ t) : ‖gl' t‖ ≤ 9 / 4 / a := by
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < a := by linarith
  have hl2 := log_two_ge
  have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith)
  have hl0 : 0 < Real.log t := by linarith
  unfold gl'
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (inv_pos.mpr ht0),
    abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) ha0]
  have h1 : t⁻¹ * a ≤ 1 := by
    rw [inv_mul_le_iff₀ ht0]
    linarith
  have h2 : (4 : ℝ) / 9 ≤ Real.log t ^ 2 := by nlinarith
  nlinarith

/-- The primitive of `t^{-iξ}`. -/
def mm (ξ t : ℝ) : ℂ := (t : ℂ) ^ (-(ξ * Complex.I) + 1) / (-(ξ * Complex.I) + 1)

theorem hasDerivAt_mm (ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mm ξ) ((t : ℂ) ^ (-(ξ * Complex.I))) t :=
  hasDerivAt_ofReal_cpow_const' ht.ne' (by
    intro h
    have h2 := congrArg Complex.re h
    simp at h2)

theorem norm_mm_le (ξ : ℝ) {t : ℝ} (ht : 0 < t) : ‖mm ξ t‖ ≤ 2 * t / (1 + |ξ|) := by
  unfold mm
  have hre : (-((ξ : ℂ) * Complex.I) + 1).re = 1 := by simp
  have him : (-((ξ : ℂ) * Complex.I) + 1).im = -ξ := by simp
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre, Real.rpow_one]
  have hden : (1 + |ξ|) / 2 ≤ ‖-((ξ : ℂ) * Complex.I) + 1‖ := by
    have h1 := Complex.abs_re_le_norm (-((ξ : ℂ) * Complex.I) + 1)
    have h2 := Complex.abs_im_le_norm (-((ξ : ℂ) * Complex.I) + 1)
    rw [hre, abs_one] at h1
    rw [him, abs_neg] at h2
    linarith
  have hpos : 0 < (1 + |ξ|) / 2 := by positivity
  calc t / ‖-((ξ : ℂ) * Complex.I) + 1‖ ≤ t / ((1 + |ξ|) / 2) :=
        div_le_div_of_nonneg_left ht.le hpos hden
    _ = 2 * t / (1 + |ξ|) := by field_simp

theorem continuousOn_mm (ξ : ℝ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (mm ξ) (Set.Icc a b) :=
  fun _ ht => (hasDerivAt_mm ξ (ha.trans_le ht.1)).continuousAt.continuousWithinAt

/-- Integration by parts for the main term. -/
theorem mainInt_eq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (ξ : ℝ) :
    mainInt a b ξ = gl b * mm ξ b - gl a * mm ξ a - ∫ t in a..b, gl' t * mm ξ t := by
  have ha0 : 0 < a := by linarith
  have hcpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(ξ * Complex.I))) (Set.Icc a b) := by
    intro t ht
    have ht0 : 0 < t := ha0.trans_le ht.1
    refine ContinuousAt.continuousWithinAt ?_
    exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht0.ne'))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := gl) (u' := gl') (v := mm ξ) (v' := fun t => (t : ℂ) ^ (-(ξ * Complex.I)))
    (fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      exact hasDerivAt_gl (lt_of_lt_of_le ha ht.1))
    (fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      exact hasDerivAt_mm ξ (ha0.trans_le ht.1))
    ((continuousOn_gl' ha).intervalIntegrable_of_Icc hab)
    (hcpow.intervalIntegrable_of_Icc hab)
  rw [← h]
  unfold mainInt
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hab] at ht
  rw [osc_log_eq_cpow ξ (ha0.trans_le ht.1)]

/-- The main term decays in the twist. -/
theorem norm_mainInt_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (ξ : ℝ) :
    ‖mainInt a b ξ‖ ≤ 21 * a / (1 + |ξ|) := by
  have ha0 : 0 < a := by linarith
  have hr : 0 < 1 + |ξ| := by positivity
  rw [mainInt_eq (by linarith) hab]
  have hm : ∀ t, a ≤ t → t ≤ b → ‖mm ξ t‖ ≤ 4 * a / (1 + |ξ|) := by
    intro t h1 h2
    refine (norm_mm_le ξ (by linarith)).trans ?_
    apply div_le_div_of_nonneg_right _ hr.le
    linarith
  have h1 : ‖gl b * mm ξ b‖ ≤ 3 / 2 * (4 * a / (1 + |ξ|)) := by
    rw [norm_mul]
    exact mul_le_mul (norm_gl_le_two (by linarith)) (hm b hab le_rfl) (norm_nonneg _) (by norm_num)
  have h2 : ‖gl a * mm ξ a‖ ≤ 3 / 2 * (4 * a / (1 + |ξ|)) := by
    rw [norm_mul]
    exact mul_le_mul (norm_gl_le_two ha) (hm a le_rfl hab) (norm_nonneg _) (by norm_num)
  have h3 : ‖∫ t in a..b, gl' t * mm ξ t‖ ≤ 9 / 4 / a * (4 * a / (1 + |ξ|)) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le hab] at ht
    rw [norm_mul]
    exact mul_le_mul (norm_gl'_le ha ht.1.le) (hm t ht.1.le ht.2) (norm_nonneg _) (by positivity)
  rw [abs_of_nonneg (show (0 : ℝ) ≤ b - a by linarith)] at h3
  have h4 : 9 / 4 / a * (4 * a / (1 + |ξ|)) * (b - a) ≤ 9 * a / (1 + |ξ|) := by
    have e : 9 / 4 / a * (4 * a / (1 + |ξ|)) * (b - a) = 9 * (b - a) / (1 + |ξ|) := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ hr.le
    linarith
  have h5 : 3 / 2 * (4 * a / (1 + |ξ|)) = 6 * a / (1 + |ξ|) := by ring
  rw [h5] at h1 h2
  calc ‖gl b * mm ξ b - gl a * mm ξ a - ∫ t in a..b, gl' t * mm ξ t‖
      ≤ ‖gl b * mm ξ b‖ + ‖gl a * mm ξ a‖ + ‖∫ t in a..b, gl' t * mm ξ t‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 6 * a / (1 + |ξ|) + 6 * a / (1 + |ξ|) + 9 * a / (1 + |ξ|) := by linarith
    _ = 21 * a / (1 + |ξ|) := by ring

/-! ### Abel summation -/

variable {q : ℕ}

/-- The coefficients of Lemma T. -/
def tws (χ : DirichletCharacter ℂ q) (ξ : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(ξ * Complex.I))

theorem tws_zero (χ : DirichletCharacter ℂ q) (ξ : ℝ) : tws χ ξ 0 = 0 := by
  simp [tws]

theorem sum_tws_Icc_zero (χ : DirichletCharacter ℂ q) (ξ : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, tws χ ξ k = ∑ k ∈ Finset.Icc 1 N, tws χ ξ k := by
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
  · rw [Finset.mem_Icc] at hk ⊢
    exact ⟨Nat.zero_le _, hk.2⟩
  · rw [Finset.mem_Icc] at hk hk'
    have : k = 0 := by omega
    rw [this, tws_zero]

theorem norm_tws_le (χ : DirichletCharacter ℂ q) (ξ : ℝ) (n : ℕ) :
    ‖tws χ ξ n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tws]
  · unfold tws
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos hn]
    have hre : (-((ξ : ℂ) * Complex.I)).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod q)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _)
            ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n := mul_one _

/-- The logarithm in Lemma T is monotone in `u`, and nonnegative. -/
theorem bigLog_le [NeZero q] (ξ : ℝ) {a t : ℝ} (ht : 2 ≤ t) (hta : t ≤ 2 * a) :
    0 ≤ Real.log (2 * q * t * (|ξ| + 2)) ∧
      Real.log (2 * q * t * (|ξ| + 2)) ≤ Real.log (4 * q * a * (|ξ| + 2)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hξ := abs_nonneg ξ
  have h1 : (1 : ℝ) ≤ 2 * q * t * (|ξ| + 2) := by
    have : (2 : ℝ) ≤ q * t := by nlinarith
    nlinarith
  refine ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) ?_⟩
  have h2 : (0 : ℝ) ≤ 2 * q * (|ξ| + 2) := by positivity
  nlinarith

/-- The error term of Lemma T on `[2, 2a]`. -/
theorem twist_error {K : ℝ} (hK : 0 < K) (hT : TwistBound K) [NeZero q]
    (χ : DirichletCharacter ℂ q) (ξ : ℝ) {a t : ℝ} (ht : 2 ≤ t) (hta : t ≤ 2 * a) :
    ‖(∑ k ∈ Finset.Icc 0 ⌊t⌋₊, tws χ ξ k) - (if χ = 1 then (1 : ℂ) else 0) * mm ξ t‖ ≤
      K * Real.sqrt (2 * a) * Real.log (4 * q * a * (|ξ| + 2)) ^ 2 := by
  have h := hT q χ ξ t ht
  have e1 : (if χ = 1 then (t : ℂ) ^ (1 - ξ * Complex.I) / (1 - ξ * Complex.I) else 0) =
      (if χ = 1 then (1 : ℂ) else 0) * mm ξ t := by
    unfold mm
    rw [neg_add_eq_sub]
    split_ifs <;> simp
  rw [e1] at h
  rw [sum_tws_Icc_zero]
  refine h.trans ?_
  obtain ⟨hL0, hL⟩ := bigLog_le (q := q) ξ ht hta
  have hsq : Real.sqrt t ≤ Real.sqrt (2 * a) := Real.sqrt_le_sqrt hta
  have hpow : Real.log (2 * q * t * (|ξ| + 2)) ^ 2 ≤ Real.log (4 * q * a * (|ξ| + 2)) ^ 2 :=
    pow_le_pow_left₀ hL0 hL 2
  calc K * Real.sqrt t * Real.log (2 * q * t * (|ξ| + 2)) ^ 2
      ≤ K * Real.sqrt (2 * a) * Real.log (4 * q * a * (|ξ| + 2)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq hK.le) hpow (by positivity) (by positivity)

/-- Abel summation with the weight `1 / log t`, main term subtracted. -/
theorem abel_error {K : ℝ} (hK : 0 < K) (hT : TwistBound K) [NeZero q]
    (χ : DirichletCharacter ℂ q) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (ξ : ℝ) :
    ‖(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, gl k * tws χ ξ k) -
        (if χ = 1 then (1 : ℂ) else 0) * mainInt a b ξ‖ ≤
      6 * (K * Real.sqrt (2 * a) * Real.log (4 * q * a * (|ξ| + 2)) ^ 2) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  set δ : ℂ := if χ = 1 then (1 : ℂ) else 0 with hδ
  set E : ℝ := K * Real.sqrt (2 * a) * Real.log (4 * q * a * (|ξ| + 2)) ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  set S : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, tws χ ξ k with hS
  have hR : ∀ t, a ≤ t → t ≤ b → ‖S t - δ * mm ξ t‖ ≤ E := fun t h1 h2 =>
    twist_error hK hT χ ξ (by linarith) (by linarith)
  -- Abel summation
  have hdint : IntegrableOn (deriv gl) (Set.Icc a b) := by
    refine ((continuousOn_gl' ha1).integrableOn_Icc (μ := volume)).congr_fun (fun t ht => ?_)
      measurableSet_Icc
    exact (hasDerivAt_gl (lt_of_lt_of_le ha1 ht.1)).deriv.symm
  have habel := sum_mul_eq_sub_sub_integral_mul (tws χ ξ) (f := gl) ha0.le hab
    (fun t ht => (hasDerivAt_gl (lt_of_lt_of_le ha1 ht.1)).differentiableAt) hdint
  have hmain := mainInt_eq ha1 hab ξ
  -- the two integrals
  have hi1 : IntegrableOn (fun t => gl' t * S t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (tws χ ξ) ha0.le
      ((continuousOn_gl' ha1).integrableOn_Icc (μ := volume))).mono_set Set.Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun t => gl' t * mm ξ t) (Set.Ioc a b) :=
    (((continuousOn_gl' ha1).mul (continuousOn_mm ξ ha0)).integrableOn_Icc
      (μ := volume)).mono_set Set.Ioc_subset_Icc_self
  have hderiv : ∫ t in Set.Ioc a b, deriv gl t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, tws χ ξ k =
      ∫ t in Set.Ioc a b, gl' t * S t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp only [hS]
      rw [(hasDerivAt_gl (lt_of_lt_of_le ha1 ht.1.le)).deriv]
  have hkey : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, gl k * tws χ ξ k) - δ * mainInt a b ξ =
      gl b * (S b - δ * mm ξ b) - gl a * (S a - δ * mm ξ a) -
        ∫ t in Set.Ioc a b, gl' t * (S t - δ * mm ξ t) := by
    have hsplit : ∫ t in Set.Ioc a b, gl' t * (S t - δ * mm ξ t) =
        (∫ t in Set.Ioc a b, gl' t * S t) - δ * ∫ t in Set.Ioc a b, gl' t * mm ξ t := by
      rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul δ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only
      ring
    rw [hsplit, habel, hmain, hderiv, intervalIntegral.integral_of_le hab]
    simp only [hS]
    ring
  rw [hkey]
  have hl2 := log_two_ge
  have t1 : ‖gl b * (S b - δ * mm ξ b)‖ ≤ 3 / 2 * E := by
    rw [norm_mul]
    exact mul_le_mul (norm_gl_le_two (by linarith)) (hR b hab le_rfl) (norm_nonneg _) (by norm_num)
  have t2 : ‖gl a * (S a - δ * mm ξ a)‖ ≤ 3 / 2 * E := by
    rw [norm_mul]
    exact mul_le_mul (norm_gl_le_two ha) (hR a le_rfl hab) (norm_nonneg _) (by norm_num)
  have t3 : ‖∫ t in Set.Ioc a b, gl' t * (S t - δ * mm ξ t)‖ ≤ 9 / 4 * E := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc a b)
      (C := 9 / 4 / a * E) (f := fun t => gl' t * (S t - δ * mm ξ t)) (by simp)
      (fun t ht => by
        rw [norm_mul]
        exact mul_le_mul (norm_gl'_le ha ht.1.le) (hR t ht.1.le ht.2) (norm_nonneg _)
          (by positivity))
    rw [Real.volume_real_Ioc_of_le hab] at h
    refine h.trans ?_
    have e : 9 / 4 / a * E * (b - a) = 9 / 4 * E * ((b - a) / a) := by
      field_simp
    rw [e]
    have hba : (b - a) / a ≤ 1 := by
      rw [div_le_one ha0]
      linarith
    calc 9 / 4 * E * ((b - a) / a) ≤ 9 / 4 * E * 1 :=
          mul_le_mul_of_nonneg_left hba (by positivity)
      _ = 9 / 4 * E := mul_one _
  calc ‖gl b * (S b - δ * mm ξ b) - gl a * (S a - δ * mm ξ a) -
        ∫ t in Set.Ioc a b, gl' t * (S t - δ * mm ξ t)‖
      ≤ ‖gl b * (S b - δ * mm ξ b)‖ + ‖gl a * (S a - δ * mm ξ a)‖ +
          ‖∫ t in Set.Ioc a b, gl' t * (S t - δ * mm ξ t)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 3 / 2 * E + 3 / 2 * E + 9 / 4 * E := by linarith
    _ ≤ 6 * E := by linarith

/-! ### From `Λ` to primes -/

theorem mem_Ioc_floor {a b : ℝ} (ha : 0 ≤ a) {k : ℕ} :
    k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ↔ a < (k : ℝ) ∧ k ≤ ⌊b⌋₊ := by
  rw [Finset.mem_Ioc, Nat.floor_lt ha]

theorem primesIn_eq_filter {a b : ℝ} (ha : 0 ≤ a) :
    primesIn a b = (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
  ext p
  rw [Finset.mem_filter, mem_Ioc_floor ha, mem_primesIn]
  constructor
  · rintro ⟨hp, h1, h2⟩
    exact ⟨⟨h1, (Nat.le_floor_iff' hp.ne_zero).mpr h2⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨hp, h1, (Nat.le_floor_iff' hp.ne_zero).mp h2⟩

/-- The prime polynomial is the `Λ`-sum with weight `1 / log`, up to the prime powers. -/
theorem primePoly_eq (χ : DirichletCharacter ℂ q) {a b : ℝ} (ha : 2 ≤ a) (ξ : ℝ) :
    ‖primePoly χ a b ξ - ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, gl k * tws χ ξ k‖ ≤
      3 / 2 * (Chebyshev.psi b - Chebyshev.theta b) := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) Nat.Prime
    (fun k => gl k * tws χ ξ k)]
  have hprime : primePoly χ a b ξ =
      ∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, gl k * tws χ ξ k := by
    unfold primePoly
    rw [primesIn_eq_filter ha0]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp1, hpp⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    unfold tws gl
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpp, osc_log_eq_cpow ξ hp0]
    have e : (((Real.log (p : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hlog, Complex.ofReal_one]
    calc χ (p : ZMod q) * ((p : ℝ) : ℂ) ^ (-(ξ * Complex.I))
        = ((((Real.log (p : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ)) *
            (χ (p : ZMod q) * ((p : ℝ) : ℂ) ^ (-(ξ * Complex.I))) := by rw [e, one_mul]
      _ = _ := by
          push_cast
          ring
  rw [hprime, sub_add_cancel_left, norm_neg]
  have hsum : Chebyshev.psi b - Chebyshev.theta b =
      ∑ n ∈ (Finset.Ioc 0 ⌊b⌋₊).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n :=
    Chebyshev.psi_sub_theta_eq_sum_not_prime b
  rw [hsum, Finset.mul_sum]
  calc ‖∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => ¬ k.Prime), gl k * tws χ ξ k‖
      ≤ ∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => ¬ k.Prime), ‖gl k * tws χ ξ k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => ¬ k.Prime),
          3 / 2 * ArithmeticFunction.vonMangoldt k := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk1, _⟩ := Finset.mem_filter.mp hk
        have hk2 : (2 : ℝ) ≤ k := by
          have := ((mem_Ioc_floor ha0).mp hk1).1
          linarith
        rw [norm_mul]
        exact mul_le_mul (norm_gl_le_two hk2) (norm_tws_le χ ξ k) (norm_nonneg _) (by norm_num)
    _ ≤ ∑ k ∈ (Finset.Ioc 0 ⌊b⌋₊).filter (fun k => ¬ k.Prime),
          3 / 2 * ArithmeticFunction.vonMangoldt k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
          (fun k _ _ => mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg)
        rw [Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
        exact ⟨⟨by omega, hk.1.2⟩, hk.2⟩

/-- **Step 1.** Prime polynomials on a dyadic interval. -/
theorem primePoly_bound {K : ℝ} (hK : 0 < K) (hT : TwistBound K) [NeZero q]
    (χ : DirichletCharacter ℂ q) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (ξ : ℝ) :
    ‖primePoly χ a b ξ - (if χ = 1 then (1 : ℂ) else 0) * mainInt a b ξ‖ ≤
      (9 * K + 5) * Real.sqrt a * Real.log (4 * q * a * (|ξ| + 2)) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hξ := abs_nonneg ξ
  set Lg : ℝ := Real.log (4 * q * a * (|ξ| + 2)) with hLg
  have h1 := primePoly_eq χ (b := b) ha ξ
  have h2 := abel_error hK hT χ ha hab hb ξ
  have h3 := Chebyshev.psi_sub_theta_le (x := b) (by linarith)
  -- size of the logarithm
  have harg : 2 * a ≤ 4 * q * a * (|ξ| + 2) := by
    have : (1 : ℝ) ≤ q * (|ξ| + 2) := by nlinarith
    nlinarith
  have hLg1 : Real.log (2 * a) ≤ Lg := Real.log_le_log (by linarith) harg
  have hLb : Real.log b ≤ Lg := (Real.log_le_log (by linarith) hb).trans hLg1
  have hl4 : (1 : ℝ) ≤ Real.log (2 * a) := by
    have h4 : Real.log 4 ≤ Real.log (2 * a) := Real.log_le_log (by norm_num) (by linarith)
    have e4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := log_two_ge
    linarith
  have hLg1' : 1 ≤ Lg := hl4.trans hLg1
  have hLgsq : Lg ≤ Lg ^ 2 := by nlinarith
  -- square roots
  have hsq2 : Real.sqrt (2 * a) ≤ 3 / 2 * Real.sqrt a := by
    rw [Real.sqrt_mul (by norm_num) a]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg a)
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsqb : Real.sqrt b ≤ 3 / 2 * Real.sqrt a := (Real.sqrt_le_sqrt hb).trans hsq2
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hLb0 : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  -- the prime powers
  have h4 : 3 / 2 * (Chebyshev.psi b - Chebyshev.theta b) ≤ 5 * Real.sqrt a * Lg ^ 2 := by
    calc 3 / 2 * (Chebyshev.psi b - Chebyshev.theta b)
        ≤ 3 / 2 * (2 * Real.sqrt b * Real.log b) := by linarith
      _ ≤ 3 / 2 * (2 * (3 / 2 * Real.sqrt a) * Lg) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul (by linarith) hLb hLb0 (by positivity)
      _ = 9 / 2 * Real.sqrt a * Lg := by ring
      _ ≤ 5 * Real.sqrt a * Lg ^ 2 := by
          have : 0 ≤ Real.sqrt a * Lg := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hLgsq hsa]
  -- Abel
  have h5 : 6 * (K * Real.sqrt (2 * a) * Lg ^ 2) ≤ 9 * K * Real.sqrt a * Lg ^ 2 := by
    have hpos : 0 ≤ K * Lg ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq2 hpos]
  have e : primePoly χ a b ξ - (if χ = 1 then (1 : ℂ) else 0) * mainInt a b ξ =
      (primePoly χ a b ξ - ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, gl k * tws χ ξ k) +
      ((∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, gl k * tws χ ξ k) -
        (if χ = 1 then (1 : ℂ) else 0) * mainInt a b ξ) := by ring
  rw [e]
  calc _ ≤ ‖primePoly χ a b ξ - ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, gl k * tws χ ξ k‖ +
        ‖(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, gl k * tws χ ξ k) -
          (if χ = 1 then (1 : ℂ) else 0) * mainInt a b ξ‖ := norm_add_le _ _
    _ ≤ 5 * Real.sqrt a * Lg ^ 2 + 9 * K * Real.sqrt a * Lg ^ 2 := by linarith
    _ = (9 * K + 5) * Real.sqrt a * Lg ^ 2 := by ring

/-- The trivial bound for a prime polynomial. -/
theorem norm_primePoly_le (χ : DirichletCharacter ℂ q) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 * a) (ξ : ℝ) : ‖primePoly χ a b ξ‖ ≤ 2 * a := by
  unfold primePoly
  calc ‖∑ p ∈ primesIn a b, χ (p : ZMod q) * osc ξ (Real.log p)‖
      ≤ ∑ p ∈ primesIn a b, ‖χ (p : ZMod q) * osc ξ (Real.log p)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ primesIn a b, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [norm_mul, norm_osc, mul_one]
        exact DirichletCharacter.norm_le_one χ _
    _ = ((primesIn a b).card : ℝ) := by simp
    _ ≤ b - a + 1 := card_primesIn_le (by linarith) hab
    _ ≤ 2 * a := by linarith

end

end Goldbach.DSBox
