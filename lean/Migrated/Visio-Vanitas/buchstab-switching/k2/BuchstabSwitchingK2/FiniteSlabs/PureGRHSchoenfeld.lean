import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import BuchstabSwitchingK2.FiniteSlabs.PureGRHHadamard
import BuchstabSwitchingK2.FiniteSlabs.PureGRHRvM

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-GRH Schoenfeld-Scale Chebyshev `ψ(x)` Bound (`PureGRHSchoenfeld.lean`)

Derives directly from `CitedPremises.UpstreamGRHPremise` (via `PureGRHHadamard` and
`PureGRHRvM`, with zero external zero-counting or Schoenfeld premises):

```lean
theorem abs_chebyshev_psi_sub_le_schoenfeld_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ x : ℝ, Real.exp 19 ≤ x →
      |Chebyshev.psi x - x| ≤
        (199 / 5000 : ℝ) * Real.sqrt x * (Real.log x) ^ 2
```

This matches `PsiSchoenfeldBound19` definitionally.

## Architecture
1. **Differenced Cesàro Zero-Weight Bounds**: for `0 < x₁ < x₂` and any critical-line zero
   `ρ` (`ρ.re = 1 / 2`), bounds `‖((x₂ : ℂ)^(ρ + 1) - (x₁ : ℂ)^(ρ + 1)) / (ρ * (ρ + 1))‖`
   simultaneously by FTC (`(x₂ - x₁) * √x₂ / √(1/4 + γ²)`) and by the triangle inequality
   (`(x₂ - x₁) * √x₂ * (T_cut / γ²)` with `T_cut = 2 * x₂ / (x₂ - x₁)`).
2. **Finite Zero-Sum Bound from `PureGRHHadamard` + `PureGRHRvM`**: splits any finite set of
   critical-line zeros at `|γ| ≤ 22` (bounded via `hadamard_zero_sum_94_le`) and `|γ| > 22`
   (bounded by Fubini/FTC on `[22, T_cut]` and `[T_cut, M]` against `riemannVonMangoldt_upper`,
   sending `M → ∞`).
3. **Differenced Cesàro Contour Shift**: shifts the Mellin–Perron vertical integral for `ψ₁`
   from `Re(s) = 3/2` to `Re(s) = -1/2` at shared good heights `goodT hRH M` (`M → ∞`),
   evaluating at `x = 1` (to bound `‖res0Zeta‖ ≤ 38`) and differencing `x₂` minus `x₁`.
4. **Unsmoothing at `h = 6 * √x`**: applies `cesaroPsi1_diff_bounds` to `(x, x + h)` and
   `(x - h, x)` for all `x ≥ exp 19`, closing the resulting quadratic polynomial in `u = log x`
   uniformly for all `u ≥ 19`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Filter Topology MeasureTheory Metric Set
open scoped BigOperators ArithmeticFunction.vonMangoldt

noncomputable section

/-! ## Section 1: Elementary Real & Logarithmic Bounds -/

private lemma log_22_le : Real.log 22 ≤ 3120 / 1000 := by
  have hpow : (22 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
  have hlog : Real.log ((22 : ℝ) ^ (2 : ℕ)) ≤ Real.log ((2 : ℝ) ^ (9 : ℕ)) :=
    Real.log_le_log (by norm_num) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [Real.log_two_lt_d9]

private lemma log_3_ge : (10985 / 10000 : ℝ) ≤ Real.log 3 := by
  have hpow : (2 : ℝ) ^ (19 : ℕ) * (1013 / 1000 : ℝ) ≤ (3 : ℝ) ^ (12 : ℕ) := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ (19 : ℕ) * (1013 / 1000 : ℝ)) ≤ Real.log ((3 : ℝ) ^ (12 : ℕ)) :=
    Real.log_le_log (by norm_num) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have h1013 : (13 / 1013 : ℝ) ≤ Real.log (1013 / 1000 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1013 / 1000 by norm_num)
    linarith
  linarith [Real.log_two_gt_d9]

private lemma exp_19_ge_13359_sq : (13359 : ℝ) ^ (2 : ℕ) ≤ Real.exp 19 := by
  have he1 : (67957 / 25000 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have h19 : Real.exp 19 = (Real.exp 1) ^ (19 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h19]
  calc (13359 : ℝ) ^ (2 : ℕ) ≤ (67957 / 25000 : ℝ) ^ (19 : ℕ) := by norm_num
    _ ≤ (Real.exp 1) ^ (19 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 19

private lemma sqrt_ge_13359_of_exp_19 {x : ℝ} (hx : Real.exp 19 ≤ x) :
    (13359 : ℝ) ≤ Real.sqrt x := by
  have hx_pos : 0 ≤ x := le_trans (Real.exp_pos 19).le hx
  rw [Real.le_sqrt (by norm_num) hx_pos]
  linarith [exp_19_ge_13359_sq]

private lemma hadamard_ratio_low_le {γ : ℝ} (hγ : |γ| ≤ 22) :
    (9 / 4 + γ ^ 2) / Real.sqrt (1 / 4 + γ ^ 2) ≤ 221 / 10 := by
  have hden_pos : 0 < Real.sqrt (1 / 4 + γ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hden_pos]
  have ht0 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have ht484 : γ ^ 2 ≤ 484 := by
    have hsq : |γ| ^ 2 ≤ 22 ^ 2 := pow_le_pow_left₀ (abs_nonneg γ) hγ 2
    rw [sq_abs] at hsq; linarith
  have hsq_le : (9 / 4 + γ ^ 2) ^ 2 ≤ ((221 / 10 : ℝ) * Real.sqrt (1 / 4 + γ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht484) ht0]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 221 / 10 by norm_num) hden_pos.le]

/-! ## Section 2: Differenced Cesàro Zero-Weight Bounds -/

private def diffWeightCesaro (x₁ x₂ : ℝ) (s : ℂ) : ℂ :=
  ((x₂ : ℂ) ^ (s + 1) - (x₁ : ℂ) ^ (s + 1)) / (s * (s + 1))

private lemma hasDerivAt_ofReal_cpow_add_one {t : ℝ} (ht : 0 < t) (ρ : ℂ) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ (ρ + 1)) ((ρ + 1) * (t : ℂ) ^ ρ) t := by
  have hlog : HasDerivAt (fun u : ℝ => ((Real.log u : ℝ) : ℂ)) (((t⁻¹ : ℝ) : ℂ)) t :=
    (Real.hasDerivAt_log ht.ne').ofReal_comp
  have hmul : HasDerivAt (fun u : ℝ => (ρ + 1) * ((Real.log u : ℝ) : ℂ))
      ((ρ + 1) * ((t⁻¹ : ℝ) : ℂ)) t :=
    hlog.const_mul (ρ + 1)
  have hexp : HasDerivAt (fun u : ℝ => Complex.exp ((ρ + 1) * ((Real.log u : ℝ) : ℂ)))
      (Complex.exp ((ρ + 1) * ((Real.log t : ℝ) : ℂ)) * ((ρ + 1) * ((t⁻¹ : ℝ) : ℂ))) t :=
    hmul.cexp
  have hev : (fun u : ℝ => (u : ℂ) ^ (ρ + 1)) =ᶠ[𝓝 t]
      (fun u : ℝ => Complex.exp ((ρ + 1) * ((Real.log u : ℝ) : ℂ))) := by
    filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds ht] with u hu
    have hu_pos : 0 < u := hu
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
      ← Complex.ofReal_log hu_pos.le, mul_comm]
  have hval : Complex.exp ((ρ + 1) * ((Real.log t : ℝ) : ℂ)) * ((ρ + 1) * ((t⁻¹ : ℝ) : ℂ)) =
      (ρ + 1) * (t : ℂ) ^ ρ := by
    have h1 : Complex.exp ((ρ + 1) * ((Real.log t : ℝ) : ℂ)) = (t : ℂ) ^ (ρ + 1) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
        ← Complex.ofReal_log ht.le, mul_comm]
    rw [h1, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_one]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.ofReal_inv]
    field_simp [ht0]
  exact (hexp.congr_of_eventuallyEq hev).congr_deriv hval

private lemma norm_diffWeightCesaro_le_ftc {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖diffWeightCesaro x₁ x₂ ρ‖ ≤
      (x₂ - x₁) * Real.sqrt x₂ / Real.sqrt (1 / 4 + ρ.im ^ 2) := by
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  have hρ0 : ρ ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hρ1 : ρ + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp [hre]; norm_num)
  have hftc : ∫ t in x₁..x₂, (t : ℂ) ^ ρ =
      ((x₂ : ℂ) ^ (ρ + 1) - (x₁ : ℂ) ^ (ρ + 1)) / (ρ + 1) := by
    have hd : ∀ t ∈ Set.uIcc x₁ x₂,
        HasDerivAt (fun u : ℝ => (u : ℂ) ^ (ρ + 1) / (ρ + 1)) ((t : ℂ) ^ ρ) t := by
      intro t ht
      rw [Set.uIcc_of_le hx₁₂.le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx₁ ht.1
      have h1 := (hasDerivAt_ofReal_cpow_add_one ht_pos ρ).div_const (ρ + 1)
      exact h1.congr_deriv (by field_simp [hρ1])
    have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ ρ) volume x₁ x₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx₁₂.le]
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx₁ ht.1
      exact (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp [ht_pos]))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_div]
  have hint_norm : ‖((x₂ : ℂ) ^ (ρ + 1) - (x₁ : ℂ) ^ (ρ + 1)) / (ρ + 1)‖ ≤
      Real.sqrt x₂ * (x₂ - x₁) := by
    rw [← hftc]
    have hpt : ∀ t ∈ Set.uIoc x₁ x₂, ‖(t : ℂ) ^ ρ‖ ≤ Real.sqrt x₂ := by
      intro t ht
      rw [Set.uIoc_of_le hx₁₂.le] at ht
      have ht_pos : 0 < t := lt_trans hx₁ ht.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt ht.2
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [abs_of_pos (sub_pos.mpr hx₁₂)] at h1
  have hnorm_ρ : ‖ρ‖ = Real.sqrt (1 / 4 + ρ.im ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg ρ), Complex.sq_norm, Complex.normSq_apply, hre]
    congr 1; ring
  have hsplit : diffWeightCesaro x₁ x₂ ρ =
      (((x₂ : ℂ) ^ (ρ + 1) - (x₁ : ℂ) ^ (ρ + 1)) / (ρ + 1)) / ρ := by
    unfold diffWeightCesaro; field_simp [hρ0, hρ1]
  rw [hsplit, norm_div, hnorm_ρ]
  have hden_pos : 0 < Real.sqrt (1 / 4 + ρ.im ^ 2) := Real.sqrt_pos.mpr (by positivity)
  calc ‖((x₂ : ℂ) ^ (ρ + 1) - (x₁ : ℂ) ^ (ρ + 1)) / (ρ + 1)‖ / Real.sqrt (1 / 4 + ρ.im ^ 2)
      ≤ (Real.sqrt x₂ * (x₂ - x₁)) / Real.sqrt (1 / 4 + ρ.im ^ 2) :=
        div_le_div_of_nonneg_right hint_norm hden_pos.le
    _ = (x₂ - x₁) * Real.sqrt x₂ / Real.sqrt (1 / 4 + ρ.im ^ 2) := by ring

private lemma norm_diffWeightCesaro_le_tri {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    {ρ : ℂ} (hre : ρ.re = 1 / 2) (him : ρ.im ≠ 0) :
    ‖diffWeightCesaro x₁ x₂ ρ‖ ≤
      (x₂ - x₁) * Real.sqrt x₂ * ((2 * x₂ / (x₂ - x₁)) / ρ.im ^ 2) := by
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  have hh : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
  have hnum : ‖(x₂ : ℂ) ^ (ρ + 1) - (x₁ : ℂ) ^ (ρ + 1)‖ ≤ 2 * x₂ * Real.sqrt x₂ := by
    have hr : (ρ + 1).re = 3 / 2 := by simp [hre]; norm_num
    have h1 : ‖(x₂ : ℂ) ^ (ρ + 1)‖ = x₂ * Real.sqrt x₂ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₂, hr, Real.sqrt_eq_rpow,
        ← Real.rpow_one_add' hx₂.le (by norm_num)]; norm_num
    have h2 : ‖(x₁ : ℂ) ^ (ρ + 1)‖ ≤ x₂ * Real.sqrt x₂ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₁, hr, Real.sqrt_eq_rpow,
        ← Real.rpow_one_add' hx₂.le (by norm_num),
        show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
      exact Real.rpow_le_rpow hx₁.le hx₁₂.le (by norm_num)
    exact (norm_sub_le _ _).trans (by linarith)
  have hden : ρ.im ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
    rw [norm_mul, ← sq_abs, sq]
    have h1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have h2 : |ρ.im| ≤ ‖ρ + 1‖ := by
      simpa using Complex.abs_im_le_norm (ρ + 1)
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have him_sq_pos : 0 < ρ.im ^ 2 := sq_pos_of_ne_zero him
  unfold diffWeightCesaro
  rw [norm_div]
  calc ‖(x₂ : ℂ) ^ (ρ + 1) - (x₁ : ℂ) ^ (ρ + 1)‖ / ‖ρ * (ρ + 1)‖
      ≤ (2 * x₂ * Real.sqrt x₂) / ρ.im ^ 2 :=
        div_le_div₀ (by positivity) hnum him_sq_pos hden
    _ = (x₂ - x₁) * Real.sqrt x₂ * ((2 * x₂ / (x₂ - x₁)) / ρ.im ^ 2) := by
        field_simp [hh.ne', him_sq_pos.ne']

private lemma norm_diffWeightCesaro_le_min {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    {ρ : ℂ} (hre : ρ.re = 1 / 2) (him : ρ.im ≠ 0) :
    ‖diffWeightCesaro x₁ x₂ ρ‖ ≤
      (x₂ - x₁) * Real.sqrt x₂ *
        min (1 / |ρ.im|) ((2 * x₂ / (x₂ - x₁)) / ρ.im ^ 2) := by
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  have hh_nn : 0 ≤ (x₂ - x₁) * Real.sqrt x₂ := by positivity
  rw [mul_min_of_nonneg _ _ hh_nn]
  refine le_min ?_ (norm_diffWeightCesaro_le_tri hx₁ hx₁₂ hre him)
  have hftc := norm_diffWeightCesaro_le_ftc hx₁ hx₁₂ hre
  have habs_pos : 0 < |ρ.im| := abs_pos.mpr him
  have habs_le : |ρ.im| ≤ Real.sqrt (1 / 4 + ρ.im ^ 2) := by
    rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]; linarith
  calc ‖diffWeightCesaro x₁ x₂ ρ‖
      ≤ (x₂ - x₁) * Real.sqrt x₂ / Real.sqrt (1 / 4 + ρ.im ^ 2) := hftc
    _ ≤ (x₂ - x₁) * Real.sqrt x₂ / |ρ.im| :=
        div_le_div_of_nonneg_left hh_nn habs_pos habs_le
    _ = (x₂ - x₁) * Real.sqrt x₂ * (1 / |ρ.im|) := by ring

/-! ## Section 3: Finite Zero-Sum Bound from `PureGRHHadamard` + `PureGRHRvM` -/

private lemma intervalIntegral_indicator_Ioi {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℝ → ℝ) :
    ∫ t in a..c, Set.indicator (Set.Ioi b) f t = ∫ t in b..c, f t := by
  rw [intervalIntegral.integral_of_le (hab.trans hbc), intervalIntegral.integral_of_le hbc,
    MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have hset : Set.Ioi b ∩ Set.Ioc a c = Set.Ioc b c := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨ht1, _, ht2⟩; exact ⟨ht1, ht2⟩
    · rintro ⟨ht1, ht2⟩; exact ⟨ht1, lt_of_le_of_lt hab ht1, ht2⟩
  rw [hset]

private lemma intervalIntegral_indicator_Ioi_of_ge {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (f : ℝ → ℝ) :
    ∫ t in a..c, Set.indicator (Set.Ioi b) f t = 0 := by
  rw [intervalIntegral.integral_of_le hac,
    MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have hempty : Set.Ioi b ∩ Set.Ioc a c = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, _, h2⟩; linarith
  rw [hempty, Measure.restrict_empty, integral_zero_measure]

private lemma intervalIntegral_indicator_Ioi_of_le {a b c : ℝ} (hba : b ≤ a) (hac : a ≤ c)
    (f : ℝ → ℝ) :
    ∫ t in a..c, Set.indicator (Set.Ioi b) f t = ∫ t in a..c, f t := by
  rw [intervalIntegral.integral_of_le hac,
    MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have hset : Set.Ioi b ∩ Set.Ioc a c = Set.Ioc a c := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨lt_of_le_of_lt hba h.1, h⟩
  rw [hset, ← intervalIntegral.integral_of_le hac]

private lemma intervalIntegrable_sum_fn {α : Type*} [DecidableEq α] (s : Finset α) {a b : ℝ}
    (_hab : a ≤ b) (f : α → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_eq {α : Type*} [DecidableEq α] (s : Finset α) {a b : ℝ}
    (hab : a ≤ b) (f : α → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self _ _))
        (intervalIntegrable_sum_fn s hab f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegrable_indicator_Ioi {a c : ℝ} (hac : a ≤ c) (b : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a c) :
    IntervalIntegrable (Set.indicator (Set.Ioi b) f) volume a c := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac] at hf ⊢
  exact hf.indicator measurableSet_Ioi

private lemma min_inv_eq_integrals {T_cut M γ : ℝ}
    (hT22 : 22 ≤ T_cut) (hTM : T_cut < M) (hγ22 : 22 < γ) (hγM : γ < M) :
    min (1 / γ) (T_cut / γ ^ 2) =
      (∫ t in (22 : ℝ)..T_cut, Set.indicator (Set.Ioi γ) (fun t : ℝ => 1 / t ^ 2) t) +
      (∫ t in T_cut..M, Set.indicator (Set.Ioi γ) (fun t : ℝ => 2 * T_cut / t ^ 3) t) +
      T_cut / M ^ 2 := by
  have hγ_pos : 0 < γ := by linarith
  have hT_pos : 0 < T_cut := by linarith
  have hM_pos : 0 < M := by linarith
  have hint_sq : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      ∫ t in u..v, (1 / t ^ 2 : ℝ) = 1 / u - 1 / v := by
    intro u v hu huv
    have hd : ∀ t ∈ Set.uIcc u v, HasDerivAt (fun s : ℝ => -(1 / s)) (1 / t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hu ht.1).ne'
      have h1 : HasDerivAt (fun s : ℝ => -s⁻¹) (-(-(t ^ 2)⁻¹)) t := (hasDerivAt_inv ht0).fun_neg
      simpa [one_div, neg_neg] using h1
    have hci : IntervalIntegrable (fun t : ℝ => (1 / t ^ 2 : ℝ)) volume u v := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le huv]
      exact continuousOn_const.div (continuousOn_pow 2) fun t ht =>
        pow_ne_zero 2 (lt_of_lt_of_le hu ht.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]; ring
  have hint_cube : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      ∫ t in u..v, (2 * T_cut / t ^ 3 : ℝ) = T_cut / u ^ 2 - T_cut / v ^ 2 := by
    intro u v hu huv
    have hd : ∀ t ∈ Set.uIcc u v,
        HasDerivAt (fun s : ℝ => -(T_cut / s ^ 2)) (2 * T_cut / t ^ 3) t := by
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hu ht.1).ne'
      have h1 : HasDerivAt (fun s : ℝ => (-T_cut) * (s ^ 2)⁻¹)
          ((-T_cut) * (-(2 * t ^ (2 - 1)) / (t ^ 2) ^ 2)) t :=
        ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht0)).const_mul (-T_cut)
      have h2 : HasDerivAt (fun s : ℝ => -(T_cut / s ^ 2))
          ((-T_cut) * (-(2 * t ^ (2 - 1)) / (t ^ 2) ^ 2)) t := by
        simpa [div_eq_mul_inv, neg_mul] using h1
      exact h2.congr_deriv (by field_simp [ht0]; ring)
    have hci : IntervalIntegrable (fun t : ℝ => (2 * T_cut / t ^ 3 : ℝ)) volume u v := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le huv]
      exact continuousOn_const.div (continuousOn_pow 3) fun t ht =>
        pow_ne_zero 3 (lt_of_lt_of_le hu ht.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]; ring
  rcases le_or_gt γ T_cut with hγT | hTγ
  · have hmin : min (1 / γ) (T_cut / γ ^ 2) = 1 / γ := by
      refine min_eq_left ?_
      rw [div_le_div_iff₀ hγ_pos (sq_pos_of_pos hγ_pos)]
      nlinarith
    rw [hmin, intervalIntegral_indicator_Ioi hγ22.le hγT,
      intervalIntegral_indicator_Ioi_of_le hγT hTM.le,
      hint_sq hγ_pos hγT, hint_cube hT_pos hTM.le]
    field_simp [hγ_pos.ne', hT_pos.ne', hM_pos.ne']; ring
  · have hmin : min (1 / γ) (T_cut / γ ^ 2) = T_cut / γ ^ 2 := by
      refine min_eq_right ?_
      rw [div_le_div_iff₀ (sq_pos_of_pos hγ_pos) hγ_pos]
      nlinarith
    rw [hmin, intervalIntegral_indicator_Ioi_of_ge hT22 hTγ.le,
      intervalIntegral_indicator_Ioi hTγ.le hγM.le,
      hint_cube hγ_pos hγM.le]
    ring

private def rvmUpper (t : ℝ) : ℝ :=
  (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1)) +
    (745 / 1000 : ℝ) * Real.log t + (89 / 10 : ℝ)

private lemma integral_rvmUpper_combined {T_cut M : ℝ} (hT22 : 22 ≤ T_cut) (hTM : T_cut < M) :
    (∫ t in (22 : ℝ)..T_cut, rvmUpper t * (1 / t ^ 2)) +
      (∫ t in T_cut..M, rvmUpper t * (2 * T_cut / t ^ 3)) ≤
      (1 / (4 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
        (745 / 1000 : ℝ) * (Real.log 22 + 1) / 22 + (89 / 10 : ℝ) / 22 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hT_pos : 0 < T_cut := by linarith
  have hM_pos : 0 < M := by linarith
  set A : ℝ := 745 / 1000
  set B : ℝ := 89 / 10
  have hlog_shift : ∀ {t : ℝ}, 0 < t →
      Real.log (t / (2 * Real.pi * Real.exp 1)) = Real.log (t / (2 * Real.pi)) - 1 := by
    intro t ht
    rw [show t / (2 * Real.pi * Real.exp 1) = (t / (2 * Real.pi)) / Real.exp 1 by ring,
      Real.log_div (div_pos ht h2pi).ne' (Real.exp_pos 1).ne', Real.log_exp]
  -- Exact antiderivative `F₁` for `rvmUpper t / t^2` on `[22, T_cut]`
  let F₁ : ℝ → ℝ := fun t =>
    (1 / (4 * Real.pi)) * (Real.log (t / (2 * Real.pi)) - 1) ^ 2 -
      A * (Real.log t + 1) / t - B / t
  have hdF₁ : ∀ t ∈ Set.uIcc (22 : ℝ) T_cut, HasDerivAt F₁ (rvmUpper t * (1 / t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hT22] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hL : HasDerivAt (fun s : ℝ => Real.log (s / (2 * Real.pi)) - 1) (1 / t) t := by
      have h1 := ((hasDerivAt_id' t).div_const (2 * Real.pi)).log (div_pos ht_pos h2pi).ne'
      exact (h1.sub_const 1).congr_deriv (by field_simp [ht_pos.ne', h2pi.ne'])
    have h1 := (hL.pow 2).const_mul (1 / (4 * Real.pi))
    have h2 : HasDerivAt (fun s : ℝ => A * (Real.log s + 1) / s)
        (-A * Real.log t / t ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ => A * (Real.log s + 1)) (A * t⁻¹) t :=
        ((Real.hasDerivAt_log ht_pos.ne').add_const 1).const_mul A
      exact (ha.div (hasDerivAt_id' t) ht_pos.ne').congr_deriv (by field_simp [ht_pos.ne']; ring)
    have h3 : HasDerivAt (fun s : ℝ => B / s) (-(B / t ^ 2)) t := by
      have hb : HasDerivAt (fun s : ℝ => B * s⁻¹) (B * -(t ^ 2)⁻¹) t :=
        (hasDerivAt_inv ht_pos.ne').const_mul B
      have hb' : HasDerivAt (fun s : ℝ => B / s) (B * -(t ^ 2)⁻¹) t := by
        simpa [div_eq_mul_inv] using hb
      exact hb'.congr_deriv (by field_simp [ht_pos.ne'])
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    dsimp [rvmUpper]; rw [hlog_shift ht_pos]
    field_simp [ht_pos.ne', hpi.ne']; ring
  have hci₁ : IntervalIntegrable (fun t : ℝ => rvmUpper t * (1 / t ^ 2)) volume 22 T_cut := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT22]
    have hcont_rvm : ContinuousOn rvmUpper (Set.Icc 22 T_cut) := by
      refine (((continuousOn_id.div_const _).mul
        ((continuousOn_id.div_const _).log fun t ht =>
          (div_pos (show (0 : ℝ) < t by linarith [ht.1]) (by positivity)).ne')).add
        (continuousOn_const.mul (continuousOn_id.log fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne'))).add
        continuousOn_const
    exact hcont_rvm.mul (continuousOn_const.div (continuousOn_pow 2) fun t ht =>
      pow_ne_zero 2 (by linarith [ht.1] : (0 : ℝ) < t).ne')
  -- Exact antiderivative `F₂` for `rvmUpper t * (2 * T_cut / t^3)` on `[T_cut, M]`
  let F₂ : ℝ → ℝ := fun t =>
    -(T_cut / Real.pi) * (Real.log (t / (2 * Real.pi)) / t) -
      A * T_cut * (2 * Real.log t + 1) / (2 * t ^ 2) - B * T_cut / t ^ 2
  have hdF₂ : ∀ t ∈ Set.uIcc T_cut M, HasDerivAt F₂ (rvmUpper t * (2 * T_cut / t ^ 3)) t := by
    intro t ht
    rw [Set.uIcc_of_le hTM.le] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hL : HasDerivAt (fun s : ℝ => Real.log (s / (2 * Real.pi))) (1 / t) t := by
      have h1 := ((hasDerivAt_id' t).div_const (2 * Real.pi)).log (div_pos ht_pos h2pi).ne'
      exact h1.congr_deriv (by field_simp [ht_pos.ne', h2pi.ne'])
    have h1 := (hL.div (hasDerivAt_id' t) ht_pos.ne').const_mul (-(T_cut / Real.pi))
    have h2 : HasDerivAt (fun s : ℝ => A * T_cut * (2 * Real.log s + 1) / (2 * s ^ 2))
        (-(2 * A * T_cut * Real.log t / t ^ 3)) t := by
      have hnum : HasDerivAt (fun s : ℝ => A * T_cut * (2 * Real.log s + 1))
          (A * T_cut * (2 * t⁻¹)) t :=
        (((Real.hasDerivAt_log ht_pos.ne').const_mul 2).add_const 1).const_mul (A * T_cut)
      have hden : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (2 * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
      exact (hnum.div hden (by positivity)).congr_deriv (by field_simp [ht_pos.ne']; ring)
    have h3 : HasDerivAt (fun s : ℝ => B * T_cut / s ^ 2) (-(2 * B * T_cut / t ^ 3)) t := by
      have hb : HasDerivAt (fun s : ℝ => (B * T_cut) * (s ^ 2)⁻¹)
          ((B * T_cut) * (-(2 * t ^ (2 - 1)) / (t ^ 2) ^ 2)) t :=
        ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht_pos.ne')).const_mul (B * T_cut)
      have hb' : HasDerivAt (fun s : ℝ => B * T_cut / s ^ 2)
          ((B * T_cut) * (-(2 * t ^ (2 - 1)) / (t ^ 2) ^ 2)) t := by
        simpa [div_eq_mul_inv] using hb
      exact hb'.congr_deriv (by field_simp [ht_pos.ne']; ring)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    dsimp [rvmUpper]; rw [hlog_shift ht_pos]
    field_simp [ht_pos.ne', hpi.ne']; ring
  have hci₂ : IntervalIntegrable (fun t : ℝ => rvmUpper t * (2 * T_cut / t ^ 3)) volume T_cut M := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hTM.le]
    have hcont_rvm : ContinuousOn rvmUpper (Set.Icc T_cut M) := by
      refine (((continuousOn_id.div_const _).mul
        ((continuousOn_id.div_const _).log fun t ht =>
          (div_pos (show (0 : ℝ) < t by linarith [ht.1]) (by positivity)).ne')).add
        (continuousOn_const.mul (continuousOn_id.log fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne'))).add
        continuousOn_const
    exact hcont_rvm.mul (continuousOn_const.div (continuousOn_pow 3) fun t ht =>
      pow_ne_zero 3 (by linarith [ht.1] : (0 : ℝ) < t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF₁ hci₁,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdF₂ hci₂]
  -- Drop `F₂ M ≤ 0`
  have hF₂M : F₂ M ≤ 0 := by
    have hM2pi : 1 ≤ M / (2 * Real.pi) := by
      rw [one_le_div h2pi]; linarith [Real.pi_lt_d2]
    have hlogM2pi : 0 ≤ Real.log (M / (2 * Real.pi)) := Real.log_nonneg hM2pi
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have ht1 : 0 ≤ (T_cut / Real.pi) * (Real.log (M / (2 * Real.pi)) / M) := by positivity
    have ht2 : 0 ≤ A * T_cut * (2 * Real.log M + 1) / (2 * M ^ 2) := by positivity
    have ht3 : 0 ≤ B * T_cut / M ^ 2 := by positivity
    dsimp [F₂]; linarith
  -- Exact algebraic cancellation at `T_cut`
  have hT_comb : F₁ T_cut - F₂ T_cut =
      (1 / (4 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 - A / (2 * T_cut) := by
    dsimp [F₁, F₂]
    field_simp [hT_pos.ne', hpi.ne']
    ring
  -- Drop `-(1/(4π))*(log(22/(2π)) - 1)^2 ≤ 0` in `-F₁ 22`
  have hnegF₁_22 : -F₁ 22 ≤ A * (Real.log 22 + 1) / 22 + B / 22 := by
    have hsq_nn : 0 ≤ (1 / (4 * Real.pi)) * (Real.log (22 / (2 * Real.pi)) - 1) ^ 2 := by positivity
    dsimp [F₁]; linarith
  have hAT_nn : 0 ≤ A / (2 * T_cut) := by positivity
  linarith

private lemma high_pos_zero_sum_le
    (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {T_cut : ℝ} (hT22 : 22 ≤ T_cut)
    (S_pos : Finset ℂ)
    (hS : ∀ ρ ∈ S_pos, ρ.re = 1 / 2 ∧ 22 < ρ.im ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        min (1 / ρ.im) (T_cut / ρ.im ^ 2) ≤
      (1 / (4 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
        (745 / 1000 : ℝ) * (Real.log 22 + 1) / 22 + (89 / 10 : ℝ) / 22 := by
  classical
  set RHS : ℝ :=
    (1 / (4 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
      (745 / 1000 : ℝ) * (Real.log 22 + 1) / 22 + (89 / 10 : ℝ) / 22
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M_sum : ℝ := ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ)
  have hMsum_nn : 0 ≤ M_sum := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set B_im : ℝ := if hne : S_pos.Nonempty then S_pos.sup' hne (fun ρ => ρ.im) else 22
  have hB_ge : ∀ ρ ∈ S_pos, ρ.im ≤ B_im := fun ρ hρ => by
    have hne : S_pos.Nonempty := ⟨ρ, hρ⟩
    simp only [B_im, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun z => z.im) hρ
  set M : ℝ := max (max T_cut B_im + 1) (Real.sqrt (M_sum * T_cut / ε) + 1)
  have hTM : T_cut < M := by
    have h1 : T_cut < max T_cut B_im + 1 := by linarith [le_max_left T_cut B_im]
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hγM : ∀ ρ ∈ S_pos, ρ.im < M := fun ρ hρ => by
    have h1 : ρ.im < max T_cut B_im + 1 := by linarith [hB_ge ρ hρ, le_max_right T_cut B_im]
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hM_pos : 0 < M := by linarith
  have htail_eps : M_sum * (T_cut / M ^ 2) ≤ ε := by
    have hsqrt_lt : Real.sqrt (M_sum * T_cut / ε) < M := by
      have h1 : Real.sqrt (M_sum * T_cut / ε) < Real.sqrt (M_sum * T_cut / ε) + 1 := by linarith
      exact lt_of_lt_of_le h1 (le_max_right _ _)
    have hsq : M_sum * T_cut / ε ≤ M ^ 2 := by
      have hnn : 0 ≤ M_sum * T_cut / ε := by positivity
      calc M_sum * T_cut / ε = (Real.sqrt (M_sum * T_cut / ε)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_lt.le 2
    rw [div_le_iff₀ hε] at hsq
    calc M_sum * (T_cut / M ^ 2) = (M_sum * T_cut) / M ^ 2 := by ring
      _ ≤ (M ^ 2 * ε) / M ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg M)
      _ = ε := by field_simp [hM_pos.ne']
  -- Integrability of each term on `[22, T_cut]` and `[T_cut, M]`
  have hci_sq : IntervalIntegrable (fun t : ℝ => (1 / t ^ 2 : ℝ)) volume 22 T_cut := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT22]
    exact continuousOn_const.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.1] : (0 : ℝ) < t).ne'
  have hci_cube : IntervalIntegrable (fun t : ℝ => (2 * T_cut / t ^ 3 : ℝ)) volume T_cut M := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hTM.le]
    exact continuousOn_const.div (continuousOn_pow 3) fun t ht => pow_ne_zero 3 (by linarith [ht.1] : (0 : ℝ) < t).ne'
  -- Rewrite the finite sum using `min_inv_eq_integrals`
  have hsum_eq :
      ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ) * min (1 / ρ.im) (T_cut / ρ.im ^ 2) =
        (∫ t in (22 : ℝ)..T_cut,
          ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            Set.indicator (Set.Ioi ρ.im) (fun u : ℝ => 1 / u ^ 2) t) +
        (∫ t in T_cut..M,
          ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            Set.indicator (Set.Ioi ρ.im) (fun u : ℝ => 2 * T_cut / u ^ 3) t) +
        M_sum * (T_cut / M ^ 2) := by
    have hpt : ∀ ρ ∈ S_pos,
        (analyticOrderNatAt riemannZeta ρ : ℝ) * min (1 / ρ.im) (T_cut / ρ.im ^ 2) =
          ((∫ t in (22 : ℝ)..T_cut, (analyticOrderNatAt riemannZeta ρ : ℝ) *
              Set.indicator (Set.Ioi ρ.im) (fun u : ℝ => 1 / u ^ 2) t) +
           (∫ t in T_cut..M, (analyticOrderNatAt riemannZeta ρ : ℝ) *
              Set.indicator (Set.Ioi ρ.im) (fun u : ℝ => 2 * T_cut / u ^ 3) t)) +
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (T_cut / M ^ 2) := by
      intro ρ hρ
      rw [min_inv_eq_integrals hT22 hTM (hS ρ hρ).2.1 (hγM ρ hρ),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul,
      ← intervalIntegral_sum_eq S_pos hT22 _ fun ρ _ =>
        (intervalIntegrable_indicator_Ioi hT22 ρ.im hci_sq).const_mul _,
      ← intervalIntegral_sum_eq S_pos hTM.le _ fun ρ _ =>
        (intervalIntegrable_indicator_Ioi hTM.le ρ.im hci_cube).const_mul _]
  -- Pointwise RvM upper bound for any `t ≥ 22`
  have hrvm_pt : ∀ {t : ℝ}, 22 ≤ t →
      ∑ ρ ∈ S_pos.filter (fun ρ => ρ.im < t), (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ rvmUpper t := by
    intro t ht
    exact riemannVonMangoldt_upper hRH (by linarith) (S_pos.filter fun ρ => ρ.im < t) fun ρ hρ => by
      rcases Finset.mem_filter.mp hρ with ⟨hρS, hρt⟩
      rcases hS ρ hρS with ⟨hre, h22, hz⟩
      exact ⟨hre, by linarith, hρt.le, hz⟩
  have hsum_ind : ∀ (t : ℝ) (w : ℝ → ℝ),
      ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ) * Set.indicator (Set.Ioi ρ.im) w t =
        (∑ ρ ∈ S_pos.filter (fun ρ => ρ.im < t), (analyticOrderNatAt riemannZeta ρ : ℝ)) * w t := by
    intro t w
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases h : ρ.im < t
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr h), h, ↓reduceIte]
    · simp only [Set.indicator_of_notMem (show t ∉ Set.Ioi ρ.im from h), h, ↓reduceIte, mul_zero]
  -- Bound the two integrals via `intervalIntegral.integral_mono_on`
  have hint1_ci : IntervalIntegrable (fun t : ℝ => rvmUpper t * (1 / t ^ 2)) volume 22 T_cut := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT22]
    have hcont_rvm : ContinuousOn rvmUpper (Set.Icc 22 T_cut) := by
      refine (((continuousOn_id.div_const _).mul
        ((continuousOn_id.div_const _).log fun t ht =>
          (div_pos (show (0 : ℝ) < t by linarith [ht.1]) (by positivity)).ne')).add
        (continuousOn_const.mul (continuousOn_id.log fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne'))).add
        continuousOn_const
    exact hcont_rvm.mul (continuousOn_const.div (continuousOn_pow 2) fun t ht =>
      pow_ne_zero 2 (by linarith [ht.1] : (0 : ℝ) < t).ne')
  have hint2_ci : IntervalIntegrable (fun t : ℝ => rvmUpper t * (2 * T_cut / t ^ 3)) volume T_cut M := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hTM.le]
    have hcont_rvm : ContinuousOn rvmUpper (Set.Icc T_cut M) := by
      refine (((continuousOn_id.div_const _).mul
        ((continuousOn_id.div_const _).log fun t ht =>
          (div_pos (show (0 : ℝ) < t by linarith [ht.1]) (by positivity)).ne')).add
        (continuousOn_const.mul (continuousOn_id.log fun t ht => (by linarith [ht.1] : (0 : ℝ) < t).ne'))).add
        continuousOn_const
    exact hcont_rvm.mul (continuousOn_const.div (continuousOn_pow 3) fun t ht =>
      pow_ne_zero 3 (by linarith [ht.1] : (0 : ℝ) < t).ne')
  have hb1 : (∫ t in (22 : ℝ)..T_cut,
        ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ) *
          Set.indicator (Set.Ioi ρ.im) (fun u : ℝ => 1 / u ^ 2) t) ≤
      ∫ t in (22 : ℝ)..T_cut, rvmUpper t * (1 / t ^ 2) := by
    refine intervalIntegral.integral_mono_on hT22
      (intervalIntegrable_sum_fn S_pos hT22 _ fun ρ _ =>
        (intervalIntegrable_indicator_Ioi hT22 ρ.im hci_sq).const_mul _)
      hint1_ci fun t ht => ?_
    rw [hsum_ind t (fun u : ℝ => 1 / u ^ 2)]
    exact mul_le_mul_of_nonneg_right (hrvm_pt ht.1) (by positivity)
  have hb2 : (∫ t in T_cut..M,
        ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ) *
          Set.indicator (Set.Ioi ρ.im) (fun u : ℝ => 2 * T_cut / u ^ 3) t) ≤
      ∫ t in T_cut..M, rvmUpper t * (2 * T_cut / t ^ 3) := by
    refine intervalIntegral.integral_mono_on hTM.le
      (intervalIntegrable_sum_fn S_pos hTM.le _ fun ρ _ =>
        (intervalIntegrable_indicator_Ioi hTM.le ρ.im hci_cube).const_mul _)
      hint2_ci fun t ht => ?_
    rw [hsum_ind t (fun u : ℝ => 2 * T_cut / u ^ 3)]
    exact mul_le_mul_of_nonneg_right (hrvm_pt (le_trans hT22 ht.1))
      (div_nonneg (by positivity) (pow_nonneg (by linarith [ht.1]) 3))
  have hcomb := integral_rvmUpper_combined hT22 hTM
  rw [hsum_eq]
  dsimp [RHS]
  linarith

private lemma finite_zero_sum_diffWeight_le
    (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hTcut : 22 ≤ 2 * x₂ / (x₂ - x₁))
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) :
    ‖∑ ρ ∈ S, -((analyticOrderNatAt riemannZeta ρ : ℂ) * diffWeightCesaro x₁ x₂ ρ)‖ ≤
      (x₂ - x₁) * Real.sqrt x₂ *
        (11271 / 10000 +
          (1 / (2 * Real.pi)) * (Real.log ((2 * x₂ / (x₂ - x₁)) / (2 * Real.pi)) + 1) ^ 2 +
          280 / 1000 + 810 / 1000) := by
  classical
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  have hh_pos : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
  set T_cut : ℝ := 2 * x₂ / (x₂ - x₁)
  let S_low : Finset ℂ := S.filter (fun ρ => |ρ.im| ≤ 22)
  let S_pos : Finset ℂ := S.filter (fun ρ => 22 < ρ.im)
  let S_neg : Finset ℂ := S.filter (fun ρ => ρ.im < -22)
  have hsplit : ∀ f : ℂ → ℝ, ∑ ρ ∈ S, f ρ =
      (∑ ρ ∈ S_low, f ρ) + (∑ ρ ∈ S_pos, f ρ) + (∑ ρ ∈ S_neg, f ρ) := by
    intro f
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => |ρ.im| ≤ 22) f).symm
    have hhi : S.filter (fun ρ : ℂ => ¬|ρ.im| ≤ 22) = S_pos ∪ S_neg := by
      ext ρ; simp only [S_pos, S_neg, Finset.mem_filter, Finset.mem_union, not_le, lt_abs]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, Or.inl h2⟩
        · exact ⟨h1, Or.inr (by linarith)⟩
    have hdisj : Disjoint S_pos S_neg := by
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      linarith
    rw [h1, hhi, Finset.sum_union hdisj, add_assoc]
  -- 1. Low zeros (`|γ| ≤ 22`) via `PureGRHHadamard.hadamard_zero_sum_94_le`
  have hlow : ∑ ρ ∈ S_low, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖ ≤
      (x₂ - x₁) * Real.sqrt x₂ * (11271 / 10000 : ℝ) := by
    have hhad := hadamard_zero_sum_94_le hRH S_low fun ρ hρ => hS ρ (Finset.mem_filter.mp hρ).1
    calc ∑ ρ ∈ S_low, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖
        ≤ ∑ ρ ∈ S_low, ((x₂ - x₁) * Real.sqrt x₂ * (221 / 10 : ℝ)) *
            ((analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2)) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rcases Finset.mem_filter.mp hρ with ⟨hρS, hγ22⟩
          have hre := (hS ρ hρS).1
          have hftc := norm_diffWeightCesaro_le_ftc hx₁ hx₁₂ hre
          have hrat := hadamard_ratio_low_le hγ22
          have h94 : 0 < 9 / 4 + ρ.im ^ 2 := by positivity
          have hord_nn : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := Nat.cast_nonneg _
          have hinv : 1 / Real.sqrt (1 / 4 + ρ.im ^ 2) ≤ (221 / 10 : ℝ) / (9 / 4 + ρ.im ^ 2) := by
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) h94, one_mul]
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hrat
            linarith
          calc (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖
              ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) *
                  ((x₂ - x₁) * Real.sqrt x₂ * (1 / Real.sqrt (1 / 4 + ρ.im ^ 2))) := by
                refine mul_le_mul_of_nonneg_left ?_ hord_nn
                simpa [div_eq_mul_inv] using hftc
            _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) *
                  ((x₂ - x₁) * Real.sqrt x₂ * ((221 / 10 : ℝ) / (9 / 4 + ρ.im ^ 2))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hinv (by positivity)) hord_nn
            _ = ((x₂ - x₁) * Real.sqrt x₂ * (221 / 10 : ℝ)) *
                  ((analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2)) := by ring
      _ = ((x₂ - x₁) * Real.sqrt x₂ * (221 / 10 : ℝ)) *
            ∑ ρ ∈ S_low, (analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((x₂ - x₁) * Real.sqrt x₂ * (221 / 10 : ℝ)) * (51 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left hhad (by positivity)
      _ = (x₂ - x₁) * Real.sqrt x₂ * (11271 / 10000 : ℝ) := by ring
  -- 2. Positive high zeros (`22 < γ`)
  set hiHalf : ℝ :=
    (1 / (4 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
      (745 / 1000 : ℝ) * (Real.log 22 + 1) / 22 + (89 / 10 : ℝ) / 22
  have hpos : ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖ ≤
      (x₂ - x₁) * Real.sqrt x₂ * hiHalf := by
    have hsum := high_pos_zero_sum_le hRH hTcut S_pos fun ρ hρ => by
      rcases Finset.mem_filter.mp hρ with ⟨hρS, h22⟩
      exact ⟨(hS ρ hρS).1, h22, (hS ρ hρS).2.2⟩
    calc ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖
        ≤ ∑ ρ ∈ S_pos, ((x₂ - x₁) * Real.sqrt x₂) *
            ((analyticOrderNatAt riemannZeta ρ : ℝ) * min (1 / ρ.im) (T_cut / ρ.im ^ 2)) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rcases Finset.mem_filter.mp hρ with ⟨hρS, h22⟩
          have hpos_im : 0 < ρ.im := by linarith
          have hm := norm_diffWeightCesaro_le_min hx₁ hx₁₂ (hS ρ hρS).1 hpos_im.ne'
          rw [abs_of_pos hpos_im] at hm
          calc (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖
              ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) *
                  ((x₂ - x₁) * Real.sqrt x₂ * min (1 / ρ.im) (T_cut / ρ.im ^ 2)) :=
                mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
            _ = ((x₂ - x₁) * Real.sqrt x₂) *
                  ((analyticOrderNatAt riemannZeta ρ : ℝ) * min (1 / ρ.im) (T_cut / ρ.im ^ 2)) := by ring
      _ = ((x₂ - x₁) * Real.sqrt x₂) *
            ∑ ρ ∈ S_pos, (analyticOrderNatAt riemannZeta ρ : ℝ) * min (1 / ρ.im) (T_cut / ρ.im ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (x₂ - x₁) * Real.sqrt x₂ * hiHalf :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  -- 3. Negative high zeros (`γ < -22`) mapped by `starRingEnd ℂ`
  have hneg : ∑ ρ ∈ S_neg, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖ ≤
      (x₂ - x₁) * Real.sqrt x₂ * hiHalf := by
    let S_neg_conj : Finset ℂ := S_neg.image (starRingEnd ℂ)
    have hsum := high_pos_zero_sum_le hRH hTcut S_neg_conj fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨ρ, hρ, rfl⟩
      rcases Finset.mem_filter.mp hρ with ⟨hρS, hneg22⟩
      rcases hS ρ hρS with ⟨hre, hne1, hz⟩
      refine ⟨by simpa using hre, by simp; linarith, ?_⟩
      rw [riemannZeta_conj hne1, hz, map_zero]
    have hsum_eq : ∑ ρ ∈ S_neg, (analyticOrderNatAt riemannZeta ρ : ℝ) *
          min (1 / |ρ.im|) (T_cut / ρ.im ^ 2) =
        ∑ w ∈ S_neg_conj, (analyticOrderNatAt riemannZeta w : ℝ) *
          min (1 / w.im) (T_cut / w.im ^ 2) := by
      rw [Finset.sum_image (fun a _ b _ h => (starRingEnd ℂ).injective h)]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rcases Finset.mem_filter.mp hρ with ⟨hρS, hneg22⟩
      rw [analyticOrderNatAt_riemannZeta_conj (hS ρ hρS).1]
      have habs : |ρ.im| = -ρ.im := abs_of_neg (by linarith)
      simp [habs]
    calc ∑ ρ ∈ S_neg, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖
        ≤ ∑ ρ ∈ S_neg, ((x₂ - x₁) * Real.sqrt x₂) *
            ((analyticOrderNatAt riemannZeta ρ : ℝ) * min (1 / |ρ.im|) (T_cut / ρ.im ^ 2)) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rcases Finset.mem_filter.mp hρ with ⟨hρS, hneg22⟩
          have hne0 : ρ.im ≠ 0 := by linarith
          have hm := norm_diffWeightCesaro_le_min hx₁ hx₁₂ (hS ρ hρS).1 hne0
          calc (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖
              ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) *
                  ((x₂ - x₁) * Real.sqrt x₂ * min (1 / |ρ.im|) (T_cut / ρ.im ^ 2)) :=
                mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
            _ = ((x₂ - x₁) * Real.sqrt x₂) *
                  ((analyticOrderNatAt riemannZeta ρ : ℝ) * min (1 / |ρ.im|) (T_cut / ρ.im ^ 2)) := by ring
      _ = ((x₂ - x₁) * Real.sqrt x₂) *
            ∑ ρ ∈ S_neg, (analyticOrderNatAt riemannZeta ρ : ℝ) * min (1 / |ρ.im|) (T_cut / ρ.im ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ = ((x₂ - x₁) * Real.sqrt x₂) *
            ∑ w ∈ S_neg_conj, (analyticOrderNatAt riemannZeta w : ℝ) * min (1 / w.im) (T_cut / w.im ^ 2) := by
          rw [hsum_eq]
      _ ≤ (x₂ - x₁) * Real.sqrt x₂ * hiHalf :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  -- Combine low + pos + neg and apply numerical bounds on `2 * A * (log 22 + 1) / 22` and `2 * B / 22`
  have h2A : 2 * ((745 / 1000 : ℝ) * (Real.log 22 + 1) / 22) ≤ 280 / 1000 := by
    linarith [log_22_le]
  have h2B : 2 * ((89 / 10 : ℝ) / 22) ≤ 810 / 1000 := by norm_num
  have h2hi : 2 * hiHalf ≤
      (1 / (2 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
        280 / 1000 + 810 / 1000 := by
    have h2pi_eq : 2 * ((1 / (4 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2) =
        (1 / (2 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 := by ring
    dsimp [hiHalf]; linarith
  have hnorm_sum :
      ‖∑ ρ ∈ S, -((analyticOrderNatAt riemannZeta ρ : ℂ) * diffWeightCesaro x₁ x₂ ρ)‖ ≤
        ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [norm_neg, norm_mul, Complex.norm_natCast]
  have htot := hsplit (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖)
  calc ‖∑ ρ ∈ S, -((analyticOrderNatAt riemannZeta ρ : ℂ) * diffWeightCesaro x₁ x₂ ρ)‖
      ≤ ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖diffWeightCesaro x₁ x₂ ρ‖ := hnorm_sum
    _ ≤ (x₂ - x₁) * Real.sqrt x₂ * (11271 / 10000 : ℝ) +
          (x₂ - x₁) * Real.sqrt x₂ * hiHalf + (x₂ - x₁) * Real.sqrt x₂ * hiHalf := by
        rw [htot]; linarith
    _ = (x₂ - x₁) * Real.sqrt x₂ * (11271 / 10000 + 2 * hiHalf) := by ring
    _ ≤ (x₂ - x₁) * Real.sqrt x₂ *
          (11271 / 10000 +
            (1 / (2 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
            280 / 1000 + 810 / 1000) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## Section 4: Cesàro Mellin–Perron Contour Shift & Differenced Explicit Bound -/

private def weightCesaroS (x : ℝ) (s : ℂ) : ℂ :=
  SmoothExplicitFormula.mellinCesaro s * (x : ℂ) ^ s

private def FZ_cesaro (x : ℝ) (s : ℂ) : ℂ :=
  (-(deriv riemannZeta s / riemannZeta s)) * weightCesaroS x s

private def res0ZetaS : ℂ := -(deriv riemannZeta 0 / riemannZeta 0)

private lemma norm_weightCesaroS {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖weightCesaroS x s‖ = ‖SmoothExplicitFormula.mellinCesaro s‖ * x ^ s.re := by
  rw [weightCesaroS, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]

private lemma intervalIntegral_even_split_atS {g : ℝ → ℝ} {T' a C_mid C_tail p : ℝ}
    (ha : 0 < a) (hT : a ≤ T') (hp : p < -1) (hg_cont : Continuous g) (hC_tail_nn : 0 ≤ C_tail)
    (hmid : ∀ y : ℝ, |y| ≤ a → g y ≤ C_mid)
    (htail : ∀ y : ℝ, a ≤ |y| → |y| ≤ T' → g y ≤ C_tail * |y| ^ p) :
    ∫ y : ℝ in -T'..T', g y ≤ 2 * a * C_mid + 2 * C_tail * (a ^ (p + 1) / (-p - 1)) := by
  have hint : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v => hg_cont.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-T') (-a)) (hint (-a) T'),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-a) a) (hint a T')]
  have hb_mid : ∫ y : ℝ in -a..a, g y ≤ 2 * a * C_mid := by
    have hm := intervalIntegral.integral_mono_on (by linarith)
      (hint (-a) a) intervalIntegrable_const fun y hy => hmid y (abs_le.mpr hy)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
  have htail_int : IntervalIntegrable (fun y : ℝ => C_tail * y ^ p) volume a T' := by
    refine ((continuousOn_id.rpow_const fun y hy => Or.inl ?_).const_mul C_tail).intervalIntegrable
    rw [Set.uIcc_of_le hT] at hy; exact (lt_of_lt_of_le ha hy.1).ne'
  have hrpow_bd : C_tail * (∫ y : ℝ in a..T', y ^ p) ≤ C_tail * (a ^ (p + 1) / (-p - 1)) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc a T' := Set.notMem_uIcc_of_lt ha (lt_of_lt_of_le ha hT)
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    refine mul_le_mul_of_nonneg_left ?_ hC_tail_nn
    have hp1 : p + 1 < 0 := by linarith
    have hneg_den : 0 < -p - 1 := by linarith
    have hT_nn : 0 ≤ T' ^ (p + 1) := Real.rpow_nonneg (lt_of_lt_of_le ha hT).le _
    have heq_div : (T' ^ (p + 1) - a ^ (p + 1)) / (p + 1) =
        (a ^ (p + 1) - T' ^ (p + 1)) / (-p - 1) := by
      field_simp [hp1.ne, hneg_den.ne']; ring
    rw [heq_div]; exact div_le_div_of_nonneg_right (by linarith) hneg_den.le
  have hb_pos : ∫ y : ℝ in a..T', g y ≤ C_tail * (a ^ (p + 1) / (-p - 1)) := by
    have hm := intervalIntegral.integral_mono_on hT (hint a T') htail_int fun y hy => by
      have habs : |y| = y := abs_of_pos (lt_of_lt_of_le ha hy.1)
      simpa [habs] using htail y (by rw [habs]; exact hy.1) (by rw [habs]; exact hy.2)
    rw [intervalIntegral.integral_const_mul] at hm; exact hm.trans hrpow_bd
  have hb_neg : ∫ y : ℝ in -T'..-a, g y ≤ C_tail * (a ^ (p + 1) / (-p - 1)) := by
    rw [show (∫ y : ℝ in -T'..-a, g y) = ∫ y : ℝ in a..T', g (-y) by simp]
    have hm := intervalIntegral.integral_mono_on hT
      ((hg_cont.comp continuous_neg).intervalIntegrable a T') htail_int fun y hy => by
        have habs : |-y| = y := by rw [abs_neg, abs_of_pos (lt_of_lt_of_le ha hy.1)]
        simpa [habs] using htail (-y) (by rw [habs]; exact hy.1) (by rw [habs]; exact hy.2)
    rw [intervalIntegral.integral_const_mul] at hm; exact hm.trans hrpow_bd
  linarith

private lemma left_edge_bound_neg_half_cesaroS {x T' : ℝ} (hx : 0 < x) (hT : 4 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -T'..T', FZ_cesaro x ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
      36 * x ^ (-(1 / 2 : ℝ)) := by
  let F_line : ℝ → ℂ := fun y => FZ_cesaro x ((-1 / 2 : ℂ) + (y : ℂ) * I)
  have h_pt : ∀ y : ℝ,
      let s : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
      riemannZeta s ≠ 0 ∧
        ‖s * (s + 1)‖ = 1 / 4 + y ^ 2 ∧
        (|y| ≤ 4 → ‖deriv riemannZeta s / riemannZeta s‖ ≤ 25) ∧
        (4 ≤ |y| → ‖deriv riemannZeta s / riemannZeta s‖ ≤ (25 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ)) := by
    intro y s
    have hs0 : s ≠ 0 := fun h0 => by have hr := congrArg Complex.re h0; simp [s] at hr
    have h1s_re : (1 : ℝ) < (1 - s).re := by simp [s]; norm_num
    have hz1_ne : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h1s_re
    obtain ⟨hz_ne, href⟩ := zeta_neg_logDeriv_reflect (by simp [s]; norm_num)
      (by simp [s]; norm_num) hs0 hz1_ne
    have hden_eq : ‖s * (s + 1)‖ = 1 / 4 + y ^ 2 := by
      have hprod : s * (s + 1) = ((-(1 / 4 + y ^ 2) : ℝ) : ℂ) := by
        dsimp [s]; push_cast
        have hI : ((y : ℂ) * I) * ((y : ℂ) * I) = -(y : ℂ) ^ 2 := by
          calc ((y : ℂ) * I) * ((y : ℂ) * I) = (y : ℂ) ^ 2 * (I * I) := by ring
            _ = -(y : ℂ) ^ 2 := by rw [I_mul_I]; ring
        linear_combination hI
      rw [hprod, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have h1s_ne0 : 1 - s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hld_eq : deriv riemannZeta s / riemannZeta s =
        -(deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
          deriv Gammaℝ (1 - s) / Gammaℝ (1 - s) + deriv Gammaℝ s / Gammaℝ s) := by
      linear_combination -href
    have hz_1s_bd : ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ ≤ 4 :=
      norm_logDeriv_zeta_of_three_halves_le (by simp [s]; norm_num)
    have hne_1s : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) :=
      not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; simp [s]; norm_num)
        (div_ne_zero h1s_ne0 two_ne_zero)
    have hne_s1 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) :=
      not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; simp [s]; norm_num)
        (div_ne_zero hs0 two_ne_zero)
    have hne_s2 : ∀ m : ℕ, s / 2 + 1 ≠ -(m : ℂ) :=
      not_neg_nat_of_re_gt_neg_one (by simp [s]; norm_num)
        (Complex.ne_zero_of_re_pos (by simp [s]; norm_num))
    have hsh_1s := Complex.digamma_apply_add_one ((1 - s) / 2) hne_1s
    have hsh_s1 := Complex.digamma_apply_add_one (s / 2) hne_s1
    have hsh_s2 := Complex.digamma_apply_add_one (s / 2 + 1) hne_s2
    have hinv_1s : ‖((1 - s) / 2)⁻¹‖ ≤ 4 / 3 := by
      rw [norm_inv]
      have hge : (3 / 4 : ℝ) ≤ ‖(1 - s) / 2‖ :=
        (show (3 / 4 : ℝ) ≤ ((1 - s) / 2).re by simp [s]; norm_num).trans (Complex.re_le_norm _)
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hge
    have hinv_s1 : ‖(s / 2)⁻¹‖ ≤ 4 := by
      rw [norm_inv]
      have hge : (1 / 4 : ℝ) ≤ ‖s / 2‖ := by
        have hre_neg : -(s / 2).re = 1 / 4 := by simp [s]; norm_num
        have h1 := Complex.re_le_norm (-(s / 2))
        rw [neg_re, hre_neg, norm_neg] at h1; exact h1
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hge
    have hinv_s2 : ‖(s / 2 + 1)⁻¹‖ ≤ 4 / 3 := by
      rw [norm_inv]
      have hge : (3 / 4 : ℝ) ≤ ‖s / 2 + 1‖ :=
        (show (3 / 4 : ℝ) ≤ (s / 2 + 1).re by simp [s]; norm_num).trans (Complex.re_le_norm _)
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hge
    set w₁ : ℂ := (1 - s) / 2 + 1
    set w₂ : ℂ := s / 2 + 2
    have hw1_re : 1 ≤ w₁.re := by dsimp [w₁]; simp [s]; norm_num
    have hw2_re : 1 ≤ w₂.re := by dsimp [w₂]; simp [s]; norm_num
    have hw1_norm : ‖w₁‖ ≤ 7 / 4 + |y| / 2 := by
      have hw1_eq : w₁ = (7 / 4 : ℂ) + ((-y / 2 : ℝ) : ℂ) * I := by dsimp [w₁, s]; push_cast; ring
      rw [hw1_eq]
      exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
    have hw2_norm : ‖w₂‖ ≤ 7 / 4 + |y| / 2 := by
      have hw2_eq : w₂ = (7 / 4 : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by dsimp [w₂, s]; push_cast; ring
      rw [hw2_eq]
      exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
    have hsum_G : deriv Gammaℝ (1 - s) / Gammaℝ (1 - s) + deriv Gammaℝ s / Gammaℝ s =
        -(Real.log Real.pi : ℂ) + (1 / 2 : ℂ) *
          ((w₁.digamma - ((1 - s) / 2)⁻¹) + (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)) := by
      rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp [s]; norm_num) h1s_ne0,
        logDeriv_Gammaℝ_of_re_gt_neg_two (by simp [s]; norm_num) hs0]
      have d1 : ((1 - s) / 2).digamma = w₁.digamma - ((1 - s) / 2)⁻¹ := by
        dsimp [w₁]; linear_combination -hsh_1s
      have d2 : (s / 2).digamma = w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹ := by
        dsimp [w₂]; rw [show s / 2 + (2 : ℂ) = (s / 2 + 1) + 1 by ring]
        linear_combination -hsh_s1 - hsh_s2
      rw [d1, d2]; ring
    have htri_all : ‖deriv riemannZeta s / riemannZeta s‖ ≤
        4 + 7 / 5 + (1 / 2 : ℝ) * (‖w₁.digamma‖ + 4 / 3 + ‖w₂.digamma‖ + 4 / 3 + 4) := by
      rw [hld_eq, norm_neg, add_assoc, hsum_G]
      have t1 := norm_add_le (deriv riemannZeta (1 - s) / riemannZeta (1 - s))
        (-(Real.log Real.pi : ℂ) + (1 / 2 : ℂ) *
          ((w₁.digamma - ((1 - s) / 2)⁻¹) + (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)))
      have t2 := norm_add_le (-(Real.log Real.pi : ℂ))
        ((1 / 2 : ℂ) * ((w₁.digamma - ((1 - s) / 2)⁻¹) + (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)))
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4])),
        norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at t2
      have t3 := norm_add_le (w₁.digamma - ((1 - s) / 2)⁻¹) (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)
      have t4 := norm_sub_le w₁.digamma ((1 - s) / 2)⁻¹
      have t5 := norm_sub_le (w₂.digamma - (s / 2 + 1)⁻¹) (s / 2)⁻¹
      have t6 := norm_sub_le w₂.digamma (s / 2 + 1)⁻¹
      linarith [log_pi_le_7_5]
    refine ⟨hz_ne, hden_eq, fun hy4 => ?_, fun hy4 => ?_⟩
    · have hw1_le4 : ‖w₁‖ ≤ 4 := by linarith
      have hw2_le4 : ‖w₂‖ ≤ 4 := by linarith
      have hsqrt4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hd1 : ‖w₁.digamma‖ ≤ 16 :=
        (norm_digamma_le_sqrt_of_one_le_re hw1_re).trans
          (by linarith [Real.sqrt_le_sqrt hw1_le4, hsqrt4])
      have hd2 : ‖w₂.digamma‖ ≤ 16 :=
        (norm_digamma_le_sqrt_of_one_le_re hw2_re).trans
          (by linarith [Real.sqrt_le_sqrt hw2_le4, hsqrt4])
      linarith
    · have hw1_y : ‖w₁‖ ≤ |y| := by linarith
      have hw2_y : ‖w₂‖ ≤ |y| := by linarith
      have hd1 : ‖w₁.digamma‖ ≤ 7 + (9 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ) :=
        (norm_digamma_le_sqrt_of_one_le_re hw1_re).trans
          (by linarith [Real.sqrt_le_sqrt hw1_y, Real.sqrt_eq_rpow |y|])
      have hd2 : ‖w₂.digamma‖ ≤ 7 + (9 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ) :=
        (norm_digamma_le_sqrt_of_one_le_re hw2_re).trans
          (by linarith [Real.sqrt_le_sqrt hw2_y, Real.sqrt_eq_rpow |y|])
      have hy_sqrt2 : (2 : ℝ) ≤ |y| ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt zero_le_two (by linarith)]; linarith
      linarith
  have hg_cont : Continuous (fun y : ℝ => ‖F_line y‖) := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun y => ?_)
    let line : ℝ → ℂ := fun t => (-1 / 2 : ℂ) + (t : ℂ) * I
    have hline : Continuous line :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    set s : ℂ := line y
    have hz_ne := (h_pt y).1
    have hs1 : s ≠ 1 := fun h1 => by have hr := congrArg Complex.re h1; simp [s, line] at hr; norm_num at hr
    have hanz : AnalyticAt ℂ riemannZeta (line y) := analyticAt_riemannZeta hs1
    have hden_ne : s * (s + 1) ≠ 0 := by
      rw [← norm_ne_zero_iff, (h_pt y).2.1]; positivity
    have hc_z : ContinuousAt (fun t : ℝ => riemannZeta (line t)) y :=
      ContinuousAt.comp (g := riemannZeta) (f := line) hanz.differentiableAt.continuousAt hline.continuousAt
    have hc_dz : ContinuousAt (fun t : ℝ => deriv riemannZeta (line t)) y :=
      ContinuousAt.comp (g := deriv riemannZeta) (f := line) hanz.deriv.differentiableAt.continuousAt hline.continuousAt
    have hc_den : ContinuousAt (fun t : ℝ => line t * (line t + 1)) y :=
      (hline.mul (hline.add continuous_const)).continuousAt
    have hc_cpow : ContinuousAt (fun t : ℝ => (x : ℂ) ^ line t) y :=
      (hline.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuousAt
    change ContinuousAt (fun t : ℝ =>
      (-(deriv riemannZeta (line t) / riemannZeta (line t))) *
        ((1 / (line t * (line t + 1))) * (x : ℂ) ^ line t)) y
    exact ((hc_dz.div hc_z hz_ne).neg).mul ((continuousAt_const.div hc_den hden_ne).mul hc_cpow)
  have hint_mid4 : ∫ y : ℝ in (-4 : ℝ)..4, ‖F_line y‖ ≤ 200 * x ^ (-(1 / 2 : ℝ)) := by
    have hb := intervalIntegral_even_split_atS (g := fun y => ‖F_line y‖)
      (a := 1 / 2) (T' := 4) (C_mid := 100 * x ^ (-(1 / 2 : ℝ)))
      (C_tail := 25 * x ^ (-(1 / 2 : ℝ))) (p := -2)
      (by norm_num) (by norm_num) (by norm_num) hg_cont (by positivity)
      (fun y hy => by
        have hld := (h_pt y).2.2.1 (by linarith)
        have hden := (h_pt y).2.1
        have h14 : (1 / 4 : ℝ) ≤ 1 / 4 + y ^ 2 := by nlinarith
        have hm_norm : ‖SmoothExplicitFormula.mellinCesaro ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ =
            1 / (1 / 4 + y ^ 2) := by
          dsimp [SmoothExplicitFormula.mellinCesaro]; rw [norm_div, norm_one, hden]
        dsimp [F_line, FZ_cesaro]
        rw [norm_mul, norm_neg, norm_weightCesaroS hx, hm_norm,
          show ((-1 / 2 : ℂ) + (y : ℂ) * I).re = -(1 / 2 : ℝ) by simp; norm_num]
        have hinv : 1 / (1 / 4 + y ^ 2) ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have hm := mul_le_mul hld hinv (by positivity) (by positivity)
        calc ‖deriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I) / riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ *
              (1 / (1 / 4 + y ^ 2) * x ^ (-(1 / 2 : ℝ)))
            = (‖deriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I) / riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ *
                (1 / (1 / 4 + y ^ 2))) * x ^ (-(1 / 2 : ℝ)) := by ring
          _ ≤ (25 * 4) * x ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hx.le _)
          _ = 100 * x ^ (-(1 / 2 : ℝ)) := by ring)
      (fun y hy1 hy2 => by
        have hld := (h_pt y).2.2.1 hy2
        have hden := (h_pt y).2.1
        have hy_pos : 0 < |y| := by linarith
        have hm_norm : ‖SmoothExplicitFormula.mellinCesaro ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ =
            1 / (1 / 4 + y ^ 2) := by
          dsimp [SmoothExplicitFormula.mellinCesaro]; rw [norm_div, norm_one, hden]
        dsimp [F_line, FZ_cesaro]
        rw [norm_mul, norm_neg, norm_weightCesaroS hx, hm_norm,
          show ((-1 / 2 : ℂ) + (y : ℂ) * I).re = -(1 / 2 : ℝ) by simp; norm_num]
        have hinv : 1 / (1 / 4 + y ^ 2) ≤ |y| ^ (-2 : ℝ) := by
          rw [show |y| ^ (-2 : ℝ) = 1 / y ^ 2 by
            rw [Real.rpow_neg hy_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, sq_abs, one_div]]
          exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (abs_pos.mp hy_pos)) (by linarith)
        have hm := mul_le_mul hld hinv (by positivity) (by positivity)
        calc ‖deriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I) / riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ *
              (1 / (1 / 4 + y ^ 2) * x ^ (-(1 / 2 : ℝ)))
            = (‖deriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I) / riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ *
                (1 / (1 / 4 + y ^ 2))) * x ^ (-(1 / 2 : ℝ)) := by ring
          _ ≤ (25 * |y| ^ (-2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hx.le _)
          _ = (25 * x ^ (-(1 / 2 : ℝ))) * |y| ^ (-2 : ℝ) := by ring)
    have hhalf_pow : (1 / 2 : ℝ) ^ ((-2 : ℝ) + 1) = 2 := by
      rw [show (-2 : ℝ) + 1 = -(1 : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    rw [hhalf_pow] at hb
    linarith
  have htail4 : ∀ y : ℝ, 4 ≤ |y| → ‖F_line y‖ ≤ ((25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * |y| ^ (-3 / 2 : ℝ) := by
    intro y hy
    have hy_pos : 0 < |y| := by linarith
    have hld := (h_pt y).2.2.2 hy
    have hden := (h_pt y).2.1
    have hm_norm : ‖SmoothExplicitFormula.mellinCesaro ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ =
        1 / (1 / 4 + y ^ 2) := by
      dsimp [SmoothExplicitFormula.mellinCesaro]; rw [norm_div, norm_one, hden]
    dsimp [F_line, FZ_cesaro]
    rw [norm_mul, norm_neg, norm_weightCesaroS hx, hm_norm,
      show ((-1 / 2 : ℂ) + (y : ℂ) * I).re = -(1 / 2 : ℝ) by simp; norm_num]
    have hinv : 1 / (1 / 4 + y ^ 2) ≤ |y| ^ (-2 : ℝ) := by
      rw [show |y| ^ (-2 : ℝ) = 1 / y ^ 2 by
        rw [Real.rpow_neg hy_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, sq_abs, one_div]]
      exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (abs_pos.mp hy_pos)) (by linarith)
    have hm := mul_le_mul hld hinv (by positivity) (by positivity)
    have hrp : ((25 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ)) * |y| ^ (-2 : ℝ) = (25 / 2 : ℝ) * |y| ^ (-3 / 2 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hy_pos]; norm_num
    calc ‖deriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I) / riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ *
          (1 / (1 / 4 + y ^ 2) * x ^ (-(1 / 2 : ℝ)))
        = (‖deriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I) / riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ *
            (1 / (1 / 4 + y ^ 2))) * x ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ ((25 / 2 : ℝ) * |y| ^ (-3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hm.trans_eq hrp) (Real.rpow_nonneg hx.le _)
      _ = ((25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * |y| ^ (-3 / 2 : ℝ) := by ring
  have hint_all : ∀ u v : ℝ, IntervalIntegrable (fun y : ℝ => ‖F_line y‖) volume u v :=
    fun u v => hg_cont.intervalIntegrable u v
  have hsplit_T : ∫ y : ℝ in -T'..T', ‖F_line y‖ =
      (∫ y : ℝ in -T'..(-4 : ℝ), ‖F_line y‖) + (∫ y : ℝ in (-4 : ℝ)..4, ‖F_line y‖) +
        (∫ y : ℝ in (4 : ℝ)..T', ‖F_line y‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all (-T') (-4)) (hint_all (-4) T'),
      ← intervalIntegral.integral_add_adjacent_intervals (hint_all (-4) 4) (hint_all 4 T'), add_assoc]
  have hrpow_int : IntervalIntegrable (fun y : ℝ => y ^ (-3 / 2 : ℝ)) volume 4 T' := by
    refine (continuousOn_id.rpow_const fun y hy => Or.inl ?_).intervalIntegrable
    rw [Set.uIcc_of_le hT] at hy; exact (by linarith [hy.1] : (0 : ℝ) < y).ne'
  have hrpow_val : ∫ y : ℝ in (4 : ℝ)..T', y ^ (-3 / 2 : ℝ) ≤ 1 := by
    have h0 : (0 : ℝ) ∉ Set.uIcc 4 T' := Set.notMem_uIcc_of_lt (by norm_num) (by linarith)
    rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
    have h4 : (4 : ℝ) ^ ((-3 / 2 : ℝ) + 1) = 1 / 2 := by
      rw [show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul zero_le_two]; norm_num
    have hT_nn : 0 ≤ T' ^ ((-3 / 2 : ℝ) + 1) := Real.rpow_nonneg (by linarith) _
    rw [h4, show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]; linarith
  have hpos4 : ∫ y : ℝ in (4 : ℝ)..T', ‖F_line y‖ ≤ (25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    have hm := intervalIntegral.integral_mono_on hT (hint_all 4 T')
      (hrpow_int.const_mul ((25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)))) fun y hy => by
        have habs : |y| = y := abs_of_pos (by linarith [hy.1])
        simpa [habs] using htail4 y (by rw [habs]; exact hy.1)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity) hrpow_val)
  have hneg4 : ∫ y : ℝ in -T'..(-4 : ℝ), ‖F_line y‖ ≤ (25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [show (∫ y : ℝ in -T'..(-4 : ℝ), ‖F_line y‖) = ∫ y : ℝ in (4 : ℝ)..T', ‖F_line (-y)‖ by
      exact (intervalIntegral.integral_comp_neg (fun y => ‖F_line y‖) (a := (4 : ℝ)) (b := T')).symm]
    have hm := intervalIntegral.integral_mono_on hT
      ((hg_cont.comp continuous_neg).intervalIntegrable 4 T')
      (hrpow_int.const_mul ((25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)))) fun y hy => by
        have habs : |-y| = y := by rw [abs_neg, abs_of_pos (by linarith [hy.1])]
        simpa [habs] using htail4 (-y) (by rw [habs]; exact hy.1)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity) hrpow_val)
  have htot_int : ∫ y : ℝ in -T'..T', ‖F_line y‖ ≤ 225 * x ^ (-(1 / 2 : ℝ)) := by
    rw [hsplit_T]; linarith
  have hn_int := (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (a := -T') (b := T') (f := F_line) (by linarith)).trans htot_int
  rw [norm_mul, show ‖1 / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]]
  have h12pi : 1 / (2 * Real.pi) ≤ 1000 / 6282 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_d4]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', F_line y‖
      ≤ (1000 / 6282 : ℝ) * (225 * x ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul h12pi hn_int (norm_nonneg _) (by positivity)
    _ ≤ 36 * x ^ (-(1 / 2 : ℝ)) := by
        have hx_nn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
        nlinarith

private lemma integrable_FZ_cesaro_three_halvesS {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ => FZ_cesaro x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
  let sLine : ℝ → ℂ := fun y => (3 / 2 : ℂ) + (y : ℂ) * I
  have hsLine_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hL_cont : Continuous (fun y : ℝ => LSeries (fun n : ℕ => (Λ n : ℂ)) (sLine y)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hre : 1 < (sLine y).re := by rw [show (sLine y).re = 3 / 2 by simp [sLine]]; norm_num
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hL_eq : LSeries (fun n : ℕ => (Λ n : ℂ)) =ᶠ[𝓝 (sLine y)]
        fun z => -(deriv riemannZeta z / riemannZeta z) := by
      filter_upwards [hopen.mem_nhds hre] with z hz
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz, neg_div]
    have hs1 : sLine y ≠ 1 := fun h => by
      have hr := congrArg Complex.re h; simp [sLine] at hr; norm_num at hr
    have hanz := analyticAt_riemannZeta hs1
    have hne0 := riemannZeta_ne_zero_of_one_lt_re hre
    have hc : ContinuousAt (LSeries (fun n : ℕ => (Λ n : ℂ))) (sLine y) :=
      (((hanz.deriv.differentiableAt.continuousAt.div hanz.differentiableAt.continuousAt hne0).neg).congr
        hL_eq.symm)
    exact hc.comp hsLine_cont.continuousAt
  have hden_ne_all : ∀ y : ℝ, sLine y * (sLine y + 1) ≠ 0 := fun y =>
    mul_ne_zero
      (Complex.ne_zero_of_re_pos (by rw [show (sLine y).re = 3 / 2 by simp [sLine]]; norm_num))
      (Complex.ne_zero_of_re_pos (by rw [show (sLine y + 1).re = 5 / 2 by simp [sLine]; norm_num]; norm_num))
  have hcont_m_val : Continuous (fun y : ℝ => SmoothExplicitFormula.mellinCesaro (sLine y)) := by
    change Continuous (fun y : ℝ => (1 : ℂ) / (sLine y * (sLine y + 1)))
    exact (continuous_const (y := (1 : ℂ))).div
      (hsLine_cont.mul (hsLine_cont.add (continuous_const (y := (1 : ℂ))))) hden_ne_all
  have hw_cont : Continuous (fun y : ℝ => weightCesaroS x (sLine y)) := by
    change Continuous (fun y : ℝ => SmoothExplicitFormula.mellinCesaro (sLine y) * (x : ℂ) ^ sLine y)
    exact hcont_m_val.mul (hsLine_cont.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))
  have hm_cont : Continuous (fun y : ℝ => ‖SmoothExplicitFormula.mellinCesaro (sLine y)‖) :=
    hcont_m_val.norm
  have hvi : Integrable (fun y : ℝ => ‖SmoothExplicitFormula.mellinCesaro (sLine y)‖) := by
    refine Integrable.mono' integrable_inv_one_add_sq hm_cont.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp [SmoothExplicitFormula.mellinCesaro]
    rw [norm_div, norm_one, norm_mul, one_div]
    refine inv_anti₀ (by positivity) ?_
    have h1 : 1 + y ^ 2 ≤ ‖sLine y‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sLine]; nlinarith
    have h2 : 9 / 4 + y ^ 2 ≤ ‖sLine y + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sLine]; nlinarith
    have hr1 : Real.sqrt (1 + y ^ 2) ≤ ‖sLine y‖ :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hr2 : Real.sqrt (1 + y ^ 2) ≤ ‖sLine y + 1‖ :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (norm_nonneg _))
    calc 1 + y ^ 2 = Real.sqrt (1 + y ^ 2) * Real.sqrt (1 + y ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖sLine y‖ * ‖sLine y + 1‖ := mul_le_mul hr1 hr2 (Real.sqrt_nonneg _) (norm_nonneg _)
  have h_eq : (fun y : ℝ => FZ_cesaro x (sLine y)) =
      fun y : ℝ => LSeries (fun n : ℕ => (Λ n : ℂ)) (sLine y) * weightCesaroS x (sLine y) := by
    ext y
    have hre : 1 < (sLine y).re := by rw [show (sLine y).re = 3 / 2 by simp [sLine]]; norm_num
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    dsimp [FZ_cesaro]; rw [hL, neg_div]
  change Integrable (fun y : ℝ => FZ_cesaro x (sLine y))
  rw [h_eq]
  refine Integrable.mono' (hvi.const_mul (4 * x ^ (3 / 2 : ℝ)))
    (hL_cont.mul hw_cont).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hL4 : ‖LSeries (fun n : ℕ => (Λ n : ℂ)) (sLine y)‖ ≤ 4 := by
    have hre : 1 < (sLine y).re := by rw [show (sLine y).re = 3 / 2 by simp [sLine]]; norm_num
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    have heq : LSeries (fun n : ℕ => (Λ n : ℂ)) (sLine y) =
        -(deriv riemannZeta (sLine y) / riemannZeta (sLine y)) := by rw [hL, neg_div]
    rw [heq, norm_neg]
    exact norm_logDeriv_zeta_of_three_halves_le (by rw [show (sLine y).re = 3 / 2 by simp [sLine]])
  rw [norm_mul, norm_weightCesaroS hx, show (sLine y).re = 3 / 2 by simp [sLine]]
  calc ‖LSeries (fun n : ℕ => (Λ n : ℂ)) (sLine y)‖ *
        (‖SmoothExplicitFormula.mellinCesaro (sLine y)‖ * x ^ (3 / 2 : ℝ))
      ≤ 4 * (‖SmoothExplicitFormula.mellinCesaro (sLine y)‖ * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL4 (by positivity)
    _ = (4 * x ^ (3 / 2 : ℝ)) * ‖SmoothExplicitFormula.mellinCesaro (sLine y)‖ := by ring

private lemma cesaro_hor_boundS {x T' : ℝ} {M : ℕ} (hx : 0 < x) (hM : 4 ≤ M) (hTM1 : (M : ℝ) ≤ T')
    (hhor : ∀ (xr yr : ℝ), -1 / 2 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) / riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        20000000 * (M : ℝ)) :
    ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((2 * 20000000 * max (x ^ (-(1 / 2 : ℝ))) (x ^ (3 / 2 : ℝ))) / Real.pi) / (M : ℝ) := by
  set X_max : ℝ := max (x ^ (-(1 / 2 : ℝ))) (x ^ (3 / 2 : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
  have hside : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        2 * ((20000000 * X_max) / (M : ℝ)) := by
    intro yr hyr
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos (lt_of_lt_of_le hM_pos hTM1)
      · rw [abs_neg, abs_of_pos (lt_of_lt_of_le hM_pos hTM1)]
    have hpt : ∀ xr ∈ Set.uIoc (-1 / 2 : ℝ) (3 / 2),
        ‖FZ_cesaro x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ (20000000 * X_max) / (M : ℝ) := by
      intro xr hxr
      rw [Set.uIoc_of_le (by norm_num)] at hxr
      set w : ℂ := (xr : ℂ) + (yr : ℂ) * I
      have hld := hhor xr yr hxr.1.le hxr.2 hyr
      have hd1 : (M : ℝ) ≤ ‖w‖ := by
        have him := Complex.abs_im_le_norm w; simp [w] at him; linarith
      have hd2 : (M : ℝ) ≤ ‖w + 1‖ := by
        have him := Complex.abs_im_le_norm (w + 1); simp [w] at him; linarith
      have hm2 : ‖SmoothExplicitFormula.mellinCesaro w‖ ≤ 1 / (M : ℝ) ^ 2 := by
        dsimp [SmoothExplicitFormula.mellinCesaro]; rw [norm_div, norm_one, norm_mul, sq]
        exact one_div_le_one_div_of_le (mul_pos hM_pos hM_pos)
          (mul_le_mul hd1 hd2 hM_pos.le (norm_nonneg _))
      have hxr_pow : x ^ xr ≤ X_max := by
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 hxr.2).trans (le_max_right _ _)
        · have hle : -(1 / 2 : ℝ) ≤ xr := by linarith [hxr.1]
          exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hle).trans (le_max_left _ _)
      dsimp [FZ_cesaro]; rw [norm_mul, norm_neg, norm_weightCesaroS hx, show w.re = xr by simp [w]]
      have hX_nn : 0 ≤ X_max := le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _)
      calc ‖deriv riemannZeta w / riemannZeta w‖ * (‖SmoothExplicitFormula.mellinCesaro w‖ * x ^ xr)
          ≤ (20000000 * (M : ℝ)) * ((1 / (M : ℝ) ^ 2) * X_max) :=
            mul_le_mul hld (mul_le_mul hm2 hxr_pow (Real.rpow_nonneg hx.le _) (by positivity))
              (by positivity) (by positivity)
        _ = (20000000 * X_max) * ((M : ℝ) / ((M : ℝ) * (M : ℝ))) := by rw [sq]; ring
        _ = (20000000 * X_max) / (M : ℝ) := by
            rw [div_mul_eq_div_div, div_self hM_pos.ne', one_div, div_eq_mul_inv]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |(3 / 2 : ℝ) - (-1 / 2)| = 2 by norm_num] at h1
    simpa [mul_comm] using h1
  rw [norm_mul, show ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
    rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]]
  have hsub := (norm_sub_le _ _).trans
    (add_le_add (hside (-T') (Or.inr rfl)) (hside T' (Or.inl rfl)))
  calc (1 / (2 * Real.pi)) *
        ‖(∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x ((xr : ℂ) + (T' : ℂ) * I))‖
      ≤ (1 / (2 * Real.pi)) * (2 * ((20000000 * X_max) / (M : ℝ)) + 2 * ((20000000 * X_max) / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = ((2 * 20000000 * X_max) / Real.pi) / (M : ℝ) := by ring

/-- Shared deterministic good height `T' ∈ [M, M+1]` and zero set `S_zeros` in `[-1/2, 3/2] × (-T', T')`. -/
private def goodT (hRH : CitedPremises.RiemannZetaZerosOnLine) (M : ℕ) : ℝ :=
  if hM : 4 ≤ M then Classical.choose (exists_good_shift_height_xi_wide hRH hM) else (M : ℝ)

private def zerosInBox (hRH : CitedPremises.RiemannZetaZerosOnLine) (M : ℕ) : Finset ℂ := by
  classical
  let T' := goodT hRH M
  let stripSpec := fun n : ℤ => SmoothExplicitFormula.local_expansion_zeta_at_height ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  exact ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
    (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0)

private lemma mem_zerosInBox_iff (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {M : ℕ} (hM : 4 ≤ M) (ρ : ℂ) :
    ρ ∈ zerosInBox hRH M ↔
      (ρ.re = 1 / 2 ∧ -goodT hRH M < ρ.im ∧ ρ.im < goodT hRH M ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) := by
  classical
  have hspec := Classical.choose_spec (exists_good_shift_height_xi_wide hRH hM)
  have hTM2 : goodT hRH M ≤ (M : ℝ) + 1 := by
    dsimp [goodT]; simp only [hM, ↓reduceDIte]; exact hspec.2.1
  dsimp [zerosInBox]
  simp only [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨hhalf, him1, him2, hne1, hz⟩
  have hfl_mem : Int.floor ρ.im ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
    rw [Finset.mem_Icc]
    exact ⟨Int.le_floor.mpr (by push_cast; linarith), Int.floor_le_iff.mpr (by push_cast; linarith)⟩
  have hball : ρ ∈ closedBall ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre_d : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -3 / 2 := by
        simp [hhalf]; norm_num
      have him_d : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
        simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, show (2 : ℂ).im = 0 by norm_num, zero_add]
        exact abs_le.mpr ⟨by linarith [Int.floor_le ρ.im], by linarith [Int.lt_floor_add_one ρ.im]⟩
      have him_sq : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im]
      rw [hre_d]; nlinarith
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num)))
  refine Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, hfl_mem, Finset.mem_filter.mpr ⟨?_, hball⟩⟩
  exact ((Classical.choose_spec
    (SmoothExplicitFormula.local_expansion_zeta_at_height ((Int.floor ρ.im : ℝ) + 1 / 2))).1 ρ).mpr
    ⟨closedBall_subset_closedBall (by norm_num) hball, hne1, hz⟩

private lemma cesaro_contour_shift_eq
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x : ℝ} (hx : 0 < x)
    {M : ℕ} (hM : 4 ≤ M) :
    let T' := goodT hRH M
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ y : ℝ in -T'..T', FZ_cesaro x ((3 / 2 : ℂ) + (y : ℂ) * I)) -
      (((1 / 2) * x : ℝ) : ℂ) - res0ZetaS =
      (∑ p ∈ zerosInBox hRH M, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaroS x p)) +
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ y : ℝ in -T'..T', FZ_cesaro x ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
      (I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
         (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x ((xr : ℂ) + (T' : ℂ) * I))) := by
  classical
  intro T'
  have hspec : (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), R_had_lo ≤ xr → xr ≤ R_had_hi → (yr = T' ∨ yr = -T') →
        xi ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv xi ((xr : ℂ) + (yr : ℂ) * I) / xi ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            600000000 * (M : ℝ) ∧
          ((xr : ℂ) + (yr : ℂ) * I ≠ 0 ∧ (xr : ℂ) + (yr : ℂ) * I ≠ 1 ∧
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
            (-1 / 2 ≤ xr → xr ≤ 3 / 2 →
              ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
                  riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ 20000000 * (M : ℝ))) := by
    dsimp [T', goodT]; simp only [hM, ↓reduceDIte]
    exact Classical.choose_spec (exists_good_shift_height_xi_wide hRH hM)
  rcases hspec with ⟨hTM1, _, hTM_hor⟩
  have hT'_ge4 : 4 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  have hnot_triv : ∀ z : ℂ, 0 < z.re → ¬∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
    intro z hz ⟨n, hn⟩
    have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  set S_zeros := zerosInBox hRH M
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) :=
    mem_zerosInBox_iff hRH hM
  have h1_notMem : (1 : ℂ) ∉ S_zeros := fun h => ((hS_iff 1).mp h).2.2.2.1 rfl
  have h0_notMem : (0 : ℂ) ∉ S_zeros := fun h => by
    have hr := ((hS_iff 0).mp h).1; simp at hr
  let S_poles : Finset ℂ := insert (1 : ℂ) (insert (0 : ℂ) S_zeros)
  let res : ℂ → ℂ := fun p =>
    if p = 1 then (((1 / 2) * x : ℝ) : ℂ)
    else if p = 0 then res0ZetaS
    else -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaroS x p)
  have hz0_ne : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hrect_regular : ∀ s ∈ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      s ≠ 0 ∧ s ≠ 1 ∧ s + 1 ≠ 0 ∧ riemannZeta s ≠ 0 := by
    rintro s ⟨hsR, hsP⟩
    have hs1 : s ≠ 1 := fun h => hsP (by rw [h]; exact Finset.mem_insert_self _ _)
    have hs0 : s ≠ 0 := fun h => hsP (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hsZ : s ∉ S_zeros := fun h => hsP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    have hsp1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    refine ⟨hs0, hs1, hsp1, fun hz0 => ?_⟩
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hh := (hTM_hor s.re (-T') (by dsimp [R_had_lo]; linarith) (by dsimp [R_had_hi]; linarith)
        (Or.inr rfl)).2.2.2.2.1
      rw [show ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s by apply Complex.ext <;> simp [← hyeq1]] at hh
      exact hh hz0
    · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
      · have hh := (hTM_hor s.re T' (by dsimp [R_had_lo]; linarith) (by dsimp [R_had_hi]; linarith)
          (Or.inl rfl)).2.2.2.2.1
        rw [show ((s.re : ℂ) + (T' : ℂ) * I) = s by apply Complex.ext <;> simp [hyeq2]] at hh
        exact hh hz0
      · rcases lt_or_ge 0 s.re with hspos | hsle0
        · have hhalf := hRH s hz0 (hnot_triv s hspos) hs1
          exact hsZ ((hS_iff s).mpr ⟨hhalf, hylt1, hylt2, hs1, hz0⟩)
        · have h1s_pos : 0 < (1 - s).re := by simp; linarith
          have h1s_ne1 : 1 - s ≠ 1 := fun h => hs0 (sub_eq_self.mp h)
          have hz1_ne : riemannZeta (1 - s) ≠ 0 := fun hz1 => by
            have hhalf1 := hRH (1 - s) hz1 (hnot_triv (1 - s) h1s_pos) h1s_ne1
            simp at hhalf1; linarith
          exact (zeta_neg_logDeriv_reflect (by linarith) (by linarith) hs0 hz1_ne).1 hz0
  have hFZ_diff : DifferentiableOn ℂ (FZ_cesaro x)
      ((Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := by
    intro s hs
    rcases hrect_regular s hs with ⟨hs0, hs1, hsp1, hne0⟩
    have hanz := analyticAt_riemannZeta hs1
    have hdw : DifferentiableAt ℂ (weightCesaroS x) s :=
      ((differentiableAt_const (1 : ℂ)).fun_div
        (differentiableAt_id.fun_mul (differentiableAt_id.fun_add (differentiableAt_const (1 : ℂ))))
        (mul_ne_zero hs0 hsp1)).fun_mul
        (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))
    exact (((hanz.deriv.differentiableAt.fun_div hanz.differentiableAt hne0).fun_neg).fun_mul
      hdw).differentiableWithinAt
  have h_an_w : ∀ p : ℂ, 0 < p.re → AnalyticAt ℂ (weightCesaroS x) p := by
    intro p hp
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd : DifferentiableOn ℂ (weightCesaroS x) {z : ℂ | 0 < z.re} := fun z hz =>
      (((differentiableAt_const (1 : ℂ)).fun_div
        (differentiableAt_id.fun_mul (differentiableAt_id.fun_add (differentiableAt_const (1 : ℂ))))
        (mul_ne_zero (Complex.ne_zero_of_re_pos hz)
          (Complex.ne_zero_of_re_pos (by simp; linarith [Set.mem_ofPred.mp hz])))).fun_mul
        (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).differentiableWithinAt
    exact (hd.analyticOnNhd hopen) p hp
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FZ_cesaro x s = res p / (s - p) + g s := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · obtain ⟨g₁, hg₁, hpole1⟩ := SmoothExplicitFormula.neg_logDeriv_riemannZeta_near_one
      obtain ⟨G, hG, hev⟩ := SmoothExplicitFormula.pos_mul_eq_residue_div_add_analytic hg₁
        (h_an_w 1 (by simp)) hpole1
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      dsimp [FZ_cesaro, res]; simp only [↓reduceIte]
      have hw1 : weightCesaroS x 1 = (((1 / 2) * x : ℝ) : ℂ) := by
        unfold weightCesaroS SmoothExplicitFormula.mellinCesaro
        rw [cpow_one]; push_cast; ring
      rw [one_mul, hw1] at hs; exact hs
    · rcases Finset.mem_insert.mp hp' with rfl | hpZ
      · let W0 : ℂ → ℂ := fun s =>
          (-(deriv riemannZeta s / riemannZeta s)) * ((1 / (s + 1)) * (x : ℂ) ^ s)
        have hanZ0 := analyticAt_riemannZeta zero_ne_one
        have han_cpow : AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ s) 0 := by
          have hd : DifferentiableOn ℂ (fun s : ℂ => (x : ℂ) ^ s) Set.univ := fun z _ =>
            (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableWithinAt
          exact (hd.analyticOnNhd isOpen_univ) 0 (Set.mem_univ 0)
        have hanW0 : AnalyticAt ℂ W0 0 :=
          ((hanZ0.deriv.fun_div hanZ0 hz0_ne).fun_neg).fun_mul
            ((analyticAt_const.fun_div (analyticAt_id.fun_add analyticAt_const) (by norm_num)).fun_mul han_cpow)
        obtain ⟨G, hG, hev⟩ := SmoothExplicitFormula.pos_mul_eq_residue_div_add_analytic
          (φ := fun s => 1 / (s - 0)) (g := fun _ => 0) (W := W0) (p := 0) (k := 1)
          analyticAt_const hanW0 (Eventually.of_forall fun s => by simp)
        refine ⟨G, hG, ?_⟩
        filter_upwards [hev, nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -1)),
          self_mem_nhdsWithin] with s hs hsm1 hs0
        have hs1 : s + 1 ≠ 0 := fun h => hsm1 (eq_neg_of_add_eq_zero_left h)
        have hLHS : (1 / (s - 0)) * W0 s = FZ_cesaro x s := by
          dsimp [W0, FZ_cesaro, weightCesaroS, SmoothExplicitFormula.mellinCesaro]
          field_simp [hs0, hs1]; ring
        have hRHS : (1 * W0 0) / (s - 0) = res 0 / (s - 0) := by
          congr 1; dsimp [W0, res, res0ZetaS]
          simp only [zero_ne_one, ↓reduceIte]; simp
        rw [← hLHS, hs, hRHS]
      · rcases (hS_iff p).mp hpZ with ⟨hhalf, _, _, hp_ne1, _⟩
        have hp_ne0 : p ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
        have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, riemannZeta z = 0 := by
          intro hev
          have hev1 : riemannZeta₁ =ᶠ[𝓝 p] 0 := by
            filter_upwards [hev, isOpen_ne.mem_nhds hp_ne1] with z hz hz1
            have h1 := riemannZeta_eq_inv_sub_mul hz1
            rw [hz, eq_comm, mul_eq_zero] at h1
            exact h1.resolve_left (inv_ne_zero (sub_ne_zero.mpr hz1))
          have han1 : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
            differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
          have h01 := han1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            convex_univ.isPreconnected (Set.mem_univ p) hev1 (Set.mem_univ (1 : ℂ))
          rw [riemannZeta₁_one, Pi.zero_apply] at h01
          exact one_ne_zero h01
        obtain ⟨g₀, hg₀, hld⟩ := SmoothExplicitFormula.logDeriv_eq_order_div_add_analytic _ p
          (analyticAt_riemannZeta hp_ne1) hnot_zero
        obtain ⟨G, hG, hev⟩ := SmoothExplicitFormula.neg_mul_eq_residue_div_add_analytic hg₀
          (h_an_w p (by linarith)) (hld.mono fun _ hs => hs.2)
        refine ⟨G, hG, hev.mono fun s hs => ?_⟩
        dsimp [FZ_cesaro, res]
        simp only [hp_ne1, hp_ne0, ↓reduceIte]
        exact hs
  have hres_eq := SmoothExplicitFormula.residue_rectangle_simple_poles (FZ_cesaro x) (-1 / 2) (3 / 2) (-T') T'
    S_poles res (by norm_num) (by linarith)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · refine ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
      · rcases Finset.mem_insert.mp hp' with rfl | hpZ
        · refine ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
        · rcases (hS_iff p).mp hpZ with ⟨hhalf, h1, h2, _, _⟩
          rw [hhalf]; refine ⟨by norm_num, by norm_num, h1, h2⟩)
    hFZ_diff hpoles
  have hshift := SmoothExplicitFormula.contour_vertical_shift_identity (-1 / 2) (3 / 2) (-T') T'
    (FZ_cesaro x) (∑ p ∈ S_poles, res p) hres_eq
  have hres_split : ∑ p ∈ S_poles, res p =
      (((1 / 2) * x : ℝ) : ℂ) + res0ZetaS +
        ∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaroS x p) := by
    dsimp [S_poles]
    rw [Finset.sum_insert (by simp [one_ne_zero, h1_notMem]),
      Finset.sum_insert h0_notMem]
    have h1 : res 1 = (((1 / 2) * x : ℝ) : ℂ) := by simp [res]
    have h0 : res 0 = res0ZetaS := by simp [res, zero_ne_one]
    have hZ : ∑ p ∈ S_zeros, res p =
        ∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaroS x p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases (hS_iff p).mp hp with ⟨hhalf, _, _, hp_ne1, _⟩
      have hp_ne0 : p ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
      simp [res, hp_ne1, hp_ne0]
    rw [h1, h0, hZ]; ring
  have hc1 : (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) := by norm_num
  have hc2 : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hc1, hc2] at hshift
  rw [hshift, hres_split]; ring

private lemma norm_res0ZetaS_le (hRH : CitedPremises.RiemannZetaZerosOnLine) :
    ‖res0ZetaS‖ ≤ 38 := by
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ goodT hRH M := fun M => by
    dsimp [goodT]; split_ifs with hM
    · exact (Classical.choose_spec (exists_good_shift_height_xi_wide hRH hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto (goodT hRH) atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -goodT hRH M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hFZ_int := integrable_FZ_cesaro_three_halvesS zero_lt_one
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) *
          (∫ y : ℝ in -goodT hRH M..goodT hRH M, FZ_cesaro 1 ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        (((1 / 2) * (1 : ℝ) : ℝ) : ℂ) - res0ZetaS‖)
      atTop (𝓝 ‖((SmoothExplicitFormula.smoothedPsiAll SmoothExplicitFormula.cesaroKernel 1 -
          (1 / 2) * (1 : ℝ) : ℝ) : ℂ) - res0ZetaS‖) := by
    have hv := SmoothExplicitFormula.smoothedPsiAll_cesaro_eq_vertical_integral zero_lt_one
    have heq_int : ∫ y : ℝ, FZ_cesaro 1 ((3 / 2 : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ, (-(deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          SmoothExplicitFormula.mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
          ((1 : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall fun y => by dsimp [FZ_cesaro, weightCesaroS]; ring)
    have ht := ((((intervalIntegral_tendsto_integral hFZ_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).sub_const (((1 / 2) * (1 : ℝ) : ℝ) : ℂ)).sub_const res0ZetaS).norm
    rw [heq_int, ← hv, ← Complex.ofReal_sub] at ht
    exact ht
  let errSeq : ℕ → ℝ := fun M =>
    ((2 * 20000000 * max ((1 : ℝ) ^ (-(1 / 2 : ℝ))) ((1 : ℝ) ^ (3 / 2 : ℝ))) / Real.pi) / (M : ℝ)
  have htend_rhs : Tendsto (fun M : ℕ => (37 : ℝ) + errSeq M) atTop (𝓝 (37 : ℝ)) := by
    have h0 : Tendsto errSeq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  have hmain : ‖((SmoothExplicitFormula.smoothedPsiAll SmoothExplicitFormula.cesaroKernel 1 -
      (1 / 2) * (1 : ℝ) : ℝ) : ℂ) - res0ZetaS‖ ≤ 37 := by
    refine le_of_tendsto_of_tendsto htend_V1 htend_rhs ?_
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with M hM
    rw [cesaro_contour_shift_eq hRH zero_lt_one hM]
    have hspec := Classical.choose_spec (exists_good_shift_height_xi_wide hRH hM)
    have hTM1 : (M : ℝ) ≤ goodT hRH M := by dsimp [goodT]; simp only [hM, ↓reduceDIte]; exact hspec.1
    have hT'_ge4 : 4 ≤ goodT hRH M := le_trans (by exact_mod_cast hM) hTM1
    have hV0 := left_edge_bound_neg_half_cesaroS zero_lt_one hT'_ge4
    rw [Real.one_rpow] at hV0
    have hHor := cesaro_hor_boundS zero_lt_one hM hTM1 fun xr yr hx1 hx2 hyr => by
      have hT_eq : goodT hRH M = Classical.choose (exists_good_shift_height_xi_wide hRH hM) := by
        dsimp [goodT]; simp only [hM, ↓reduceDIte]
      rw [hT_eq] at hyr
      exact (hspec.2.2 xr yr (by dsimp [R_had_lo]; linarith) (by dsimp [R_had_hi]; linarith) hyr).2.2.2.2.2 hx1 hx2
    have hZ_bd : ‖∑ p ∈ zerosInBox hRH M,
        -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaroS 1 p)‖ ≤ 1 := by
      have hhad := hadamard_zero_sum_94_le hRH (zerosInBox hRH M) fun p hp => by
        rcases (mem_zerosInBox_iff hRH hM p).mp hp with ⟨hhalf, _, _, hne1, hz⟩
        exact ⟨hhalf, hne1, hz⟩
      calc ‖∑ p ∈ zerosInBox hRH M,
            -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaroS 1 p)‖
          ≤ ∑ p ∈ zerosInBox hRH M,
              (analyticOrderNatAt riemannZeta p : ℝ) * (3 / (9 / 4 + p.im ^ 2)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
            have hre := ((mem_zerosInBox_iff hRH hM p).mp hp).1
            rw [norm_neg, norm_mul, Complex.norm_natCast, norm_weightCesaroS zero_lt_one,
              Real.one_rpow, mul_one]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            dsimp [SmoothExplicitFormula.mellinCesaro]
            rw [norm_div, norm_one]
            have hden_ge : (9 / 4 + p.im ^ 2) / 3 ≤ ‖p * (p + 1)‖ := by
              have hsq : ((9 / 4 + p.im ^ 2) / 3) ^ 2 ≤ ‖p * (p + 1)‖ ^ 2 := by
                rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm,
                  Complex.normSq_apply, Complex.normSq_apply]
                simp only [add_re, one_re, add_im, one_im, add_zero, hre]
                nlinarith [sq_nonneg p.im]
              nlinarith [norm_nonneg (p * (p + 1))]
            rw [div_le_div_iff₀ (norm_pos_iff.mpr (mul_ne_zero
              (Complex.ne_zero_of_re_pos (by linarith))
              (Complex.ne_zero_of_re_pos (by simp [hre]; norm_num)))) (by positivity)]
            linarith
        _ = 3 * ∑ p ∈ zerosInBox hRH M,
              (analyticOrderNatAt riemannZeta p : ℝ) / (9 / 4 + p.im ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 3 * (51 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hhad (by norm_num)
        _ ≤ 1 := by norm_num
    have t1 := norm_add_le
      ((∑ p ∈ zerosInBox hRH M, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaroS 1 p)) +
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ in -goodT hRH M..goodT hRH M, FZ_cesaro 1 ((-1 / 2 : ℂ) + (y : ℂ) * I))
      ((I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro 1 ((xr : ℂ) + ((-goodT hRH M : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro 1 ((xr : ℂ) + (goodT hRH M : ℂ) * I))))
    have t2 := norm_add_le
      (∑ p ∈ zerosInBox hRH M, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaroS 1 p))
      ((1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -goodT hRH M..goodT hRH M, FZ_cesaro 1 ((-1 / 2 : ℂ) + (y : ℂ) * I))
    dsimp [errSeq]
    linarith
  have hpsi1_zero : SmoothExplicitFormula.smoothedPsiAll SmoothExplicitFormula.cesaroKernel 1 = 0 := by
    unfold SmoothExplicitFormula.smoothedPsiAll
    rw [Nat.floor_one, Finset.Icc_self, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one, zero_mul]
  rw [hpsi1_zero] at hmain
  have htri := norm_sub_le (((0 - (1 / 2) * (1 : ℝ) : ℝ) : ℂ))
    (((0 - (1 / 2) * (1 : ℝ) : ℝ) : ℂ) - res0ZetaS)
  rw [sub_sub_cancel] at htri
  have hc : ‖((0 - (1 / 2) * (1 : ℝ) : ℝ) : ℂ)‖ = 1 / 2 := by norm_num
  linarith

private lemma abs_cesaroPsi1_diff_sub_le
    (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hTcut : 22 ≤ 2 * x₂ / (x₂ - x₁)) :
    |SmoothExplicitFormula.cesaroPsi1 x₂ - SmoothExplicitFormula.cesaroPsi1 x₁ -
        ((1 / 2) * x₂ ^ 2 - (1 / 2) * x₁ ^ 2)| ≤
      (x₂ - x₁) * Real.sqrt x₂ *
        (11271 / 10000 +
          (1 / (2 * Real.pi)) * (Real.log ((2 * x₂ / (x₂ - x₁)) / (2 * Real.pi)) + 1) ^ 2 +
          280 / 1000 + 810 / 1000) +
      38 * (x₂ - x₁) + 36 * (Real.sqrt x₂ + Real.sqrt x₁) := by
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  have hh_pos : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
  set Z_bd : ℝ := (x₂ - x₁) * Real.sqrt x₂ *
    (11271 / 10000 +
      (1 / (2 * Real.pi)) * (Real.log ((2 * x₂ / (x₂ - x₁)) / (2 * Real.pi)) + 1) ^ 2 +
      280 / 1000 + 810 / 1000)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ goodT hRH M := fun M => by
    dsimp [goodT]; split_ifs with hM
    · exact (Classical.choose_spec (exists_good_shift_height_xi_wide hRH hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto (goodT hRH) atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -goodT hRH M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hV_tend : ∀ {y : ℝ} (hy : 0 < y),
      Tendsto (fun M : ℕ =>
        (y : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
            (∫ t : ℝ in -goodT hRH M..goodT hRH M, FZ_cesaro y ((3 / 2 : ℂ) + (t : ℂ) * I)) -
          (((1 / 2) * y : ℝ) : ℂ) - res0ZetaS))
        atTop (𝓝 (((SmoothExplicitFormula.cesaroPsi1 y - (1 / 2) * y ^ 2 : ℝ) : ℂ) - (y : ℂ) * res0ZetaS)) := by
    intro y hy
    have hFZ_int := integrable_FZ_cesaro_three_halvesS hy
    have hv := SmoothExplicitFormula.smoothedPsiAll_cesaro_eq_vertical_integral hy
    have heq_int : ∫ t : ℝ, FZ_cesaro y ((3 / 2 : ℂ) + (t : ℂ) * I) =
        ∫ t : ℝ, (-(deriv riemannZeta ((3 / 2 : ℂ) + (t : ℂ) * I) /
            riemannZeta ((3 / 2 : ℂ) + (t : ℂ) * I))) *
          SmoothExplicitFormula.mellinCesaro ((3 / 2 : ℂ) + (t : ℂ) * I) *
          (y : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall fun t => by dsimp [FZ_cesaro, weightCesaroS]; ring)
    have ht := ((((intervalIntegral_tendsto_integral hFZ_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).sub_const (((1 / 2) * y : ℝ) : ℂ)).sub_const res0ZetaS).const_mul (y : ℂ)
    rw [heq_int, ← hv] at ht
    have hlim : (y : ℂ) * (((SmoothExplicitFormula.smoothedPsiAll SmoothExplicitFormula.cesaroKernel y : ℝ) : ℂ) -
        (((1 / 2) * y : ℝ) : ℂ) - res0ZetaS) =
        ((SmoothExplicitFormula.cesaroPsi1 y - (1 / 2) * y ^ 2 : ℝ) : ℂ) - (y : ℂ) * res0ZetaS := by
      rw [SmoothExplicitFormula.cesaroPsi1_eq_mul_smoothedPsiAll hy]
      push_cast; ring
    rwa [hlim] at ht
  have htend_diff : Tendsto (fun M : ℕ =>
      ‖(x₂ : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
            (∫ t : ℝ in -goodT hRH M..goodT hRH M, FZ_cesaro x₂ ((3 / 2 : ℂ) + (t : ℂ) * I)) -
          (((1 / 2) * x₂ : ℝ) : ℂ) - res0ZetaS) -
       (x₁ : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
            (∫ t : ℝ in -goodT hRH M..goodT hRH M, FZ_cesaro x₁ ((3 / 2 : ℂ) + (t : ℂ) * I)) -
          (((1 / 2) * x₁ : ℝ) : ℂ) - res0ZetaS)‖)
      atTop (𝓝 ‖((SmoothExplicitFormula.cesaroPsi1 x₂ - SmoothExplicitFormula.cesaroPsi1 x₁ -
          ((1 / 2) * x₂ ^ 2 - (1 / 2) * x₁ ^ 2) : ℝ) : ℂ) - ((x₂ - x₁ : ℝ) : ℂ) * res0ZetaS‖) := by
    have ht := ((hV_tend hx₂).sub (hV_tend hx₁)).norm
    have hlim : (((SmoothExplicitFormula.cesaroPsi1 x₂ - (1 / 2) * x₂ ^ 2 : ℝ) : ℂ) - (x₂ : ℂ) * res0ZetaS) -
        (((SmoothExplicitFormula.cesaroPsi1 x₁ - (1 / 2) * x₁ ^ 2 : ℝ) : ℂ) - (x₁ : ℂ) * res0ZetaS) =
        ((SmoothExplicitFormula.cesaroPsi1 x₂ - SmoothExplicitFormula.cesaroPsi1 x₁ -
          ((1 / 2) * x₂ ^ 2 - (1 / 2) * x₁ ^ 2) : ℝ) : ℂ) - ((x₂ - x₁ : ℝ) : ℂ) * res0ZetaS := by
      push_cast; ring
    rwa [hlim] at ht
  set C_hor : ℝ :=
    x₂ * ((2 * 20000000 * max (x₂ ^ (-(1 / 2 : ℝ))) (x₂ ^ (3 / 2 : ℝ))) / Real.pi) +
    x₁ * ((2 * 20000000 * max (x₁ ^ (-(1 / 2 : ℝ))) (x₁ ^ (3 / 2 : ℝ))) / Real.pi)
  have htend_rhs : Tendsto (fun M : ℕ => Z_bd + 36 * (Real.sqrt x₂ + Real.sqrt x₁) + C_hor / (M : ℝ))
      atTop (𝓝 (Z_bd + 36 * (Real.sqrt x₂ + Real.sqrt x₁))) := by
    have h0 : Tendsto (fun M : ℕ => C_hor / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  have hmain : ‖((SmoothExplicitFormula.cesaroPsi1 x₂ - SmoothExplicitFormula.cesaroPsi1 x₁ -
        ((1 / 2) * x₂ ^ 2 - (1 / 2) * x₁ ^ 2) : ℝ) : ℂ) - ((x₂ - x₁ : ℝ) : ℂ) * res0ZetaS‖ ≤
      Z_bd + 36 * (Real.sqrt x₂ + Real.sqrt x₁) := by
    refine le_of_tendsto_of_tendsto htend_diff htend_rhs ?_
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with M hM
    rw [cesaro_contour_shift_eq hRH hx₂ hM, cesaro_contour_shift_eq hRH hx₁ hM]
    have hspec := Classical.choose_spec (exists_good_shift_height_xi_wide hRH hM)
    have hTM1 : (M : ℝ) ≤ goodT hRH M := by dsimp [goodT]; simp only [hM, ↓reduceDIte]; exact hspec.1
    have hT'_ge4 : 4 ≤ goodT hRH M := le_trans (by exact_mod_cast hM) hTM1
    have hhor_cond : ∀ (xr yr : ℝ), -1 / 2 ≤ xr → xr ≤ 3 / 2 →
        (yr = goodT hRH M ∨ yr = -goodT hRH M) →
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) / riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          20000000 * (M : ℝ) := fun xr yr hx1' hx2' hyr => by
      have hT_eq : goodT hRH M = Classical.choose (exists_good_shift_height_xi_wide hRH hM) := by
        dsimp [goodT]; simp only [hM, ↓reduceDIte]
      rw [hT_eq] at hyr
      exact (hspec.2.2 xr yr (by dsimp [R_had_lo]; linarith) (by dsimp [R_had_hi]; linarith) hyr).2.2.2.2.2 hx1' hx2'
    -- Regroup the difference into ZeroSum + LeftEdges + HorizontalEdges
    set S_z := zerosInBox hRH M
    set Zsum2 := ∑ p ∈ S_z, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaroS x₂ p)
    set Zsum1 := ∑ p ∈ S_z, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaroS x₁ p)
    set V2 := (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ in -goodT hRH M..goodT hRH M, FZ_cesaro x₂ ((-1 / 2 : ℂ) + (t : ℂ) * I)
    set V1 := (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ in -goodT hRH M..goodT hRH M, FZ_cesaro x₁ ((-1 / 2 : ℂ) + (t : ℂ) * I)
    set H2 := (I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x₂ ((xr : ℂ) + ((-goodT hRH M : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x₂ ((xr : ℂ) + (goodT hRH M : ℂ) * I)))
    set H1 := (I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x₁ ((xr : ℂ) + ((-goodT hRH M : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ_cesaro x₁ ((xr : ℂ) + (goodT hRH M : ℂ) * I)))
    have hreg : (x₂ : ℂ) * (Zsum2 + V2 + H2) - (x₁ : ℂ) * (Zsum1 + V1 + H1) =
        ((x₂ : ℂ) * Zsum2 - (x₁ : ℂ) * Zsum1) +
        ((x₂ : ℂ) * V2 - (x₁ : ℂ) * V1) +
        ((x₂ : ℂ) * H2 - (x₁ : ℂ) * H1) := by ring
    rw [hreg]
    -- Zero sum equals `∑ p ∈ S_z, -(m_p * diffWeightCesaro x₁ x₂ p)`
    have hZ_eq : (x₂ : ℂ) * Zsum2 - (x₁ : ℂ) * Zsum1 =
        ∑ p ∈ S_z, -((analyticOrderNatAt riemannZeta p : ℂ) * diffWeightCesaro x₁ x₂ p) := by
      dsimp [Zsum2, Zsum1]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hw : ∀ {y : ℝ} (hy : 0 < y), (y : ℂ) * weightCesaroS y p = (y : ℂ) ^ (p + 1) / (p * (p + 1)) := by
        intro y hy
        unfold weightCesaroS SmoothExplicitFormula.mellinCesaro
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), Complex.cpow_one]
        ring
      have h2 := hw hx₂
      have h1 := hw hx₁
      unfold diffWeightCesaro
      linear_combination -(analyticOrderNatAt riemannZeta p : ℂ) * h2 +
        (analyticOrderNatAt riemannZeta p : ℂ) * h1
    have hZ_le : ‖(x₂ : ℂ) * Zsum2 - (x₁ : ℂ) * Zsum1‖ ≤ Z_bd := by
      rw [hZ_eq]
      exact finite_zero_sum_diffWeight_le hRH hx₁ hx₁₂ hTcut S_z fun p hp => by
        rcases (mem_zerosInBox_iff hRH hM p).mp hp with ⟨hhalf, _, _, hne1, hz⟩
        exact ⟨hhalf, hne1, hz⟩
    have hV2_le : ‖(x₂ : ℂ) * V2‖ ≤ 36 * Real.sqrt x₂ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx₂.le]
      have h1 := mul_le_mul_of_nonneg_left (left_edge_bound_neg_half_cesaroS hx₂ hT'_ge4) hx₂.le
      have hr : x₂ * (36 * x₂ ^ (-(1 / 2 : ℝ))) = 36 * Real.sqrt x₂ := by
        have hr0 : x₂ * x₂ ^ (-(1 / 2 : ℝ)) = Real.sqrt x₂ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx₂.le (by norm_num)]; norm_num
        linarith [show x₂ * (36 * x₂ ^ (-(1 / 2 : ℝ))) = 36 * (x₂ * x₂ ^ (-(1 / 2 : ℝ))) by ring]
      exact h1.trans_eq hr
    have hV1_le : ‖(x₁ : ℂ) * V1‖ ≤ 36 * Real.sqrt x₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx₁.le]
      have h1 := mul_le_mul_of_nonneg_left (left_edge_bound_neg_half_cesaroS hx₁ hT'_ge4) hx₁.le
      have hr : x₁ * (36 * x₁ ^ (-(1 / 2 : ℝ))) = 36 * Real.sqrt x₁ := by
        have hr0 : x₁ * x₁ ^ (-(1 / 2 : ℝ)) = Real.sqrt x₁ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx₁.le (by norm_num)]; norm_num
        linarith [show x₁ * (36 * x₁ ^ (-(1 / 2 : ℝ))) = 36 * (x₁ * x₁ ^ (-(1 / 2 : ℝ))) by ring]
      exact h1.trans_eq hr
    have hV_le : ‖(x₂ : ℂ) * V2 - (x₁ : ℂ) * V1‖ ≤ 36 * (Real.sqrt x₂ + Real.sqrt x₁) :=
      (norm_sub_le _ _).trans (by linarith)
    have hH2_le : ‖(x₂ : ℂ) * H2‖ ≤
        x₂ * (((2 * 20000000 * max (x₂ ^ (-(1 / 2 : ℝ))) (x₂ ^ (3 / 2 : ℝ))) / Real.pi) / (M : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx₂.le]
      exact mul_le_mul_of_nonneg_left (cesaro_hor_boundS hx₂ hM hTM1 hhor_cond) hx₂.le
    have hH1_le : ‖(x₁ : ℂ) * H1‖ ≤
        x₁ * (((2 * 20000000 * max (x₁ ^ (-(1 / 2 : ℝ))) (x₁ ^ (3 / 2 : ℝ))) / Real.pi) / (M : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx₁.le]
      exact mul_le_mul_of_nonneg_left (cesaro_hor_boundS hx₁ hM hTM1 hhor_cond) hx₁.le
    have hH_le : ‖(x₂ : ℂ) * H2 - (x₁ : ℂ) * H1‖ ≤ C_hor / (M : ℝ) := by
      have hring :
          x₂ * (((2 * 20000000 * max (x₂ ^ (-(1 / 2 : ℝ))) (x₂ ^ (3 / 2 : ℝ))) / Real.pi) / (M : ℝ)) +
          x₁ * (((2 * 20000000 * max (x₁ ^ (-(1 / 2 : ℝ))) (x₁ ^ (3 / 2 : ℝ))) / Real.pi) / (M : ℝ)) =
            C_hor / (M : ℝ) := by
        dsimp [C_hor]; ring
      exact (norm_sub_le _ _).trans (by linarith) 
    have t1 := norm_add_le
      (((x₂ : ℂ) * Zsum2 - (x₁ : ℂ) * Zsum1) + ((x₂ : ℂ) * V2 - (x₁ : ℂ) * V1))
      ((x₂ : ℂ) * H2 - (x₁ : ℂ) * H1)
    have t2 := norm_add_le
      ((x₂ : ℂ) * Zsum2 - (x₁ : ℂ) * Zsum1)
      ((x₂ : ℂ) * V2 - (x₁ : ℂ) * V1)
    linarith
  set Δ : ℝ := SmoothExplicitFormula.cesaroPsi1 x₂ - SmoothExplicitFormula.cesaroPsi1 x₁ -
    ((1 / 2) * x₂ ^ 2 - (1 / 2) * x₁ ^ 2)
  have hres_le : ‖((x₂ - x₁ : ℝ) : ℂ) * res0ZetaS‖ ≤ 38 * (x₂ - x₁) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
    linarith [mul_le_mul_of_nonneg_left (norm_res0ZetaS_le hRH) hh_pos.le]
  have htri := norm_add_le ((Δ : ℂ) - ((x₂ - x₁ : ℝ) : ℂ) * res0ZetaS)
    (((x₂ - x₁ : ℝ) : ℂ) * res0ZetaS)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at htri
  linarith

/-! ## Section 5: Master Pure-GRH Schoenfeld Bound (`x ≥ Real.exp 19`) -/

private lemma schoenfeld_quad_poly {u : ℝ} (hu : 19 ≤ u) :
    (3 : ℝ) +
      (100023 / 100000 : ℝ) *
        (11271 / 10000 +
          (1 / (2 * (3141592 / 1000000 : ℝ))) * (u / 2 - 1935 / 1000) ^ 2 +
          280 / 1000 + 810 / 1000) +
      (38 / 10000 : ℝ) ≤
      (199 / 5000 : ℝ) * u ^ 2 := by
  nlinarith [sq_nonneg (u - 19)]

private lemma unsmooth_step_bound
    (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {x x₁ x₂ : ℝ} (hx : Real.exp 19 ≤ x)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hh_eq : x₂ - x₁ = 6 * Real.sqrt x)
    (hx₂_le : x₂ ≤ x + 6 * Real.sqrt x)
    (hTcut : 22 ≤ 2 * x₂ / (x₂ - x₁)) :
    |SmoothExplicitFormula.cesaroPsi1 x₂ - SmoothExplicitFormula.cesaroPsi1 x₁ -
        ((1 / 2) * x₂ ^ 2 - (1 / 2) * x₁ ^ 2)| / (6 * Real.sqrt x) +
      3 * Real.sqrt x ≤
      (199 / 5000 : ℝ) * Real.sqrt x * (Real.log x) ^ 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 19) hx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_ge : (13359 : ℝ) ≤ Real.sqrt x := sqrt_ge_13359_of_exp_19 hx
  have hu_ge : (19 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 19) hx
    rwa [Real.log_exp] at this
  have hbase := abs_cesaroPsi1_diff_sub_le hRH hx₁ hx₁₂ hTcut
  rw [hh_eq] at hbase hTcut
  set u : ℝ := Real.log x
  set T_cut : ℝ := 2 * x₂ / (6 * Real.sqrt x)
  -- `√x₂ ≤ (100023 / 100000) * √x`
  have hsqrt_x2 : Real.sqrt x₂ ≤ (100023 / 100000 : ℝ) * Real.sqrt x := by
    have hratio : 6 / Real.sqrt x ≤ 6 / 13359 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge
    have hx2_mul : x₂ ≤ (1 + 6 / 13359 : ℝ) * x := by
      have h6x : 6 * Real.sqrt x = (6 / Real.sqrt x) * x := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        field_simp [hsqrt_pos.ne']; linarith
      nlinarith
    have hsq : x₂ ≤ ((100023 / 100000 : ℝ) * Real.sqrt x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx_pos.le]
      nlinarith
    calc Real.sqrt x₂ ≤ Real.sqrt (((100023 / 100000 : ℝ) * Real.sqrt x) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = (100023 / 100000 : ℝ) * Real.sqrt x := Real.sqrt_sq (by positivity)
  have hsqrt_x1 : Real.sqrt x₁ ≤ (100023 / 100000 : ℝ) * Real.sqrt x :=
    (Real.sqrt_le_sqrt hx₁₂.le).trans hsqrt_x2
  -- Bound `log(T_cut / (2π)) + 1 ≤ u / 2 - 1935 / 1000`
  have hTcut_le : T_cut ≤ (Real.sqrt x / 3) * (1 + 6 / 13359) := by
    dsimp [T_cut]
    have h1 : 2 * x₂ / (6 * Real.sqrt x) ≤ 2 * (x + 6 * Real.sqrt x) / (6 * Real.sqrt x) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * (x + 6 * Real.sqrt x) / (6 * Real.sqrt x) =
        (Real.sqrt x / 3) * (1 + 6 / Real.sqrt x) := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hsqrt_pos.ne']; nlinarith
    have h3 : 6 / Real.sqrt x ≤ 6 / 13359 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hlogT_nn : 0 ≤ Real.log (T_cut / (2 * Real.pi)) + 1 := by
    have h1 : 1 ≤ T_cut / (2 * Real.pi) := by
      rw [one_le_div (by positivity)]; linarith [Real.pi_lt_d2]
    linarith [Real.log_nonneg h1]
  have hlogT_le : Real.log (T_cut / (2 * Real.pi)) + 1 ≤ u / 2 - 1935 / 1000 := by
    have hT_pos : 0 < T_cut := by linarith
    have hstep1 : Real.log (T_cut / (2 * Real.pi)) ≤
        Real.log (((Real.sqrt x / 3) * (1 + 6 / 13359)) / (2 * Real.pi)) :=
      Real.log_le_log (div_pos hT_pos (by positivity))
        (div_le_div_of_nonneg_right hTcut_le (by positivity))
    have hstep2 : Real.log (((Real.sqrt x / 3) * (1 + 6 / 13359)) / (2 * Real.pi)) =
        u / 2 + Real.log (1 + 6 / 13359) - (Real.log 2 + Real.log 3 + Real.log Real.pi) := by
      have heq : ((Real.sqrt x / 3) * (1 + 6 / 13359)) / (2 * Real.pi) =
          (Real.sqrt x * (1 + 6 / 13359)) / (2 * 3 * Real.pi) := by ring
      rw [heq, Real.log_div (by positivity) (by positivity),
        Real.log_mul hsqrt_pos.ne' (by norm_num),
        Real.log_mul (by norm_num) Real.pi_pos.ne',
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_sqrt hx_pos.le]
    rw [hstep2] at hstep1
    have hlog_small : Real.log (1 + 6 / 13359 : ℝ) ≤ 6 / 13359 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 6 / 13359 by norm_num)]
    linarith [Real.log_two_gt_d9, log_3_ge, log_pi_ge_11447_10000]
  have hsq_le : (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 ≤ (u / 2 - 1935 / 1000) ^ 2 :=
    pow_le_pow_left₀ hlogT_nn hlogT_le 2
  have h12pi : 1 / (2 * Real.pi) ≤ 1 / (2 * (3141592 / 1000000 : ℝ)) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d6])
  have hbracket :
      11271 / 10000 +
        (1 / (2 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
        280 / 1000 + 810 / 1000 ≤
      11271 / 10000 +
        (1 / (2 * (3141592 / 1000000 : ℝ))) * (u / 2 - 1935 / 1000) ^ 2 +
        280 / 1000 + 810 / 1000 := by
    have hmul := mul_le_mul h12pi hsq_le (sq_nonneg _) (by positivity)
    linarith
  have htail : (38 * (6 * Real.sqrt x) + 36 * (Real.sqrt x₂ + Real.sqrt x₁)) / (6 * Real.sqrt x) ≤
      (38 / 10000 : ℝ) * Real.sqrt x := by
    have hnum : 38 * (6 * Real.sqrt x) + 36 * (Real.sqrt x₂ + Real.sqrt x₁) ≤
        (38 * 6 + 36 * (2 * (100023 / 100000 : ℝ))) * Real.sqrt x := by linarith
    calc (38 * (6 * Real.sqrt x) + 36 * (Real.sqrt x₂ + Real.sqrt x₁)) / (6 * Real.sqrt x)
        ≤ ((38 * 6 + 36 * (2 * (100023 / 100000 : ℝ))) * Real.sqrt x) / (6 * Real.sqrt x) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (38 * 6 + 36 * (2 * (100023 / 100000 : ℝ))) / 6 := by field_simp [hsqrt_pos.ne']
      _ ≤ (38 / 10000 : ℝ) * Real.sqrt x := by linarith
  have hdiv_base :
      |SmoothExplicitFormula.cesaroPsi1 x₂ - SmoothExplicitFormula.cesaroPsi1 x₁ -
          ((1 / 2) * x₂ ^ 2 - (1 / 2) * x₁ ^ 2)| / (6 * Real.sqrt x) ≤
        Real.sqrt x₂ *
          (11271 / 10000 +
            (1 / (2 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
            280 / 1000 + 810 / 1000) +
        (38 * (6 * Real.sqrt x) + 36 * (Real.sqrt x₂ + Real.sqrt x₁)) / (6 * Real.sqrt x) := by
    have h1 := div_le_div_of_nonneg_right hbase (show (0 : ℝ) ≤ 6 * Real.sqrt x by positivity)
    have h2 : ((6 * Real.sqrt x) * Real.sqrt x₂ *
          (11271 / 10000 +
            (1 / (2 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
            280 / 1000 + 810 / 1000) +
        38 * (6 * Real.sqrt x) + 36 * (Real.sqrt x₂ + Real.sqrt x₁)) / (6 * Real.sqrt x) =
        Real.sqrt x₂ *
          (11271 / 10000 +
            (1 / (2 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
            280 / 1000 + 810 / 1000) +
        (38 * (6 * Real.sqrt x) + 36 * (Real.sqrt x₂ + Real.sqrt x₁)) / (6 * Real.sqrt x) := by
      field_simp [hsqrt_pos.ne']; ring
    exact h1.trans_eq h2
  have hmain_term :
      Real.sqrt x₂ *
          (11271 / 10000 +
            (1 / (2 * Real.pi)) * (Real.log (T_cut / (2 * Real.pi)) + 1) ^ 2 +
            280 / 1000 + 810 / 1000) ≤
        ((100023 / 100000 : ℝ) * Real.sqrt x) *
          (11271 / 10000 +
            (1 / (2 * (3141592 / 1000000 : ℝ))) * (u / 2 - 1935 / 1000) ^ 2 +
            280 / 1000 + 810 / 1000) :=
    mul_le_mul hsqrt_x2 hbracket (by positivity) (by positivity)
  have hquad := mul_le_mul_of_nonneg_left (schoenfeld_quad_poly hu_ge) hsqrt_pos.le
  linarith

/-- **Pure-GRH Schoenfeld-Scale Chebyshev `ψ(x)` Bound (`RiemannZetaZerosOnLine`)**:
for every `x ≥ Real.exp 19`,
`|Chebyshev.psi x - x| ≤ (199 / 5000) * Real.sqrt x * (Real.log x) ^ 2`. -/
theorem abs_chebyshev_psi_sub_le_schoenfeld
    (hRH : CitedPremises.RiemannZetaZerosOnLine) :
    ∀ x : ℝ, Real.exp 19 ≤ x →
      |Chebyshev.psi x - x| ≤
        (199 / 5000 : ℝ) * Real.sqrt x * (Real.log x) ^ 2 := by
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 19) hx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_ge : (13359 : ℝ) ≤ Real.sqrt x := sqrt_ge_13359_of_exp_19 hx
  set h : ℝ := 6 * Real.sqrt x
  have hh_pos : 0 < h := by positivity
  have hh_lt_x : h < x := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    dsimp [h]; nlinarith
  rcases SmoothExplicitFormula.cesaroPsi1_diff_bounds hh_pos.le hh_lt_x.le with ⟨hd_lo, hd_hi⟩
  -- Upper bound via `(x, x + h)`
  have hTcut_hi : 22 ≤ 2 * (x + h) / ((x + h) - x) := by
    rw [show (x + h) - x = h by ring, le_div_iff₀ hh_pos]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    dsimp [h]; nlinarith
  have hstep_hi := unsmooth_step_bound hRH hx hx_pos (by linarith : x < x + h)
    (by dsimp [h]; ring) (by dsimp [h]; linarith) hTcut_hi
  have hub : Chebyshev.psi x - x ≤ (199 / 5000 : ℝ) * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : Chebyshev.psi x ≤ (SmoothExplicitFormula.cesaroPsi1 (x + h) -
        SmoothExplicitFormula.cesaroPsi1 x) / h :=
      (le_div_iff₀ hh_pos).mpr (by linarith)
    have h2 : (SmoothExplicitFormula.cesaroPsi1 (x + h) - SmoothExplicitFormula.cesaroPsi1 x) / h - x =
        (SmoothExplicitFormula.cesaroPsi1 (x + h) - SmoothExplicitFormula.cesaroPsi1 x -
          ((1 / 2) * (x + h) ^ 2 - (1 / 2) * x ^ 2)) / h + h / 2 := by
      field_simp [hh_pos.ne']; ring
    have h3 : (SmoothExplicitFormula.cesaroPsi1 (x + h) - SmoothExplicitFormula.cesaroPsi1 x -
          ((1 / 2) * (x + h) ^ 2 - (1 / 2) * x ^ 2)) / h ≤
        |SmoothExplicitFormula.cesaroPsi1 (x + h) - SmoothExplicitFormula.cesaroPsi1 x -
          ((1 / 2) * (x + h) ^ 2 - (1 / 2) * x ^ 2)| / h :=
      div_le_div_of_nonneg_right (le_abs_self _) hh_pos.le
    have hh2 : h / 2 = 3 * Real.sqrt x := by dsimp [h]; ring
    linarith
  -- Lower bound via `(x - h, x)`
  have hTcut_lo : 22 ≤ 2 * x / (x - (x - h)) := by
    rw [show x - (x - h) = h by ring, le_div_iff₀ hh_pos]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    dsimp [h]; nlinarith
  have hstep_lo := unsmooth_step_bound hRH hx (by linarith : 0 < x - h) (by linarith : x - h < x)
    (by dsimp [h]; ring) (by linarith) hTcut_lo
  have hlb : -((199 / 5000 : ℝ) * Real.sqrt x * (Real.log x) ^ 2) ≤ Chebyshev.psi x - x := by
    have h1 : (SmoothExplicitFormula.cesaroPsi1 x -
        SmoothExplicitFormula.cesaroPsi1 (x - h)) / h ≤ Chebyshev.psi x :=
      (div_le_iff₀ hh_pos).mpr (by linarith)
    have h2 : (SmoothExplicitFormula.cesaroPsi1 x - SmoothExplicitFormula.cesaroPsi1 (x - h)) / h - x =
        (SmoothExplicitFormula.cesaroPsi1 x - SmoothExplicitFormula.cesaroPsi1 (x - h) -
          ((1 / 2) * x ^ 2 - (1 / 2) * (x - h) ^ 2)) / h - h / 2 := by
      field_simp [hh_pos.ne']; ring
    have h3 : -(|SmoothExplicitFormula.cesaroPsi1 x - SmoothExplicitFormula.cesaroPsi1 (x - h) -
          ((1 / 2) * x ^ 2 - (1 / 2) * (x - h) ^ 2)| / h) ≤
        (SmoothExplicitFormula.cesaroPsi1 x - SmoothExplicitFormula.cesaroPsi1 (x - h) -
          ((1 / 2) * x ^ 2 - (1 / 2) * (x - h) ^ 2)) / h := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_abs_le _) hh_pos.le
    have hh2 : h / 2 = 3 * Real.sqrt x := by dsimp [h]; ring
    linarith
  exact abs_le.mpr ⟨hlb, hub⟩

/-- **Master Pure-GRH Schoenfeld-Scale Chebyshev `ψ(x)` Bound (`UpstreamGRHPremise`)**:
matches `PsiSchoenfeldBound19` definitionally with zero external zero-counting or
Schoenfeld premises. -/
theorem abs_chebyshev_psi_sub_le_schoenfeld_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ x : ℝ, Real.exp 19 ≤ x →
      |Chebyshev.psi x - x| ≤
        (199 / 5000 : ℝ) * Real.sqrt x * (Real.log x) ^ 2 :=
  abs_chebyshev_psi_sub_le_schoenfeld (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH)

end

end BuchstabSwitchingK2.FiniteSlabs
