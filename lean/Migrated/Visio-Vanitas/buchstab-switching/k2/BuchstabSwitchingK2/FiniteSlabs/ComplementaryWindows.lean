import BuchstabSwitchingK2.FiniteSlabs.GridInterval
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Complementary Ramp Partitions, Weight Majorants & Smoothed Main-Term Enclosures (`ComplementaryWindows.lean`)

Formalizes the analytic window and weight layer of the uniform finite-slab Chen `1 + 2` engine
over `[4 * 10^18, 10^400]` (`42.83 ≤ log N ≤ 922`) in Lean `v4.36.0`:

1. **Piecewise-Linear Ramps & Complementary Partition of Unity**:
   - `rampDown`, `rampUp`, `trapezoidWindow`;
   - Two-variable identity `h₁ * h₂ + (1 - h₁) * h₂ + h₁ * (1 - h₂) = 1` whenever `h₁ = 1 ∨ h₂ = 1`,
     and its general `Finset` product generalization (`complementary_ramp_partition_finset`);
   - Exact ordered-triple `(q, r, s)` covering at the short/long cutoff `T = (b - q_lo) / 2`
     with transition width `w ≥ 0` (`complementary_triple_cover`);
   - Exact `∫ (trapezoidWindow a b wLo wHi u / u) du = windowIntegral a b wLo wHi ≤ log ((b + wHi) / (a - wLo))`.
2. **Truncated `-log(1 - x)` Polynomial & Dyadic-Staircase Majorants**:
   - `quadMajorant J L x = x * (1 - x) * (L - ∑_{j=1}^J x^j / j)` majorizing
     `log (N - m) * w_quad ((N - m) / N)` (`quadMajorant_bounds_log_mul_weight`),
     its exact power-sum identity (`quadMajorant_div_eq_power_sum`) matching `beta_moment_upper`,
     and lower envelope `x * (1 - x) * (1 - H_J / L)` matching `beta_prefix_lower`;
   - `linearMajorant K L x` (dyadic staircase at `1 - 2^(-i)`) majorizing
     `log (N - m) * w_linear ((N - m) / N)` (`linearMajorant_bounds_log_mul_weight`),
     matching `product_profiles` in `verify_42p83_to_661.py`.
3. **Smoothed Main-Term Mass Enclosures Matching `CertTypes.lean`**:
   - `weightNormalizer` (`N / 6` for `.quad`, `N / 2` for `.linear`),
   - `evalSwitchGroup_main_enclosure` connecting real smoothed-mass + principal-multiplier +
     extra-main bounds directly to the `10^-12` integer formula in `CertTypes.evalSwitchGroup`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators
open MeasureTheory Set

/-! ## 1. Piecewise-Linear Ramps, Trapezoid Windows & Complementary Partitions -/

/-- Decreasing linear ramp from `1` (on `u ≤ c`) to `0` (on `u ≥ c + w`) of width `w`.
    Degenerates to the sharp step `1_{u ≤ c}` when `w ≤ 0`. -/
noncomputable def rampDown (c w u : ℝ) : ℝ :=
  if 0 < w then min 1 (max 0 ((c + w - u) / w)) else if u ≤ c then 1 else 0

/-- Complementary increasing linear ramp `1 - rampDown c w u` from `0` (on `u ≤ c`) to `1`
    (on `u ≥ c + w`). -/
noncomputable def rampUp (c w u : ℝ) : ℝ :=
  1 - rampDown c w u

/-- Piecewise-linear trapezoid window supported on `[a - wLo, b + wHi]` and equal to `1` on `[a, b]`. -/
noncomputable def trapezoidWindow (a b wLo wHi u : ℝ) : ℝ :=
  rampUp (a - wLo) wLo u * rampDown b wHi u

theorem rampDown_add_rampUp (c w u : ℝ) : rampDown c w u + rampUp c w u = 1 := by
  unfold rampUp; ring

theorem rampDown_nonneg (c w u : ℝ) : 0 ≤ rampDown c w u := by
  unfold rampDown
  split_ifs
  · exact le_min zero_le_one (le_max_left 0 _)
  · exact zero_le_one
  · exact le_rfl

theorem rampDown_le_one (c w u : ℝ) : rampDown c w u ≤ 1 := by
  unfold rampDown
  split_ifs
  · exact min_le_left 1 _
  · exact le_rfl
  · exact zero_le_one

theorem rampUp_nonneg (c w u : ℝ) : 0 ≤ rampUp c w u := by
  unfold rampUp; linarith [rampDown_le_one c w u]

theorem rampUp_le_one (c w u : ℝ) : rampUp c w u ≤ 1 := by
  unfold rampUp; linarith [rampDown_nonneg c w u]

theorem rampDown_eq_one_of_le {c w u : ℝ} (h : u ≤ c) : rampDown c w u = 1 := by
  unfold rampDown
  split_ifs with hw
  · have hge : 1 ≤ (c + w - u) / w := by
      rw [one_le_div hw]; linarith
    rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
  · simp

theorem rampDown_eq_zero_of_ge {c w u : ℝ} (hw : 0 < w) (h : c + w ≤ u) :
    rampDown c w u = 0 := by
  unfold rampDown
  simp only [hw, ↓reduceIte]
  have hle : (c + w - u) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  rw [max_eq_left hle, min_eq_right zero_le_one]

theorem rampDown_eq_linear {c w u : ℝ} (hw : 0 < w) (h1 : c ≤ u) (h2 : u ≤ c + w) :
    rampDown c w u = (c + w - u) / w := by
  unfold rampDown
  simp only [hw, ↓reduceIte]
  have hnn : 0 ≤ (c + w - u) / w := div_nonneg (by linarith) hw.le
  have hle : (c + w - u) / w ≤ 1 := (div_le_one hw).mpr (by linarith)
  rw [max_eq_right hnn, min_eq_right hle]

theorem rampUp_eq_zero_of_le {c w u : ℝ} (h : u ≤ c) : rampUp c w u = 0 := by
  unfold rampUp; rw [rampDown_eq_one_of_le h, sub_self]

theorem rampUp_eq_one_of_ge {c w u : ℝ} (hw : 0 < w) (h : c + w ≤ u) :
    rampUp c w u = 1 := by
  unfold rampUp; rw [rampDown_eq_zero_of_ge hw h, sub_zero]

theorem rampUp_eq_linear {c w u : ℝ} (hw : 0 < w) (h1 : c ≤ u) (h2 : u ≤ c + w) :
    rampUp c w u = (u - c) / w := by
  unfold rampUp
  rw [rampDown_eq_linear hw h1 h2]
  field_simp [hw.ne']
  ring

theorem rampDown_antitone (c w : ℝ) : Antitone (rampDown c w) := by
  intro x y hxy
  unfold rampDown
  split_ifs with hw h1 h2
  · exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) hw.le))
  · exact le_rfl
  · exact absurd (hxy.trans h1) h2
  · exact zero_le_one
  · exact le_rfl

theorem rampUp_monotone (c w : ℝ) : Monotone (rampUp c w) := by
  intro x y hxy
  unfold rampUp
  linarith [rampDown_antitone c w hxy]

theorem continuous_rampDown {c w : ℝ} (hw : 0 < w) : Continuous (rampDown c w) := by
  have heq : rampDown c w = fun u => min 1 (max 0 ((c + w - u) / w)) := by
    ext u; simp [rampDown, hw]
  rw [heq]
  exact continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const w))

theorem continuous_rampUp {c w : ℝ} (hw : 0 < w) : Continuous (rampUp c w) :=
  continuous_const.sub (continuous_rampDown hw)

theorem trapezoidWindow_nonneg (a b wLo wHi u : ℝ) : 0 ≤ trapezoidWindow a b wLo wHi u :=
  mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)

theorem trapezoidWindow_le_one (a b wLo wHi u : ℝ) : trapezoidWindow a b wLo wHi u ≤ 1 := by
  unfold trapezoidWindow
  calc
    rampUp (a - wLo) wLo u * rampDown b wHi u
        ≤ 1 * 1 := mul_le_mul (rampUp_le_one _ _ _) (rampDown_le_one _ _ _)
          (rampDown_nonneg _ _ _) zero_le_one
    _ = 1 := one_mul 1

theorem trapezoidWindow_eq_one_of_mem_Icc {a b wLo wHi u : ℝ}
    (hwLo : 0 < wLo) (h1 : a ≤ u) (h2 : u ≤ b) :
    trapezoidWindow a b wLo wHi u = 1 := by
  unfold trapezoidWindow
  have hup : rampUp (a - wLo) wLo u = 1 := rampUp_eq_one_of_ge hwLo (by linarith)
  have hdn : rampDown b wHi u = 1 := rampDown_eq_one_of_le h2
  rw [hup, hdn, mul_one]

theorem trapezoidWindow_eq_zero_of_le {a b wLo wHi u : ℝ} (h : u ≤ a - wLo) :
    trapezoidWindow a b wLo wHi u = 0 := by
  unfold trapezoidWindow
  rw [rampUp_eq_zero_of_le h, zero_mul]

theorem trapezoidWindow_eq_zero_of_ge {a b wLo wHi u : ℝ} (hwHi : 0 < wHi) (h : b + wHi ≤ u) :
    trapezoidWindow a b wLo wHi u = 0 := by
  unfold trapezoidWindow
  rw [rampDown_eq_zero_of_ge hwHi h, mul_zero]

theorem trapezoidWindow_eq_left_ramp {a b wLo wHi u : ℝ}
    (hwLo : 0 < wLo) (hab : a ≤ b) (h1 : a - wLo ≤ u) (h2 : u ≤ a) :
    trapezoidWindow a b wLo wHi u = (u - (a - wLo)) / wLo := by
  unfold trapezoidWindow
  rw [rampUp_eq_linear hwLo h1 (by linarith), rampDown_eq_one_of_le (h2.trans hab), mul_one]

theorem trapezoidWindow_eq_right_ramp {a b wLo wHi u : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hab : a ≤ b) (h1 : b ≤ u) (h2 : u ≤ b + wHi) :
    trapezoidWindow a b wLo wHi u = (b + wHi - u) / wHi := by
  unfold trapezoidWindow
  rw [rampUp_eq_one_of_ge hwLo (by linarith), rampDown_eq_linear hwHi h1 h2, one_mul]

theorem continuous_trapezoidWindow {a b wLo wHi : ℝ} (hwLo : 0 < wLo) (hwHi : 0 < wHi) :
    Continuous (trapezoidWindow a b wLo wHi) :=
  (continuous_rampUp hwLo).mul (continuous_rampDown hwHi)

/-- Exact two-variable algebraic identity underlying complementary ramp partitions. -/
theorem complementary_ramp_identity_two (h₁ h₂ : ℝ) :
    h₁ * h₂ + (1 - h₁) * h₂ + h₁ * (1 - h₂) = 1 - (1 - h₁) * (1 - h₂) := by
  ring

/-- Two-variable complementary ramp partition of unity: whenever at least one of `h₁, h₂` equals `1`,
    the short-short (`h₁ * h₂`) and two complementary short-long pieces sum identically to `1`. -/
theorem complementary_ramp_partition_two {h₁ h₂ : ℝ} (h : h₁ = 1 ∨ h₂ = 1) :
    h₁ * h₂ + (1 - h₁) * h₂ + h₁ * (1 - h₂) = 1 := by
  rw [complementary_ramp_identity_two]
  rcases h with rfl | rfl <;> ring

/-- At a cutoff `T` with transition width `w`, if at least one of `u₁, u₂` is `≤ T`, then the
    complementary ramp decomposition sums identically to `1`. -/
theorem complementary_ramp_partition_at_cutoff {T w u₁ u₂ : ℝ} (hmin : u₁ ≤ T ∨ u₂ ≤ T) :
    rampDown T w u₁ * rampDown T w u₂ +
      rampUp T w u₁ * rampDown T w u₂ +
      rampDown T w u₁ * rampUp T w u₂ = 1 := by
  unfold rampUp
  apply complementary_ramp_partition_two
  rcases hmin with h1 | h2
  · exact Or.inl (rampDown_eq_one_of_le h1)
  · exact Or.inr (rampDown_eq_one_of_le h2)

/-- General `n`-variable complementary ramp partition of unity (`fin:15`):
    whenever at most one factor in `s` deviates from `1`,
    `∏ i ∈ s, h i + ∑ j ∈ s, (1 - h j) * ∏ i ∈ s.erase j, h i = 1`. -/
theorem complementary_ramp_partition_finset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (h : ι → ℝ)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → h i = 1 ∨ h j = 1) :
    (∏ i ∈ s, h i) + ∑ j ∈ s, (1 - h j) * ∏ i ∈ s.erase j, h i = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have huniq_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → h i = 1 ∨ h j = 1 := fun i hi j hj hij =>
      huniq i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    by_cases hha : h a = 1
    · have hsum_eq :
          ∑ j ∈ s, (1 - h j) * ∏ i ∈ (insert a s).erase j, h i =
            ∑ j ∈ s, (1 - h j) * ∏ i ∈ s.erase j, h i := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have haj : a ≠ j := fun heq => ha (heq ▸ hj)
        have herase : (insert a s).erase j = insert a (s.erase j) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxj, rfl | hxs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxj, hxs⟩
          · rintro (rfl | ⟨hxj, hxs⟩)
            · exact ⟨haj, Or.inl rfl⟩
            · exact ⟨hxj, Or.inr hxs⟩
        have ha_not : a ∉ s.erase j := fun hm => ha (Finset.mem_of_mem_erase hm)
        rw [herase, Finset.prod_insert ha_not, hha, one_mul]
      rw [hsum_eq, hha, one_mul, sub_self, zero_mul, zero_add]
      exact ih huniq_s
    · have hall_s : ∀ j ∈ s, h j = 1 := fun j hj =>
        (huniq a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
          (fun heq => ha (heq ▸ hj))).resolve_left hha
      have hprod_s : ∏ i ∈ s, h i = 1 := Finset.prod_eq_one hall_s
      have hsum_zero : ∑ j ∈ s, (1 - h j) * ∏ i ∈ (insert a s).erase j, h i = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hall_s j hj, sub_self, zero_mul]
      rw [hprod_s, hsum_zero, mul_one, mul_one, add_zero]
      ring

/-- Exact ordered-triple `(q, r, s)` covering at the short/long cutoff `T = (b - qLo) / 2`:
    any triple with `qLo ≤ uq`, `uq + ur + us ≤ b` satisfies `ur ≤ T ∨ us ≤ T`,
    so the complementary short-short + short-long ramp weights sum identically to `1`,
    and when `ur ≤ us`, we have `ur ≤ T` so `rampDown T w ur = 1` and
    `rampDown T w ur * rampDown T w us + rampDown T w ur * rampUp T w us = 1`. -/
theorem complementary_triple_cover {qLo b w uq ur us : ℝ}
    (hq : qLo ≤ uq) (hsum : uq + ur + us ≤ b) :
    let T := (b - qLo) / 2
    (rampDown T w ur * rampDown T w us +
      rampUp T w ur * rampDown T w us +
      rampDown T w ur * rampUp T w us = 1) ∧
    (ur ≤ us → rampDown T w ur * rampDown T w us + rampDown T w ur * rampUp T w us = 1) := by
  intro T
  have h2T : ur + us ≤ 2 * T := by dsimp [T]; linarith
  have hmin : ur ≤ T ∨ us ≤ T := by
    by_cases h : ur ≤ T
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine ⟨complementary_ramp_partition_at_cutoff hmin, fun hrs => ?_⟩
  have hur : ur ≤ T := by linarith
  have hd : rampDown T w ur = 1 := rampDown_eq_one_of_le hur
  rw [hd, one_mul, one_mul, rampDown_add_rampUp]

/-- Exact symmetry-weighted covering of the ordered triple region `y ≤ ur ≤ us`, `uq + ur + us ≤ b`
    by symmetric short-short (weight `1/2` over unordered `(r, s)`) and short-long (`1` over ordered
    `(r, s)` with `r` short and `s` long): for any unordered symmetric pair `(ur, us)` with
    `qLo ≤ uq` and `uq + ur + us ≤ b`, the indicator of `ur ≤ us` is bounded by the complementary
    decomposition `rampDown T w ur * rampDown T w us + rampDown T w ur * rampUp T w us`
    (which equals `1` whenever `ur ≤ us` and is nonnegative everywhere). -/
theorem complementary_ordered_pair_majorize {qLo b w uq ur us : ℝ}
    (hq : qLo ≤ uq) (hsum : uq + ur + us ≤ b) :
    let T := (b - qLo) / 2
    (if ur ≤ us then (1 : ℝ) else 0) ≤
      rampDown T w ur * rampDown T w us + rampDown T w ur * rampUp T w us := by
  intro T
  split_ifs with hrs
  · exact le_of_eq ((complementary_triple_cover hq hsum).2 hrs).symm
  · exact add_nonneg (mul_nonneg (rampDown_nonneg _ _ _) (rampDown_nonneg _ _ _))
      (mul_nonneg (rampDown_nonneg _ _ _) (rampUp_nonneg _ _ _))

/-! ## 2. Exact Logarithmic Integral of Trapezoid Windows (`windowIntegral`) -/

/-- Exact logarithmic harmonic integral `∫_{a - wLo}^{b + wHi} (trapezoidWindow u / u) du`,
    matching `window_integral` in `verify_42p83_to_661.py`. -/
noncomputable def windowIntegral (a b wLo wHi : ℝ) : ℝ :=
  Real.log (b / a) +
    ((b + wHi) / wHi) * Real.log ((b + wHi) / b) -
    ((a - wLo) / wLo) * Real.log (a / (a - wLo))

private theorem integral_inv_Icc {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∫ u in p..q, (1 : ℝ) / u = Real.log (q / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hd : ∀ u ∈ Set.uIcc p q, HasDerivAt Real.log ((1 : ℝ) / u) u := by
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hp hu.1
    simpa [one_div] using Real.hasDerivAt_log hu_pos.ne'
  have hint : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u) volume p q := by
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hpq] at hu
    exact (continuousAt_const.div continuousAt_id (lt_of_lt_of_le hp hu.1).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, ← Real.log_div hq.ne' hp.ne']

private theorem integral_left_ramp_div {a wLo : ℝ} (hwLo : 0 < wLo) (hlo : 0 < a - wLo) :
    ∫ u in (a - wLo)..a, ((u - (a - wLo)) / wLo) / u =
      1 - ((a - wLo) / wLo) * Real.log (a / (a - wLo)) := by
  have hle : a - wLo ≤ a := by linarith
  have hcongr : EqOn (fun u => ((u - (a - wLo)) / wLo) / u)
      (fun u => (1 / wLo) - ((a - wLo) / wLo) * (1 / u)) (Set.uIcc (a - wLo) a) := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu_ne : u ≠ 0 := (lt_of_lt_of_le hlo hu.1).ne'
    field_simp [hwLo.ne', hu_ne]
  rw [intervalIntegral.integral_congr hcongr]
  have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / wLo) volume (a - wLo) a :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun u : ℝ => ((a - wLo) / wLo) * (1 / u)) volume (a - wLo) a := by
    refine IntervalIntegrable.const_mul ?_ _
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hle] at hu
    exact (continuousAt_const.div continuousAt_id (lt_of_lt_of_le hlo hu.1).ne').continuousWithinAt
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_inv_Icc hlo hle]
  simp only [smul_eq_mul]
  have hdiff : (a - (a - wLo)) * (1 / wLo) = 1 := by field_simp [hwLo.ne']; ring
  linarith

private theorem integral_right_ramp_div {b wHi : ℝ} (hwHi : 0 < wHi) (hb : 0 < b) :
    ∫ u in b..(b + wHi), ((b + wHi - u) / wHi) / u =
      ((b + wHi) / wHi) * Real.log ((b + wHi) / b) - 1 := by
  have hle : b ≤ b + wHi := by linarith
  have hcongr : EqOn (fun u => ((b + wHi - u) / wHi) / u)
      (fun u => ((b + wHi) / wHi) * (1 / u) - (1 / wHi)) (Set.uIcc b (b + wHi)) := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu_ne : u ≠ 0 := (lt_of_lt_of_le hb hu.1).ne'
    field_simp [hwHi.ne', hu_ne]
  rw [intervalIntegral.integral_congr hcongr]
  have hint1 : IntervalIntegrable (fun u : ℝ => ((b + wHi) / wHi) * (1 / u)) volume b (b + wHi) := by
    refine IntervalIntegrable.const_mul ?_ _
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hle] at hu
    exact (continuousAt_const.div continuousAt_id (lt_of_lt_of_le hb hu.1).ne').continuousWithinAt
  have hint2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / wHi) volume b (b + wHi) :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_inv_Icc hb hle]
  simp only [smul_eq_mul]
  have hdiff : (b + wHi - b) * (1 / wHi) = 1 := by field_simp [hwHi.ne']; ring
  linarith

/-- Exact harmonic integral evaluation for any smooth trapezoid window on `[a - wLo, b + wHi]`. -/
theorem integral_trapezoidWindow_div_eq {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) :
    ∫ u in (a - wLo)..(b + wHi), trapezoidWindow a b wLo wHi u / u =
      windowIntegral a b wLo wHi := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hcont : ContinuousOn (fun u => trapezoidWindow a b wLo wHi u / u) (Set.Icc (a - wLo) (b + wHi)) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
    exact ((continuous_trapezoidWindow hwLo hwHi).continuousAt.div continuousAt_id hu_pos.ne').continuousWithinAt
  have hint_l : IntervalIntegrable (fun u => trapezoidWindow a b wLo wHi u / u) volume (a - wLo) a :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro u hu; exact ⟨hu.1, by linarith [hu.2]⟩)).intervalIntegrable
  have hint_m : IntervalIntegrable (fun u => trapezoidWindow a b wLo wHi u / u) volume a b :=
    (hcont.mono (by rw [Set.uIcc_of_le hab]; intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)).intervalIntegrable
  have hint_r : IntervalIntegrable (fun u => trapezoidWindow a b wLo wHi u / u) volume b (b + wHi) :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro u hu; exact ⟨by linarith [hu.1], hu.2⟩)).intervalIntegrable
  have hsplit1 :
      ∫ u in (a - wLo)..(b + wHi), trapezoidWindow a b wLo wHi u / u =
        (∫ u in (a - wLo)..a, trapezoidWindow a b wLo wHi u / u) +
        (∫ u in a..(b + wHi), trapezoidWindow a b wLo wHi u / u) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_l (hint_m.trans hint_r)).symm
  have hsplit2 :
      ∫ u in a..(b + wHi), trapezoidWindow a b wLo wHi u / u =
        (∫ u in a..b, trapezoidWindow a b wLo wHi u / u) +
        (∫ u in b..(b + wHi), trapezoidWindow a b wLo wHi u / u) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_m hint_r).symm
  rw [hsplit1, hsplit2]
  have hL : ∫ u in (a - wLo)..a, trapezoidWindow a b wLo wHi u / u =
      1 - ((a - wLo) / wLo) * Real.log (a / (a - wLo)) := by
    rw [← integral_left_ramp_div hwLo hlo]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    rw [trapezoidWindow_eq_left_ramp hwLo hab hu.1 hu.2]
  have hM : ∫ u in a..b, trapezoidWindow a b wLo wHi u / u = Real.log (b / a) := by
    rw [← integral_inv_Icc ha_pos hab]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hab] at hu
    rw [trapezoidWindow_eq_one_of_mem_Icc hwLo hu.1 hu.2]
  have hR : ∫ u in b..(b + wHi), trapezoidWindow a b wLo wHi u / u =
      ((b + wHi) / wHi) * Real.log ((b + wHi) / b) - 1 := by
    rw [← integral_right_ramp_div hwHi hb_pos]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    rw [trapezoidWindow_eq_right_ramp hwLo hwHi hab hu.1 hu.2]
  rw [hL, hM, hR]
  unfold windowIntegral
  ring

theorem windowIntegral_nonneg {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) :
    0 ≤ windowIntegral a b wLo wHi := by
  rw [← integral_trapezoidWindow_div_eq hwLo hwHi hlo hab]
  refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
  exact div_nonneg (trapezoidWindow_nonneg _ _ _ _ _) (lt_of_lt_of_le hlo hu.1).le

/-- Outward comparison `windowIntegral a b wLo wHi ≤ log ((b + wHi) / (a - wLo))` matching
    `min(area.hi, log(hi / lo).hi)` in `window_integral`. -/
theorem windowIntegral_le_log_ratio {a b wLo wHi : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b) :
    windowIntegral a b wLo wHi ≤ Real.log ((b + wHi) / (a - wLo)) := by
  rw [← integral_trapezoidWindow_div_eq hwLo hwHi hlo hab,
    ← integral_inv_Icc hlo (by linarith : a - wLo ≤ b + wHi)]
  have hcont1 : ContinuousOn (fun u => trapezoidWindow a b wLo wHi u / u) (Set.uIcc (a - wLo) (b + wHi)) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hlo hu.1
    exact ((continuous_trapezoidWindow hwLo hwHi).continuousAt.div continuousAt_id hu_pos.ne').continuousWithinAt
  have hcont2 : ContinuousOn (fun u : ℝ => (1 : ℝ) / u) (Set.uIcc (a - wLo) (b + wHi)) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro u hu
    exact (continuousAt_const.div continuousAt_id (lt_of_lt_of_le hlo hu.1).ne').continuousWithinAt
  refine intervalIntegral.integral_mono_on (by linarith) hcont1.intervalIntegrable
    hcont2.intervalIntegrable fun u hu => ?_
  exact div_le_div_of_nonneg_right (trapezoidWindow_le_one _ _ _ _ _) (lt_of_lt_of_le hlo hu.1).le

/-! ## 3. Truncated `-log(1 - x)` Majorants `W_J` (Quadratic) & `W_*` (Linear) -/

/-- Harmonic number `H_J = ∑_{j=1}^J 1 / j` matching `harmonic_number(terms)`. -/
noncomputable def harmonicSum (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ)

theorem harmonicSum_nonneg (J : ℕ) : 0 ≤ harmonicSum J :=
  Finset.sum_nonneg fun j _ => by positivity

/-- Partial Taylor series lower bound for `-log(1 - x)`:
    `∑_{j=1}^J x^j / j ≤ -log(1 - x)` for all `x ∈ [0, 1)` and `J : ℕ`. -/
theorem partial_sum_le_neg_log_one_sub (J : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ j ∈ Finset.Icc 1 J, x ^ j / (j : ℝ) ≤ -Real.log (1 - x) := by
  let F : ℝ → ℝ := fun t => -Real.log (1 - t) - ∑ j ∈ Finset.Icc 1 J, t ^ j / (j : ℝ)
  have hF0 : F 0 = 0 := by
    simp only [F, sub_zero, Real.log_one, neg_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    simp [zero_pow hj0]
  have hdF : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt F (t ^ J / (1 - t)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd_log : HasDerivAt (fun u : ℝ => -Real.log (1 - u)) (1 / (1 - t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 := (h1.log h1t.ne').neg
      refine h2.congr_deriv ?_
      field_simp [h1t.ne']
    have hd_sum : HasDerivAt (fun u : ℝ => ∑ j ∈ Finset.Icc 1 J, u ^ j / (j : ℝ))
        (∑ j ∈ Finset.Icc 1 J, t ^ (j - 1)) t := by
      have hterm : ∀ j ∈ Finset.Icc 1 J,
          HasDerivAt (fun u : ℝ => u ^ j / (j : ℝ)) (t ^ (j - 1)) t := by
        intro j hj
        have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
        have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
        refine ((hasDerivAt_pow j t).div_const (j : ℝ)).congr_deriv ?_
        field_simp [hjR]
      simpa using HasDerivAt.fun_sum hterm
    have hgeom : (1 - t) * (∑ j ∈ Finset.Icc 1 J, t ^ (j - 1)) = 1 - t ^ J := by
      have hshift : ∑ j ∈ Finset.Icc 1 J, t ^ (j - 1) = ∑ k ∈ Finset.range J, t ^ k := by
        refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hj' := Finset.mem_Icc.mp hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ h
          dsimp only at h
          have h1 := Finset.mem_Icc.mp hj₁
          have h2 := Finset.mem_Icc.mp hj₂
          omega
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hshift, mul_comm, geom_sum_mul_neg]
    refine (hd_log.fun_sub hd_sum).congr_deriv ?_
    rw [div_sub' h1t.ne', hgeom]
    ring_nf
  have hmono : MonotoneOn F (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t ^ J / (1 - t)) (convex_Ico 0 1) ?_ ?_ ?_
    · intro t ht
      exact (hdF t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hdF t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact div_nonneg (pow_nonneg ht'.1 J) (by linarith [ht'.2])
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  rw [hF0] at hle
  linarith

/-- Quadratic weight kernel `w_quad(u) = u * (1 - u)` on `[0, 1]`. -/
def quadWeight (u : ℝ) : ℝ := u * (1 - u)

/-- Truncated degree-`(J + 2)` polynomial majorant `W_J(L, x)` for `log(N - m) * w_quad((N - m) / N)`. -/
noncomputable def quadMajorant (J : ℕ) (L x : ℝ) : ℝ :=
  x * (1 - x) * (L - ∑ j ∈ Finset.Icc 1 J, x ^ j / (j : ℝ))

/-- **Quadratic Weight Majorization (`W_J`)**:
    For every `0 < m < N` and every `J : ℕ`,
    `log(N - m) * w_quad((N - m) / N) ≤ quadMajorant J (log N) (m / N)`. -/
theorem quadMajorant_bounds_log_mul_weight (J : ℕ) {N m : ℝ} (hm : 0 < m) (hmN : m < N) :
    Real.log (N - m) * quadWeight ((N - m) / N) ≤
      quadMajorant J (Real.log N) (m / N) := by
  have hN : 0 < N := lt_trans hm hmN
  set x : ℝ := m / N
  have hx0 : 0 ≤ x := div_nonneg hm.le hN.le
  have hx1 : x < 1 := (div_lt_one hN).mpr hmN
  have h1x : 1 - x = (N - m) / N := by dsimp [x]; field_simp [hN.ne']
  have h1x_pos : 0 < 1 - x := by linarith
  have hw : quadWeight ((N - m) / N) = x * (1 - x) := by
    unfold quadWeight
    rw [← h1x]
    ring
  have hlog : Real.log (N - m) = Real.log N + Real.log (1 - x) := by
    have hmul : N - m = N * (1 - x) := by rw [h1x]; field_simp [hN.ne']
    rw [hmul, Real.log_mul hN.ne' h1x_pos.ne']
  have hseries := partial_sum_le_neg_log_one_sub J hx0 hx1
  rw [hw, hlog]
  unfold quadMajorant
  have hcoeff : 0 ≤ x * (1 - x) := mul_nonneg hx0 h1x_pos.le
  nlinarith

/-- Exact algebraic expansion of `W_J(L, x) / L` matching `beta_moment_upper` in `verify_42p83_to_661.py`. -/
theorem quadMajorant_div_eq_power_sum (J : ℕ) {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    quadMajorant J L x / L =
      (x - x ^ 2) + ∑ j ∈ Finset.Icc 1 J, (x ^ (j + 2) - x ^ (j + 1)) / ((j : ℝ) * L) := by
  unfold quadMajorant
  have h1 : x * (1 - x) * (L - ∑ j ∈ Finset.Icc 1 J, x ^ j / (j : ℝ)) / L =
      (x - x ^ 2) - ∑ j ∈ Finset.Icc 1 J, (x * (1 - x) * (x ^ j / (j : ℝ))) / L := by
    rw [mul_sub, sub_div, Finset.mul_sum, Finset.sum_div]
    have hLterm : x * (1 - x) * L / L = x - x ^ 2 := by rw [mul_div_cancel_right₀ _ hL]; ring
    rw [hLterm]
  rw [h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow1 : x ^ (j + 1) = x * x ^ j := pow_succ' x j
  have hpow2 : x ^ (j + 2) = x * (x * x ^ j) := by rw [pow_succ', pow_succ']
  rw [hpow1, hpow2]
  ring

/-- Normalized lower envelope `x * (1 - x) * (1 - H_J / L) ≤ W_J(L, x) / L` matching `beta_prefix_lower`. -/
theorem quadMajorant_lower_bound (J : ℕ) {L x : ℝ} (hL : 0 < L) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * (1 - x) * (1 - harmonicSum J / L) ≤ quadMajorant J L x / L := by
  unfold quadMajorant harmonicSum
  have hsum_le : ∑ j ∈ Finset.Icc 1 J, x ^ j / (j : ℝ) ≤ ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact div_le_div_of_nonneg_right (pow_le_one₀ hx0 hx1) (Nat.cast_nonneg j)
  have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
  rw [le_div_iff₀ hL]
  have hdiv : (∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ)) / L * L =
      ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) := div_mul_cancel₀ _ hL.ne'
  nlinarith

/-- Monotonicity of `W_J(L, x) / L` in `L > 0` for `x ∈ [0, 1]`:
    allows enclosing `log N ∈ [a, b]` by the right endpoint `b` (`beta_moment_upper(t, b, J)`). -/
theorem quadMajorant_div_mono_L (J : ℕ) {L₁ L₂ x : ℝ}
    (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    quadMajorant J L₁ x / L₁ ≤ quadMajorant J L₂ x / L₂ := by
  have hL₂ : 0 < L₂ := lt_of_lt_of_le hL₁ hL
  unfold quadMajorant
  set S : ℝ := ∑ j ∈ Finset.Icc 1 J, x ^ j / (j : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg hx0 j) (Nat.cast_nonneg j)
  have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
  have h1 : x * (1 - x) * (L₁ - S) / L₁ = x * (1 - x) * (1 - S / L₁) := by
    field_simp [hL₁.ne']
  have h2 : x * (1 - x) * (L₂ - S) / L₂ = x * (1 - x) * (1 - S / L₂) := by
    field_simp [hL₂.ne']
  rw [h1, h2]
  have hSdiv : S / L₂ ≤ S / L₁ := div_le_div_of_nonneg_left hS_nn hL₁ hL
  exact mul_le_mul_of_nonneg_left (by linarith) hxx

/-- Linear weight kernel `w_linear(u) = 1 - u` on `[0, 1]` (so `w_linear((N - m) / N) = m / N`). -/
def linearWeight (u : ℝ) : ℝ := 1 - u

/-- Dyadic truncation scale `c_0 = 1`, `c_i = 1 - 2^(-i)` (`i ≥ 1`) matching `product_profiles`. -/
noncomputable def linearProfileScale (i : ℕ) : ℝ :=
  if i = 0 then 1 else 1 - (1 / 2 : ℝ) ^ i

/-- Dyadic profile weight matching `product_profiles`:
    `1 - K * (log 2 / L)` for `i = 0`, and `log 2 / L` for `1 ≤ i ≤ K`. -/
noncomputable def linearProfileCoeff (K : ℕ) (L : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 - (K : ℝ) * (Real.log 2 / L) else Real.log 2 / L

/-- Linear-regime staircase majorant `W_*(K, L, x)` matching `product_profiles` in `verify_42p83_to_661.py`. -/
noncomputable def linearMajorant (K : ℕ) (L x : ℝ) : ℝ :=
  L * ∑ i ∈ Finset.range (K + 1),
    linearProfileCoeff K L i * (if x ≤ linearProfileScale i then x else 0)

theorem linearProfileScale_pos (i : ℕ) : 0 < linearProfileScale i := by
  unfold linearProfileScale
  split_ifs with hi
  · exact zero_lt_one
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi
    have hpow : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hi1
    norm_num at hpow
    linarith

theorem linearProfileScale_le_one (i : ℕ) : linearProfileScale i ≤ 1 := by
  unfold linearProfileScale
  split_ifs
  · exact le_rfl
  · have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := by positivity
    linarith

theorem linearProfileCoeff_nonneg {K : ℕ} {L : ℝ} (hL : 0 < L)
    (hK : (K : ℝ) * Real.log 2 ≤ L) (i : ℕ) :
    0 ≤ linearProfileCoeff K L i := by
  unfold linearProfileCoeff
  split_ifs
  · have hdiv : (K : ℝ) * (Real.log 2 / L) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hL]
      exact hK
    linarith
  · exact div_nonneg (Real.log_nonneg (by norm_num)) hL.le

private theorem linearMajorant_eval_of_lt_one (K : ℕ) {L x : ℝ} (hL : L ≠ 0) (hx1 : x < 1) :
    linearMajorant K L x =
      x * (L - (((Finset.Icc 1 K).filter (fun i => linearProfileScale i < x)).card : ℝ) * Real.log 2) := by
  unfold linearMajorant
  have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 K := by simp
  rw [hrange, Finset.sum_insert h0_not]
  have hscale0 : linearProfileScale 0 = 1 := by simp [linearProfileScale]
  rw [hscale0]
  simp only [hx1.le, ↓reduceIte]
  have hcoeff0 : linearProfileCoeff K L 0 = 1 - (K : ℝ) * (Real.log 2 / L) := by
    simp [linearProfileCoeff]
  rw [hcoeff0]
  have htail :
      ∑ i ∈ Finset.Icc 1 K,
        linearProfileCoeff K L i * (if x ≤ linearProfileScale i then x else 0) =
      (((Finset.Icc 1 K).filter (fun i => x ≤ linearProfileScale i)).card : ℝ) *
        (Real.log 2 / L * x) := by
    have hcongr :
        ∑ i ∈ Finset.Icc 1 K,
          linearProfileCoeff K L i * (if x ≤ linearProfileScale i then x else 0) =
        ∑ i ∈ Finset.Icc 1 K,
          if x ≤ linearProfileScale i then Real.log 2 / L * x else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simp [linearProfileCoeff, hi0]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [htail]
  have hpart :
      ((Finset.Icc 1 K).filter (fun i => x ≤ linearProfileScale i)).card +
      ((Finset.Icc 1 K).filter (fun i => linearProfileScale i < x)).card = K := by
    have heq : (Finset.Icc 1 K).filter (fun i => linearProfileScale i < x) =
        (Finset.Icc 1 K).filter (fun i => ¬ (x ≤ linearProfileScale i)) := by
      ext i; simp only [Finset.mem_filter, not_le]
    rw [heq, Finset.card_filter_add_card_filter_not, Nat.card_Icc]
    omega
  have hpartR :
      (((Finset.Icc 1 K).filter (fun i => x ≤ linearProfileScale i)).card : ℝ) =
      (K : ℝ) - (((Finset.Icc 1 K).filter (fun i => linearProfileScale i < x)).card : ℝ) := by
    have hcast :
        (((Finset.Icc 1 K).filter (fun i => x ≤ linearProfileScale i)).card : ℝ) +
        (((Finset.Icc 1 K).filter (fun i => linearProfileScale i < x)).card : ℝ) = (K : ℝ) := by
      exact_mod_cast hpart
    linarith
  rw [hpartR]
  field_simp [hL]
  ring

/-- **Linear Weight Majorization (`W_*`)**:
    For every `0 < m < N`, every upper log-bound `Real.log N ≤ L` (`0 < L`), and every `K : ℕ`,
    `log(N - m) * w_linear((N - m) / N) ≤ linearMajorant K L (m / N)`. -/
theorem linearMajorant_bounds_log_mul_weight (K : ℕ) {N m L : ℝ}
    (hm : 0 < m) (hmN : m < N) (hL : Real.log N ≤ L) (hL_pos : 0 < L) :
    Real.log (N - m) * linearWeight ((N - m) / N) ≤
      linearMajorant K L (m / N) := by
  have hN : 0 < N := lt_trans hm hmN
  set x : ℝ := m / N
  have hx0 : 0 ≤ x := div_nonneg hm.le hN.le
  have hx1 : x < 1 := (div_lt_one hN).mpr hmN
  have h1x : 1 - x = (N - m) / N := by dsimp [x]; field_simp [hN.ne']
  have h1x_pos : 0 < 1 - x := by linarith
  have hw : linearWeight ((N - m) / N) = x := by
    unfold linearWeight
    rw [← h1x]
    ring
  have hlog : Real.log (N - m) = Real.log N + Real.log (1 - x) := by
    have hmul : N - m = N * (1 - x) := by rw [h1x]; field_simp [hN.ne']
    rw [hmul, Real.log_mul hN.ne' h1x_pos.ne']
  rw [hw, hlog, linearMajorant_eval_of_lt_one K hL_pos.ne' hx1]
  set S := (Finset.Icc 1 K).filter (fun i => linearProfileScale i < x)
  have hlog_step : Real.log (1 - x) ≤ -(S.card : ℝ) * Real.log 2 := by
    by_cases hSne : S.Nonempty
    · let r := S.max' hSne
      have hrS : r ∈ S := Finset.max'_mem S hSne
      have hr_le : S.card ≤ r := by
        have hsub : S ⊆ Finset.Icc 1 r := fun i hi =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1, Finset.le_max' S i hi⟩
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc
        omega
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).1
      have hr0 : r ≠ 0 := by omega
      have hscale_lt : 1 - (1 / 2 : ℝ) ^ r < x := by
        have hlt := (Finset.mem_filter.mp hrS).2
        simpa [linearProfileScale, hr0] using hlt
      have h1x_le : 1 - x ≤ (1 / 2 : ℝ) ^ r := by linarith
      have hpow_le : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ S.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_le
      have hlog_le : Real.log (1 - x) ≤ Real.log ((1 / 2 : ℝ) ^ S.card) :=
        Real.log_le_log h1x_pos (h1x_le.trans hpow_le)
      rw [Real.log_pow, one_div, Real.log_inv] at hlog_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero, neg_zero, zero_mul]
      exact Real.log_nonpos h1x_pos.le (by linarith)
  nlinarith

/-! ## 4. Smoothed Main-Term Mass Enclosures Matching `CertTypes.lean` -/

/-- Normalization volume `X = N / 6` (quadratic `x(1-x)`) or `X = N / 2` (linear `1 - x`). -/
noncomputable def weightNormalizer (mode : WeightMode) (N : ℝ) : ℝ :=
  match mode with
  | .quad => N / 6
  | .linear => N / 2

theorem weightNormalizer_pos (mode : WeightMode) {N : ℝ} (hN : 0 < N) :
    0 < weightNormalizer mode N := by
  cases mode <;> simp [weightNormalizer] <;> linarith

/-- **Smoothed Main-Term Enclosure Matching `CertTypes.evalSwitchGroup`**:
    Connects real upper bounds on the smoothed triple mass `S_main`, the Rosser-sieve
    volume ratio `volRatio`, the normalized Rosser upper gap `gap`, and the extra
    double-smoothing middle-ramp mass `extraMain` directly to the integer expression
    `mainHi = ceilDiv (g.smoothedMassHi * ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE) SCALE + extraSum`
    computed inside `CertTypes.evalSwitchGroup`. -/
theorem evalSwitchGroup_main_enclosure
    {g : SwitchGroupCert} {extraSum : ℤ}
    {smoothedMass volRatio gap extraMain : ℝ}
    (hvr_nn : 0 ≤ g.volumeRatioHi) (hsg_nn : 0 ≤ SCALE + g.sieveGapHi)
    (hsm_nn : 0 ≤ g.smoothedMassHi)
    (_hsm0 : 0 ≤ smoothedMass) (hvr0 : 0 ≤ volRatio) (hgap0 : 0 ≤ 1 + gap)
    (hsm : smoothedMass ≤ (g.smoothedMassHi : ℝ) / (SCALE : ℝ))
    (hvr : volRatio ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ))
    (hgap : gap ≤ (g.sieveGapHi : ℝ) / (SCALE : ℝ))
    (hex : extraMain ≤ (extraSum : ℝ) / (SCALE : ℝ)) :
    smoothedMass * (volRatio * (1 + gap)) + extraMain ≤
      ((ceilDiv (g.smoothedMassHi * ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE) SCALE +
        extraSum : ℤ) : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  have hpm_real : volRatio * (1 + gap) ≤
      ((ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
    have h1gap : 1 + gap ≤ ((SCALE + g.sieveGapHi : ℤ) : ℝ) / (SCALE : ℝ) := by
      push_cast
      rw [add_div, div_self hS.ne']
      linarith
    have hmul : volRatio * (1 + gap) ≤
        ((g.volumeRatioHi : ℝ) / (SCALE : ℝ)) * (((SCALE + g.sieveGapHi : ℤ) : ℝ) / (SCALE : ℝ)) :=
      mul_le_mul hvr h1gap hgap0 (div_nonneg (by exact_mod_cast hvr_nn) hS.le)
    have hcd := le_ceilDiv_real (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE_pos
    push_cast at hcd
    have hstep :
        ((g.volumeRatioHi : ℝ) / (SCALE : ℝ)) * (((SCALE + g.sieveGapHi : ℤ) : ℝ) / (SCALE : ℝ)) ≤
          ((ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [div_mul_div_comm, ← div_div]
      push_cast
      exact div_le_div_of_nonneg_right hcd hS.le
    exact hmul.trans hstep
  have hpm_nn : 0 ≤ ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE := by
    have hprod_nn : (0 : ℤ) ≤ g.volumeRatioHi * (SCALE + g.sieveGapHi) := mul_nonneg hvr_nn hsg_nn
    have hself := self_le_ceilDiv_mul (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE_pos
    nlinarith [SCALE_pos]
  have hmain_real : smoothedMass * (volRatio * (1 + gap)) ≤
      ((ceilDiv (g.smoothedMassHi * ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE) SCALE : ℤ) : ℝ) /
        (SCALE : ℝ) := by
    have hmul := mul_le_mul hsm hpm_real (mul_nonneg hvr0 hgap0)
      (div_nonneg (by exact_mod_cast hsm_nn) hS.le)
    have hcd := le_ceilDiv_real
      (g.smoothedMassHi * ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE) SCALE_pos
    push_cast at hcd
    have hstep :
        ((g.smoothedMassHi : ℝ) / (SCALE : ℝ)) *
          (((ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE : ℤ) : ℝ) / (SCALE : ℝ)) ≤
        ((ceilDiv (g.smoothedMassHi * ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE) SCALE : ℤ) : ℝ) /
          (SCALE : ℝ) := by
      rw [div_mul_div_comm, ← div_div]
      exact div_le_div_of_nonneg_right hcd hS.le
    exact hmul.trans hstep
  push_cast
  rw [add_div]
  exact add_le_add hmain_real hex

/-- Pointwise strip-decomposition lemma: replacing a sharp indicator on `[a, b]` by a smooth
    trapezoid window on `[a - wLo, b + wHi]` increases any nonnegative sum by at most the
    boundary ramp strips `[a - wLo, a)` and `(b, b + wHi]`. -/
theorem trapezoidWindow_sub_indicator_le {a b wLo wHi u : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hab : a ≤ b) :
    trapezoidWindow a b wLo wHi u - (if a ≤ u ∧ u ≤ b then 1 else 0) ≤
      (if a - wLo ≤ u ∧ u < a then 1 else 0) + (if b < u ∧ u ≤ b + wHi then 1 else 0) := by
  by_cases h1 : u ≤ a - wLo
  · rw [trapezoidWindow_eq_zero_of_le h1]
    split_ifs <;> linarith
  · push Not at h1
    by_cases h2 : u < a
    · have hnot : ¬ (a ≤ u ∧ u ≤ b) := fun h => not_lt_of_ge h.1 h2
      have hleft : a - wLo ≤ u ∧ u < a := ⟨h1.le, h2⟩
      have hnotr : ¬ (b < u ∧ u ≤ b + wHi) := fun h => by linarith
      simp only [hnot, hleft, hnotr, ↓reduceIte, sub_zero, add_zero]
      exact trapezoidWindow_le_one a b wLo wHi u
    · push Not at h2
      by_cases h3 : u ≤ b
      · rw [trapezoidWindow_eq_one_of_mem_Icc hwLo h2 h3]
        simp only [h2, h3, and_self, ↓reduceIte, sub_self]
        split_ifs <;> linarith
      · push Not at h3
        by_cases h4 : u ≤ b + wHi
        · have hnot : ¬ (a ≤ u ∧ u ≤ b) := fun h => not_lt_of_ge h.2 h3
          have hnotl : ¬ (a - wLo ≤ u ∧ u < a) := fun h => not_lt_of_ge h2 h.2
          have hright : b < u ∧ u ≤ b + wHi := ⟨h3, h4⟩
          simp only [hnot, hnotl, hright, ↓reduceIte, sub_zero, zero_add]
          exact trapezoidWindow_le_one a b wLo wHi u
        · push Not at h4
          rw [trapezoidWindow_eq_zero_of_ge hwHi h4.le]
          split_ifs <;> linarith

end BuchstabSwitchingK2.FiniteSlabs
