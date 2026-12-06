import Goldbach.Linnik5Defs
import Goldbach.LinnikAssemblyAuxCentered

/-!
# Module 5H, part 6: the centered cost for five powers

`|centered5 X| ≤ ∫ |F|² |z|² |cubic(z)|`. On the region `D_λ` the cubic is at most `height5`
(`lk5_height`); off it `|z| ≤ 1` gives `|cubic(z)| ≤ 1 + c`, and the prime mass outside the
region is `O(X^{1-δ})` under GRH (`lk_outside_mass`, reused verbatim from K = 4). Closedness of
the region and measurability of the bad set are the K = 4 helpers `LinnikAssembly.*`.
-/

namespace Goldbach

open Finset Filter MeasureTheory Linnik Linnik5 LinnikAssembly

namespace Lk5H

lemma norm_cubic_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖cubic z‖ ≤ 1 + coeff3 := by
  unfold cubic
  have hz0 := norm_nonneg z
  have hc : ‖(coeff3 : ℂ)‖ = coeff3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num [coeff3])]
  have hz3 : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ hz0 hz
  have hcz : coeff3 * ‖z‖ ≤ coeff3 := by
    have := mul_le_mul_of_nonneg_left hz (by norm_num [coeff3] : (0 : ℝ) ≤ coeff3)
    linarith
  calc ‖z ^ 3 - (coeff3 : ℂ) * z‖
      ≤ ‖z ^ 3‖ + ‖(coeff3 : ℂ) * z‖ := norm_sub_le _ _
    _ = ‖z‖ ^ 3 + coeff3 * ‖z‖ := by rw [norm_pow, norm_mul, hc]
    _ ≤ 1 + coeff3 := by linarith

lemma height5_nonneg : (0 : ℝ) ≤ height5 := by norm_num [height5]

/-- The unconditional comparison of the centered term with the pair energy and the outside
prime mass. -/
lemma centered5_le_mass (hheight : lk5_height) (X : ℕ) :
    |centered5 X| ≤ height5 * pairEnergy X + (1 + coeff3) * mass (bad (Y X)) (F X) := by
  have hmeas := measurableSet_bad (Y X)
  have hcF : Continuous (F X) := continuous_expSum _ _
  have hcz := continuous_zMean (ell (Y X))
  have hcq : Continuous cubic := by unfold cubic; fun_prop
  have hint1 : Integrable (fun α => ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 *
      ‖cubic (zMean (ell (Y X)) α)‖) haar :=
    integrable_haar_real (((hcF.norm.pow 2).mul (hcz.norm.pow 2)).mul (hcq.comp hcz).norm)
  have hintP : Integrable (fun α => ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) haar :=
    integrable_haar_real ((hcF.norm.pow 2).mul (hcz.norm.pow 2))
  have hintF : Integrable (fun α => ‖F X α‖ ^ 2) haar := integrable_haar_real (hcF.norm.pow 2)
  have hint2 : Integrable (fun α => height5 * (‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) +
      (1 + coeff3) * (bad (Y X)).indicator (fun α => ‖F X α‖ ^ 2) α) haar :=
    (hintP.const_mul height5).add ((hintF.indicator hmeas).const_mul (1 + coeff3))
  have step1 : |centered5 X| ≤ ∫ α, ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 *
      ‖cubic (zMean (ell (Y X)) α)‖ ∂haar := by
    unfold centered5
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold centeredIntegral5
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
    simp only [norm_mul, norm_pow, Exc.norm_e, mul_one]
  have step2 : ∫ α, ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 *
      ‖cubic (zMean (ell (Y X)) α)‖ ∂haar ≤
      ∫ α, (height5 * (‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) +
        (1 + coeff3) * (bad (Y X)).indicator (fun α => ‖F X α‖ ^ 2) α) ∂haar := by
    refine integral_mono_ae hint1 hint2 ?_
    have hae : ∀ᵐ α ∂haar, α ∈ circle := by
      unfold haar
      exact ae_restrict_mem measurableSet_Ico
    filter_upwards [hae] with α hα
    have hF0 : 0 ≤ ‖F X α‖ ^ 2 := sq_nonneg _
    have hz1 := norm_zMean_le (ell (Y X)) α
    have hz0 := norm_nonneg (zMean (ell (Y X)) α)
    have hz2 : ‖zMean (ell (Y X)) α‖ ^ 2 ≤ 1 := by nlinarith
    have hind0 : 0 ≤ (bad (Y X)).indicator (fun α => ‖F X α‖ ^ 2) α :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hc0 : (0 : ℝ) ≤ 1 + coeff3 := by norm_num [coeff3]
    by_cases hz : zMean (ell (Y X)) α ∈ region lam
    · have hq : ‖cubic (zMean (ell (Y X)) α)‖ ≤ height5 := hheight _ hz
      have h1 := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 (sq_nonneg ‖zMean (ell (Y X)) α‖))
      have h2 := mul_nonneg hc0 hind0
      show ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 * ‖cubic (zMean (ell (Y X)) α)‖ ≤
        height5 * (‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) +
          (1 + coeff3) * (bad (Y X)).indicator (fun α => ‖F X α‖ ^ 2) α
      nlinarith
    · have hbad : α ∈ bad (Y X) := ⟨hα, hz⟩
      rw [Set.indicator_of_mem hbad]
      have hq := norm_cubic_le hz1
      have hq0 := norm_nonneg (cubic (zMean (ell (Y X)) α))
      have h1 : ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 * ‖cubic (zMean (ell (Y X)) α)‖ ≤
          ‖F X α‖ ^ 2 * 1 * (1 + coeff3) := by
        have h' := mul_le_mul hz2 hq hq0 zero_le_one
        have h'' := mul_le_mul_of_nonneg_left h' hF0
        nlinarith
      have h2 := mul_nonneg height5_nonneg (mul_nonneg hF0 (sq_nonneg ‖zMean (ell (Y X)) α‖))
      show ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 * ‖cubic (zMean (ell (Y X)) α)‖ ≤
        height5 * (‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) +
          (1 + coeff3) * ‖F X α‖ ^ 2
      nlinarith
  have step3 : ∫ α, (height5 * (‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) +
      (1 + coeff3) * (bad (Y X)).indicator (fun α => ‖F X α‖ ^ 2) α) ∂haar =
      height5 * pairEnergy X + (1 + coeff3) * mass (bad (Y X)) (F X) := by
    rw [integral_add (hintP.const_mul height5)
      ((hintF.indicator hmeas).const_mul (1 + coeff3)),
      integral_const_mul, integral_const_mul, integral_indicator hmeas]
    rfl
  linarith

/-- The centered cost: the height on `D_λ` and the GRH mass bound outside it. -/
theorem centered_cost_of_inputs (hheight : lk5_height) (hout : lk_outside_mass) :
    lk5_centered_cost := by
  intro H ε hε
  obtain ⟨C, hC, hmass⟩ := hout H
  have hc : 0 < (1 + coeff3) * C / (2 * ε) := by
    have : (0 : ℝ) < 1 + coeff3 := by norm_num [coeff3]
    positivity
  obtain ⟨X₀, -, hX₀⟩ := ps_log_budget_of ((1 + coeff3) * C / (2 * ε)) saving 0
    (by norm_num [saving])
  filter_upwards [hmass, eventually_ge_atTop X₀, eventually_ge_atTop 1] with X hX hX₀' hX1
  have hbase := centered5_le_mass hheight X
  have hb := hX₀ X hX₀'
  rw [pow_zero, mul_one, abs_of_pos hc, div_le_iff₀ (by positivity)] at hb
  have hx0 : 0 < x X := by
    have := PowerSavingShell.one_le_x hX1
    linarith
  have hsplit : x X ^ saving * x X ^ (1 - saving) = x X := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hpos : 0 ≤ x X ^ (1 - saving) := Real.rpow_nonneg hx0.le _
  have hcost : (1 + coeff3) * mass (bad (Y X)) (F X) ≤ ε * (Y X : ℝ) := by
    have h1 : (1 + coeff3) * mass (bad (Y X)) (F X) ≤
        (1 + coeff3) * (C * x X ^ (1 - saving)) :=
      mul_le_mul_of_nonneg_left hX (by norm_num [coeff3])
    have h2 := mul_le_mul_of_nonneg_right hb hpos
    rw [PowerSavingGap.cast_Y X]
    nlinarith
  linarith

end Lk5H

end Goldbach
