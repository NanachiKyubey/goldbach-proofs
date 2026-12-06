import Goldbach.LinnikAssemblyAuxCircle
import Goldbach.PowerSavingElementary
import Goldbach.PowerSavingShellAuxArc
import Goldbach.PowerSavingGapAuxPrime

/-!
# Module H, part 7: the centered cost

`|centered X| ≤ ∫ |F|² |z|² |Q(z)|`. On the region `D_λ` the quadratic is at most `H`
(`lk_quadratic_max`); off it `|z| ≤ 1` gives `|Q(z)| ≤ 1 + r + b`, and the prime mass outside
the region is `O(X^{1-δ})` under GRH (`lk_outside_mass`). The region is closed (an
intersection of closed half-spaces in `z`), so the bad set is measurable.
-/

namespace Goldbach

open Finset Filter MeasureTheory Linnik

namespace LinnikAssembly

lemma integrable_haar_real {f : ℝ → ℝ} (hf : Continuous f) : Integrable f haar := by
  unfold haar circle
  exact (hf.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Set.Ico_subset_Icc_self

lemma isClosed_region (γ : ℝ) : IsClosed (region γ) := by
  have h1 : IsClosed {z : ℂ | ‖z‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  have h2 : IsClosed {z : ℂ | ∀ w : ℂ, ‖w‖ = 1 → projection w z ^ 2 ≤ γ ^ 2 * moment w z} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun w => isClosed_iInter fun _ => ?_
    exact isClosed_le (by unfold projection; fun_prop) (by unfold moment; fun_prop)
  have h : region γ = {z : ℂ | ‖z‖ ≤ 1} ∩
      {z : ℂ | ∀ w : ℂ, ‖w‖ = 1 → projection w z ^ 2 ≤ γ ^ 2 * moment w z} :=
    Set.ext fun _ => Iff.rfl
  rw [h]
  exact h1.inter h2

lemma continuous_zMean (l : ℕ) : Continuous (zMean l) := by
  unfold zMean
  exact (continuous_G l).div_const _

lemma measurableSet_bad (N : ℕ) : MeasurableSet (bad N) := by
  have h : bad N = circle ∩ (zMean (ell N)) ⁻¹' (region lam)ᶜ := Set.ext fun _ => Iff.rfl
  rw [h]
  exact measurableSet_Ico.inter
    ((isClosed_region lam).preimage (continuous_zMean _)).measurableSet.compl

lemma norm_G_le (l : ℕ) (α : ℝ) : ‖G l α‖ ≤ l := by
  unfold G
  calc ‖∑ ν ∈ Icc 1 l, e ((2 : ℝ) ^ ν * α)‖ ≤ ∑ ν ∈ Icc 1 l, ‖e ((2 : ℝ) ^ ν * α)‖ :=
        norm_sum_le _ _
    _ = ∑ _ν ∈ Icc 1 l, (1 : ℝ) := sum_congr rfl fun ν _ => Exc.norm_e _
    _ = l := by simp

lemma norm_zMean_le (l : ℕ) (α : ℝ) : ‖zMean l α‖ ≤ 1 := by
  unfold zMean
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [norm_div, Complex.norm_natCast]
    exact (div_le_one (by exact_mod_cast hl)).mpr (norm_G_le l α)

lemma norm_quad_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖quad z‖ ≤ 1 + linear + bias := by
  unfold quad
  have hz0 := norm_nonneg z
  have hlin : ‖(linear : ℂ)‖ = linear := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num [linear])]
  have hbias : ‖(bias : ℂ)‖ = bias := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num [bias])]
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith
  have hlz : linear * ‖z‖ ≤ linear := by
    have := mul_le_mul_of_nonneg_left hz (by norm_num [linear] : (0 : ℝ) ≤ linear)
    linarith
  calc ‖z ^ 2 - (linear : ℂ) * z - (bias : ℂ)‖
      ≤ ‖z ^ 2 - (linear : ℂ) * z‖ + ‖(bias : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖z ^ 2‖ + ‖(linear : ℂ) * z‖ + ‖(bias : ℂ)‖ := by
        gcongr
        exact norm_sub_le _ _
    _ = ‖z‖ ^ 2 + linear * ‖z‖ + bias := by rw [norm_pow, norm_mul, hlin, hbias]
    _ ≤ 1 + linear + bias := by linarith

lemma height_nonneg : (0 : ℝ) ≤ height := by norm_num [height, linear, bias]

/-- The unconditional comparison of the centered term with the pair energy and the outside
prime mass. -/
lemma centered_le_mass (hquad : lk_quadratic_max) (X : ℕ) :
    |centered X| ≤ height * pairEnergy X + (1 + linear + bias) * mass (bad (Y X)) (F X) := by
  have hmeas := measurableSet_bad (Y X)
  have hcF : Continuous (F X) := continuous_expSum _ _
  have hcz := continuous_zMean (ell (Y X))
  have hcq : Continuous quad := by unfold quad; fun_prop
  have hint1 : Integrable (fun α => ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 *
      ‖quad (zMean (ell (Y X)) α)‖) haar :=
    integrable_haar_real (((hcF.norm.pow 2).mul (hcz.norm.pow 2)).mul (hcq.comp hcz).norm)
  have hintP : Integrable (fun α => ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) haar :=
    integrable_haar_real ((hcF.norm.pow 2).mul (hcz.norm.pow 2))
  have hintF : Integrable (fun α => ‖F X α‖ ^ 2) haar := integrable_haar_real (hcF.norm.pow 2)
  have hint2 : Integrable (fun α => height * (‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) +
      (1 + linear + bias) * (bad (Y X)).indicator (fun α => ‖F X α‖ ^ 2) α) haar :=
    (hintP.const_mul height).add ((hintF.indicator hmeas).const_mul (1 + linear + bias))
  have step1 : |centered X| ≤ ∫ α, ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 *
      ‖quad (zMean (ell (Y X)) α)‖ ∂haar := by
    unfold centered
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold centeredIntegral
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
    simp only [norm_mul, norm_pow, Exc.norm_e, mul_one]
  have step2 : ∫ α, ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 *
      ‖quad (zMean (ell (Y X)) α)‖ ∂haar ≤
      ∫ α, (height * (‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) +
        (1 + linear + bias) * (bad (Y X)).indicator (fun α => ‖F X α‖ ^ 2) α) ∂haar := by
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
    have hc0 : (0 : ℝ) ≤ 1 + linear + bias := by norm_num [linear, bias]
    by_cases hz : zMean (ell (Y X)) α ∈ region lam
    · have hq : ‖quad (zMean (ell (Y X)) α)‖ ≤ height := hquad.2 (Set.mem_image_of_mem _ hz)
      have h1 := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 (sq_nonneg ‖zMean (ell (Y X)) α‖))
      have h2 := mul_nonneg hc0 hind0
      show ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 * ‖quad (zMean (ell (Y X)) α)‖ ≤
        height * (‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) +
          (1 + linear + bias) * (bad (Y X)).indicator (fun α => ‖F X α‖ ^ 2) α
      nlinarith
    · have hbad : α ∈ bad (Y X) := ⟨hα, hz⟩
      rw [Set.indicator_of_mem hbad]
      have hq := norm_quad_le hz1
      have hq0 := norm_nonneg (quad (zMean (ell (Y X)) α))
      have h1 : ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 * ‖quad (zMean (ell (Y X)) α)‖ ≤
          ‖F X α‖ ^ 2 * 1 * (1 + linear + bias) := by
        have h' := mul_le_mul hz2 hq hq0 zero_le_one
        have h'' := mul_le_mul_of_nonneg_left h' hF0
        nlinarith
      have h2 := mul_nonneg height_nonneg (mul_nonneg hF0 (sq_nonneg ‖zMean (ell (Y X)) α‖))
      show ‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2 * ‖quad (zMean (ell (Y X)) α)‖ ≤
        height * (‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) +
          (1 + linear + bias) * ‖F X α‖ ^ 2
      nlinarith
  have step3 : ∫ α, (height * (‖F X α‖ ^ 2 * ‖zMean (ell (Y X)) α‖ ^ 2) +
      (1 + linear + bias) * (bad (Y X)).indicator (fun α => ‖F X α‖ ^ 2) α) ∂haar =
      height * pairEnergy X + (1 + linear + bias) * mass (bad (Y X)) (F X) := by
    rw [integral_add (hintP.const_mul height)
      ((hintF.indicator hmeas).const_mul (1 + linear + bias)),
      integral_const_mul, integral_const_mul, integral_indicator hmeas]
    rfl
  linarith

end LinnikAssembly

open LinnikAssembly

/-- The centered cost: the region maximum on `D_λ` and the GRH mass bound outside it. -/
theorem lk_centered_cost_of (hquad : lk_quadratic_max) (hout : lk_outside_mass) :
    lk_centered_cost := by
  intro H ε hε
  obtain ⟨C, hC, hmass⟩ := hout H
  have hc : 0 < (1 + linear + bias) * C / (2 * ε) := by
    have : (0 : ℝ) < 1 + linear + bias := by norm_num [linear, bias]
    positivity
  obtain ⟨X₀, -, hX₀⟩ := ps_log_budget_of ((1 + linear + bias) * C / (2 * ε)) saving 0
    (by norm_num [saving])
  filter_upwards [hmass, eventually_ge_atTop X₀, eventually_ge_atTop 1] with X hX hX₀' hX1
  have hbase := centered_le_mass hquad X
  have hb := hX₀ X hX₀'
  rw [pow_zero, mul_one, abs_of_pos hc, div_le_iff₀ (by positivity)] at hb
  have hx0 : 0 < x X := by
    have := PowerSavingShell.one_le_x hX1
    linarith
  have hsplit : x X ^ saving * x X ^ (1 - saving) = x X := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hpos : 0 ≤ x X ^ (1 - saving) := Real.rpow_nonneg hx0.le _
  have hcost : (1 + linear + bias) * mass (bad (Y X)) (F X) ≤ ε * (Y X : ℝ) := by
    have h1 : (1 + linear + bias) * mass (bad (Y X)) (F X) ≤
        (1 + linear + bias) * (C * x X ^ (1 - saving)) :=
      mul_le_mul_of_nonneg_left hX (by norm_num [linear, bias])
    have h2 := mul_le_mul_of_nonneg_right hb hpos
    rw [PowerSavingGap.cast_Y X]
    nlinarith
  linarith

end Goldbach
