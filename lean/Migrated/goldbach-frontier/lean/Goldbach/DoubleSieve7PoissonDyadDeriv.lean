import Goldbach.DoubleSieve7PoissonDyad
import Mathlib.Analysis.Fourier.FourierTransformDeriv

namespace Goldbach.DS7

open Finset Function MeasureTheory DS5Plan DoubleSieve5TypeI2Shell DoubleSieve5Poisson
open scoped ContDiff FourierTransform RealInnerProductSpace

noncomputable section

private abbrev Plane := WithLp 2 (ℝ × ℝ)

private def planeWeight (W : ℝ → ℝ → ℂ) (p : Plane) : ℂ := W p.ofLp.1 p.ofLp.2

private theorem plane_norm_le (p : Plane) : ‖p‖ ≤ ‖p.ofLp.1‖ + ‖p.ofLp.2‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 ≤ (‖p.ofLp.1‖ + ‖p.ofLp.2‖) ^ 2
  nlinarith only [mul_nonneg (norm_nonneg p.ofLp.1) (norm_nonneg p.ofLp.2)]

private theorem order_le_smooth (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (show (j : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)

private theorem planeWeight_fourier_bound :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ (W : ℝ → ℝ → ℂ) (U : ℝ), 0 ≤ U → Continuous (uncurry W) →
        (∀ u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W u v = 0) →
        (∀ u v, ‖W u v‖ ≤ U) →
        ContDiff ℝ ∞ (𝓕 (planeWeight W)) ∧
          ∀ j p, ‖iteratedFDeriv ℝ j (𝓕 (planeWeight W)) p‖ ≤ M j * U := by
  let S := Metric.closedBall (0 : Plane) 6
  let V := (volume S).toReal
  let L := innerSL (E := Plane) ℝ
  let M (j : ℕ) := (2 * Real.pi * ‖L‖) ^ j * 6 ^ j * V
  refine ⟨M, fun j => by dsimp [M, V]; positivity, ?_⟩
  intro W U hU hW hS hbound
  let f := planeWeight W
  have hcont : Continuous f := hW.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  have hcompact : IsCompact S := isCompact_closedBall _ _
  have hzero {p : Plane} (hp : p ∉ S) : f p = 0 := by
    apply hS
    by_contra! h
    apply hp
    have h₁ : |p.ofLp.1| ≤ 3 := abs_le.mpr ⟨by linarith [h.1.1], h.1.2⟩
    have h₂ : |p.ofLp.2| ≤ 3 := abs_le.mpr ⟨by linarith [h.2.1], h.2.2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (plane_norm_le p).trans ?_
    simpa [Real.norm_eq_abs, show (3 + 3 : ℝ) = 6 by norm_num] using add_le_add h₁ h₂
  have hf : HasCompactSupport f := HasCompactSupport.intro hcompact (fun _ hp => hzero hp)
  let G (j : ℕ) (p : Plane) := ‖p‖ ^ j * ‖f p‖
  have hG (j : ℕ) : Integrable (G j) :=
    ((continuous_norm.pow j).mul hcont.norm).integrable_of_hasCompactSupport hf.norm.mul_left
  have hG' (j : ℕ) : (∫ p, G j p) ≤ 6 ^ j * U * V := by
    have hEq : S.indicator (G j) = G j := by
      funext p
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp]
        simp [G, hzero hp]
    rw [← hEq, integral_indicator hcompact.measurableSet]
    have hfin : volume S < ⊤ := hcompact.measure_lt_top
    have hval : (∫ _ in S, (6 : ℝ) ^ j * U) = 6 ^ j * U * V := by
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    rw [← hval]
    refine setIntegral_mono_on (hG j).integrableOn (integrableOn_const hfin.ne) hcompact.measurableSet ?_
    intro p hp
    have hnorm : ‖p‖ ≤ 6 := by simpa [S, Metric.mem_closedBall] using hp
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (hbound _ _) (norm_nonneg _) (by positivity)
  have hMom (j : ℕ) (_ : j ≤ (⊤ : ℕ∞)) : Integrable (fun p : Plane => ‖p‖ ^ j * ‖f p‖) := hG j
  refine ⟨Real.contDiff_fourier (N := ⊤) hMom, fun j p => ?_⟩
  change ‖iteratedFDeriv ℝ j (𝓕 f) p‖ ≤ _
  rw [Real.iteratedFDeriv_fourier hMom hcont.aestronglyMeasurable (by simp)]
  let B := (2 * Real.pi * ‖L‖) ^ j
  calc
    _ ≤ ∫ v, ‖VectorFourier.fourierPowSMulRight L f v j‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    _ ≤ ∫ v, B * G j v := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((hG j).const_mul _) (ae_of_all _ fun v => ?_)
      have h := VectorFourier.norm_fourierPowSMulRight_le L f v j
      simpa only [B, G, mul_assoc] using h
    _ ≤ M j * U := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hG' j) (by dsimp [B]; positivity)).trans_eq (by dsimp [M, B]; ring)

private theorem smoothReciprocal_derivative_bound :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ j u, u ∈ Set.Icc (0 : ℝ) 4 → ‖iteratedFDeriv ℝ j smoothReciprocal u‖ ≤ M j := by
  have h (j : ℕ) : ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 4,
      ‖iteratedFDeriv ℝ j smoothReciprocal u‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      (smoothReciprocal_smooth.continuous_iteratedFDeriv (order_le_smooth j)).continuousOn
  choose M hM using h
  exact ⟨fun j => max 0 (M j), fun _ => le_max_left _ _, fun j u hu => (hM j u hu).trans (le_max_right _ _)⟩

/-- Differentiation in the common variable `u=h/H` costs at most one
power of the normalized frequency scale per derivative. -/
theorem modulusScaledFT_derivative_bound :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ (W : ℝ → ℝ → ℂ) (A B H T U : ℝ) (p : ℤ × ℤ),
        1 ≤ T → 0 ≤ U → Continuous (uncurry W) →
        |(p.1 : ℝ) * A / H| ≤ 3 * T → |(p.2 : ℝ) * B / H| ≤ 3 * T →
        (∀ u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W u v = 0) →
        (∀ u v, ‖W u v‖ ≤ U) →
        ContDiff ℝ ∞ (modulusScaledFT W A B H p) ∧
          ∀ j u, u ∈ Set.Icc (0 : ℝ) 4 →
            ‖iteratedFDeriv ℝ j (modulusScaledFT W A B H p) u‖ ≤ M j * U * T ^ j := by
  obtain ⟨M, hM, hF⟩ := planeWeight_fourier_bound
  obtain ⟨D, hD, hrec⟩ := smoothReciprocal_derivative_bound
  let M₀ (j : ℕ) := ∑ i ∈ range (j + 1), M i
  let D₀ (j : ℕ) := 1 + ∑ i ∈ range (j + 1), D i
  have hM₀ (j : ℕ) : 0 ≤ M₀ j := sum_nonneg fun i _ => hM i
  have hD₀ (j : ℕ) : 1 ≤ D₀ j := le_add_of_nonneg_right (sum_nonneg fun i _ => hD i)
  let B₀ (j : ℕ) : ℝ := j.factorial * M₀ j * (6 * D₀ j) ^ j
  refine ⟨B₀, fun j => by dsimp [B₀]; positivity [(hD₀ j), hM₀ j], ?_⟩
  intro W A B H T U p hT hU hW hp₁ hp₂ hS hbound
  have hsupp : HasCompactSupport (uncurry W) := by
    apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc)
    intro q hq
    exact hS _ _ (by simpa only [Set.mem_prod, not_and_or] using hq)
  let v : Plane := WithLp.toLp 2 ((p.1 : ℝ) * A / H, (p.2 : ℝ) * B / H)
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  let G : ℝ → Plane := L ∘ smoothReciprocal
  have hG : ContDiff ℝ ∞ G := L.contDiff.comp smoothReciprocal_smooth
  have hv : ‖v‖ ≤ 6 * T := by
    refine (plane_norm_le v).trans ?_
    change ‖(p.1 : ℝ) * A / H‖ + ‖(p.2 : ℝ) * B / H‖ ≤ _
    simpa only [Real.norm_eq_abs, ← add_mul, show (3 + 3 : ℝ) = 6 by norm_num] using add_le_add hp₁ hp₂
  let F := 𝓕 (planeWeight W)
  obtain ⟨hFc, hFb⟩ := hF W U hU hW hS hbound
  have heq : modulusScaledFT W A B H p = F ∘ G := by
    funext u
    unfold modulusScaledFT
    rw [ft2_eq_fourier hW hsupp]
    change F _ = F (smoothReciprocal u • v)
    congr 1
    change WithLp.toLp 2 _ = WithLp.toLp 2 _
    congr 1
    ext <;> simp [v, mul_comm]
  rw [heq]
  refine ⟨hFc.comp hG, fun j u hu => ?_⟩
  have hDj : 1 ≤ 6 * D₀ j * T := by
    have h := one_le_mul_of_one_le_of_one_le (hD₀ j) hT
    linarith only [h]
  have hd (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i G u‖ ≤ (6 * D₀ j * T) ^ i := by
    have hD' : D i ≤ D₀ j :=
      (single_le_sum (fun i _ => hD i) (mem_range.mpr (by omega : i < j + 1))).trans
        (le_add_of_nonneg_left zero_le_one)
    calc
      _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i smoothReciprocal u‖ :=
        L.norm_iteratedFDeriv_comp_left smoothReciprocal_smooth.contDiffAt (order_le_smooth i)
      _ ≤ (6 * T) * D₀ j := by rw [ContinuousLinearMap.norm_toSpanSingleton]; gcongr; exact (hrec i u hu).trans hD'
      _ = (6 * D₀ j * T) ^ (1 : ℕ) := by ring
      _ ≤ _ := pow_le_pow_right₀ hDj hi₁
  have hC (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i F (G u)‖ ≤ M₀ j * U :=
    (hFb i _).trans (mul_le_mul_of_nonneg_right
      (single_le_sum (fun i _ => hM i) (mem_range.mpr (by omega : i < j + 1))) hU)
  exact (norm_iteratedFDeriv_comp_le hFc hG (order_le_smooth j) u hC hd).trans_eq
    (by dsimp [B₀]; rw [mul_pow]; ring)

theorem commonRectangle_scaled_bounds {X : ℕ} {r A B H : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hH : 0 < H) {p : ℤ × ℤ} (hp : p ∈ commonRectangle X r A B H) :
    |(p.1 : ℝ) * A / H| ≤ 3 * x X ^ (12 * r) ∧
      |(p.2 : ℝ) * B / H| ≤ 3 * x X ^ (12 * r) := by
  obtain ⟨hp₁, hp₂⟩ := mem_dualRectangle.mp hp
  constructor
  · rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos hA hH)]
    exact (le_div_iff₀ (div_pos hA hH)).mp hp₁
  · rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos hB hH)]
    exact (le_div_iff₀ (div_pos hB hH)).mp hp₂

/-- Grouping signed products charges at most twice the divisor count in
every derivative order, including order zero. -/
theorem commonPoissonCoeff_derivative_bound :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ ∀ (X : ℕ) (r A B H U : ℝ) (c : ℕ → ℂ)
      (W : ℕ → ℝ → ℝ → ℂ),
      1 ≤ x X → 0 ≤ r → 0 < A → 0 < B → 0 < H → 0 ≤ U →
      (∀ n, Continuous (uncurry (W n))) →
      (∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) →
      (∀ n u v, ‖W n u v‖ ≤ U) →
      let S := commonRectangle X r A B H
      ∀ n k, ContDiff ℝ ∞ (commonPoissonCoeff S A B H c W n k) ∧
        ∀ j u, u ∈ Set.Icc (0 : ℝ) 4 →
          ‖iteratedFDeriv ℝ j (commonPoissonCoeff S A B H c W n k) u‖ ≤
            (2 * (k.natAbs.divisors.card : ℝ)) * M j * U * ‖c n‖ * (x X ^ (12 * r)) ^ j := by
  obtain ⟨M, hM, hft⟩ := modulusScaledFT_derivative_bound
  refine ⟨M, hM, ?_⟩
  intro X r A B H U c W hx hr hA hB hH hU hW hS hbound S n k
  let T := x X ^ (12 * r)
  have hT : 1 ≤ T := Real.one_le_rpow hx (by positivity)
  have hfact (p : ℤ × ℤ) (hp : p ∈ S) :=
    let hb := commonRectangle_scaled_bounds hA hB hH hp
    hft (W n) A B H T U p hT hU (hW n) hb.1 hb.2 (hS n) (hbound n)
  by_cases hk : k = 0
  · subst k
    have he : commonPoissonCoeff S A B H c W n 0 = (fun _ => 0) := by
      funext u
      simp [commonPoissonCoeff, dualCoefficient]
    rw [he]
    simp [contDiff_const, iteratedFDeriv_fun_zero]
  · let I := S.filter (fun p => p.1 * p.2 = k)
    let F (p : ℤ × ℤ) (u : ℝ) := c n * modulusScaledFT (W n) A B H p u
    have hEq : commonPoissonCoeff S A B H c W n k = fun u => ∑ p ∈ I, F p u := by
      funext u
      simp only [commonPoissonCoeff, dualCoefficient, if_neg hk, F, I]
    have hc (p) (hp : p ∈ I) : ContDiff ℝ ∞ (F p) :=
      contDiff_const.mul (hfact p (mem_filter.mp hp).1).1
    rw [hEq]
    refine ⟨ContDiff.sum hc, fun j u hu => ?_⟩
    rw [iteratedFDeriv_fun_sum_apply (fun p hp =>
      ((hc p hp).of_le (order_le_smooth j)).contDiffAt)]
    let E := M j * U * ‖c n‖ * T ^ j
    have hpoint (p) (hp : p ∈ I) : ‖iteratedFDeriv ℝ j (F p) u‖ ≤ E := by
      let L := ContinuousLinearMap.mul ℝ ℂ (c n)
      have h := hfact p (mem_filter.mp hp).1
      change ‖iteratedFDeriv ℝ j (L ∘ modulusScaledFT (W n) A B H p) u‖ ≤ E
      calc
        _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (modulusScaledFT (W n) A B H p) u‖ :=
          L.norm_iteratedFDeriv_comp_left h.1.contDiffAt (order_le_smooth j)
        _ ≤ ‖c n‖ * (M j * U * T ^ j) :=
          mul_le_mul (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _) (h.2 j u hu)
            (norm_nonneg _) (norm_nonneg _)
        _ = E := by dsimp [E]; ring
    have hI : (I.card : ℝ) ≤ 2 * (k.natAbs.divisors.card : ℝ) := by
      exact_mod_cast signed_factor_fiber_card S hk
    calc
      _ ≤ ∑ _p ∈ I, E := norm_sum_le_of_le _ hpoint
      _ = (I.card : ℝ) * E := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (k.natAbs.divisors.card : ℝ)) * E :=
        mul_le_mul_of_nonneg_right hI (by dsimp [E]; positivity [hM j])
      _ = _ := by dsimp [E]; ring

end

end Goldbach.DS7
