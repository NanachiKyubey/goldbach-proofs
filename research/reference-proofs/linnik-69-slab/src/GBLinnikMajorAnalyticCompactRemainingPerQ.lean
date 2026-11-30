import GBLinnikMajorAnalyticCompactMersennePacket

open MeasureTheory Finset ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikCircle GBLinnikMajor GBLinnikWeights GBLinnikMajorAnalyticCompactPhi
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
noncomputable section
set_option maxHeartbeats 800000

lemma sqfree_ratio_sq {q : ℕ} (hq : Squarefree q) :
    ‖moebiusRatio q‖^2=1/(q.totient:ℝ)^2 := by
  unfold moebiusRatio
  rw [norm_div,Complex.norm_natCast,div_pow]
  have h : ‖((ArithmeticFunction.moebius q:ℤ):ℂ)‖=1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hq
  rw [h,one_pow]

lemma not_sqfree_denominator_zero {q N K d : ℕ} (hq : ¬Squarefree q) :
    denominatorMass N K d q=0 := by
  unfold denominatorMass moebiusRatio
  simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

def pairCap (K q : ℕ) : ℝ :=
  ∑ m : Fin K, ∑ n : Fin K, (weight K m*weight K n)*
    (‖ram q (shFreq m-shFreq n)‖/(q.totient:ℝ)^2)

theorem angular_remaining_perQ {N K d q : ℕ} (hN : 2<N) (hK : 4≤K)
    (hd : d≤10) (hq : Squarefree q) :
    denominatorMass N K d q ≤ pairCap K q := by
  let g : ℝ→ℝ := fun β => rho N β*∑ a ∈ reduced q, ‖shiftSpectrum K ((a.val:ℝ)/q+β)‖^2
  let v : ℝ := ((3:ℝ)*N/8)
  have hv : 0<v := by unfold v; positivity
  have hCont (a : ZMod q) : Continuous (fun β => ‖shiftSpectrum K ((a.val:ℝ)/q+β)‖^2) :=
    (((shiftSpectrum_cont K).comp (continuous_const.add continuous_id)).norm.pow 2)
  have hM : (∑ a ∈ reduced q, angularMean N K d q a.val)≤(∫ β in -(1/2:ℝ)..1/2,g β)/v := by
    unfold angularMean
    rw [←Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hv.le
    have hEq : (∫ β in -(1/2:ℝ)..1/2,g β)=
        ∑ a∈reduced q,∫ β in -(1/2:ℝ)..1/2,rho N β*‖shiftSpectrum K ((a.val:ℝ)/q+β)‖^2 := by
      unfold g
      simp_rw [Finset.mul_sum]
      apply intervalIntegral.integral_finsetSum
      intro a _
      exact ((rho_continuous N).mul (hCont a)).intervalIntegrable _ _
    rw [hEq]
    apply Finset.sum_le_sum
    intro a _
    apply intervalIntegral.integral_mono_on (by norm_num : -(1/2:ℝ)≤1/2)
    · exact ((angular_continuous K d q a.val).mul (rho_continuous N)).intervalIntegrable _ _
    · exact ((rho_continuous N).mul (hCont a)).intervalIntegrable _ _
    · intro β _
      rw [mul_comm (rho N β)]
      exact mul_le_mul_of_nonneg_right (angular_bounds hK hd β).2 (sq_nonneg _)
  have hNorm : (∫ β in -(1/2:ℝ)..1/2,g β)/v ≤
      ∑ m : Fin K, ∑ n : Fin K, (weight K m*weight K n)*‖ram q (shFreq m-shFreq n)‖ := by
    have he : (((∫ β in -(1/2:ℝ)..1/2,g β)/v:ℝ):ℂ) =
      ∑ m : Fin K, ∑ n : Fin K, ((weight K m*weight K n:ℝ):ℂ)*
        ram q (shFreq m-shFreq n)*rhoTransform N (shFreq m-shFreq n) := by
      rw [Complex.ofReal_div]
      have hI : ((∫ β in -(1/2:ℝ)..1/2,g β:ℝ):ℂ) =
          ∫ β in -(1/2:ℝ)..1/2, ((g β:ℝ):ℂ) := by
        rw [intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le (by norm_num),
          integral_complex_ofReal]
      rw [hI]
      unfold g v
      push_cast
      have hh := angular_square_integrated N K q
      push_cast at hh
      exact hh
    have h0 : 0≤(∫ β in -(1/2:ℝ)..1/2,g β)/v := by
      apply div_nonneg _ hv.le
      exact intervalIntegral.integral_nonneg (by norm_num) (fun β _ =>
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [←Real.norm_of_nonneg h0,←Complex.norm_real,he]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => (norm_sum_le _ _).trans ?_)
    apply Finset.sum_le_sum
    intro n _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))]
    exact mul_le_of_le_one_right (by positivity [weight_nonneg K m,weight_nonneg K n]) (rhoTransform_norm hN _)
  unfold denominatorMass pairCap
  rw [sqfree_ratio_sq hq]
  refine (mul_le_mul_of_nonneg_left (hM.trans hNorm) (by positivity)).trans_eq ?_
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  ring

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.angular_remaining_perQ
