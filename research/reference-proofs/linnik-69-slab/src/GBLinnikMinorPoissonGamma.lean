import GBLinnikMinorPoissonRow

open MeasureTheory
open scoped FourierTransform Convolution
namespace GBLinnikMinorPoisson
open Real

theorem poisson_norm_le (a v : ℝ) (ha : 0 < a) :
    ‖poisson a v‖ ≤ 1/(π*a) := by
  have hπ := pi_pos
  unfold poisson
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hd : 0 < π*a^2 := by positivity
  calc
    _ ≤ a/(π*a^2) := div_le_div_of_nonneg_left ha.le hd
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg v)) hπ.le)
    _ = _ := by field_simp

/-- Move a Poisson pulse from the Dirichlet gamma row onto the test.
This is the pointwise semigroup calculation followed by a justified Fubini swap. -/
theorem semigroup_pairing (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (J : ℝ → ℂ) (hJ : Integrable J) :
    (∫ t, J t * poisson (a+b) t) =
      ∫ u, (poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ] J) u * poisson b u := by
  let K := fun t u : ℝ => J t * poisson a (t-u) * poisson b u
  have hP : Continuous (poisson a) := by
    unfold poisson
    apply Complex.continuous_ofReal.comp
    exact continuous_const.div (continuous_const.mul
      (continuous_const.add (continuous_id.pow 2)))
      (fun t => mul_ne_zero pi_ne_zero ((show 0 < a^2+t^2 by positivity).ne'))
  have hC : Continuous (fun z : ℝ × ℝ => poisson a (z.1-z.2)) :=
    hP.comp (continuous_fst.sub continuous_snd)
  have hp := poisson_integrable b hb
  have hB := (hJ.norm.mul_prod hp.norm).const_mul (1/(π*a))
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine hB.mono ((hJ.aestronglyMeasurable.comp_fst.mul hC.aestronglyMeasurable).mul
      hp.aestronglyMeasurable.comp_snd) ?_
    apply Filter.Eventually.of_forall
    intro p
    change ‖K p.1 p.2‖ ≤ ‖(1/(π*a))*(‖J p.1‖*‖poisson b p.2‖)‖
    rw [Real.norm_of_nonneg (by positivity)]
    unfold K
    rw [norm_mul,norm_mul,show (1/(π*a))*(‖J p.1‖*‖poisson b p.2‖)=
      (‖J p.1‖*(1/(π*a)))*‖poisson b p.2‖ by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (poisson_norm_le _ _ ha) (norm_nonneg _))
      (norm_nonneg _)
  calc
    _ = ∫ t, ∫ u, K t u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change J t * poisson (a+b) t = ∫ u, K t u
      rw [add_comm a b, ← poisson_semigroup b a hb ha]
      unfold MeasureTheory.convolution
      simp only [ContinuousLinearMap.mul_apply']
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      change J t * (poisson b u * poisson a (t-u)) = K t u
      unfold K
      ring
    _ = ∫ u, ∫ t, K t u := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      change (∫ t, K t u) = (poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ] J) u * poisson b u
      rw [convolution_pairing, ← integral_mul_const]

#print axioms semigroup_pairing
end GBLinnikMinorPoisson
