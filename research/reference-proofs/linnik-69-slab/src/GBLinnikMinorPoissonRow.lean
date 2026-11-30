import GBLinnikMinorPoissonAngular
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory
open scoped FourierTransform Convolution
namespace GBLinnikMinorPoisson
open Real

theorem poisson_even (a x : ℝ) : poisson a (-x) = poisson a x := by
  unfold poisson
  rw [neg_sq]

/-- Put the center in the (P_a(t-gamma)) factor as in the Hadamard row,
rather than in the reversed argument of a convolution. -/
theorem convolution_pairing (a γ : ℝ) (J : ℝ → ℂ) :
    (poisson a ⋆[ContinuousLinearMap.mul ℂ ℂ] J) γ =
      ∫ t, J t * poisson a (t-γ) := by
  unfold MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  have h := integral_sub_left_eq_self (μ := volume)
    (fun x : ℝ => poisson a x * J (γ-x)) γ
  rw [← h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp
  rw [show γ-(γ-t)=t by ring, show γ-t = -(t-γ) by ring,poisson_even,mul_comm]

/-- Exact reduction of angular Weil zero pairing to a summable shared Hadamard
row. The summability/row premises are explicit and are not asserted here. -/
theorem angular_row_transfer {ι : Type*} [Countable ι]
    (a τ : ℝ) (ha : 0 < a) (W : ℝ → ℂ)
    (hW : Integrable (fun u => (Real.exp (a*|u|):ℂ)*W u))
    (γ : ι → ℝ) (R : ℝ → ℂ)
    (hR : ∀ t, R t = ∑' i, poisson a (t-γ i))
    (hInt : ∀ i, Integrable (fun t =>
      (𝓕 (fun u => (Real.exp (a*|u|):ℂ)*W u) ((t-τ)/(2*π))) * poisson a (t-γ i)))
    (hSum : Summable fun i => ∫ t,
      ‖(𝓕 (fun u => (Real.exp (a*|u|):ℂ)*W u) ((t-τ)/(2*π))) * poisson a (t-γ i)‖) :
    (∑' i, 𝓕 W ((γ i-τ)/(2*π))) =
      ∫ t, (𝓕 (fun u => (Real.exp (a*|u|):ℂ)*W u) ((t-τ)/(2*π))) * R t := by
  let J : ℝ → ℂ := fun t => 𝓕 (fun u => (Real.exp (a*|u|):ℂ)*W u) ((t-τ)/(2*π))
  have h (i : ι) : 𝓕 W ((γ i-τ)/(2*π)) = ∫ t, J t * poisson a (t-γ i) :=
    (angular_cancel_shift a τ (γ i) ha W hW).symm.trans (convolution_pairing a (γ i) J)
  simp_rw [h]
  rw [integral_tsum_of_summable_integral_norm hInt hSum]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by dsimp; rw [hR,tsum_mul_left]

#print axioms convolution_pairing
#print axioms angular_row_transfer

end GBLinnikMinorPoisson
