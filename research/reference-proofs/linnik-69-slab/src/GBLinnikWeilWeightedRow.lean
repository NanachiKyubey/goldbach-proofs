import GBLinnikMinorPoissonGamma

open MeasureTheory
open scoped FourierTransform Convolution
noncomputable section
namespace GBLinnikWeilWeightedRow
open GBLinnikMinorPoisson

def kernel (a τ : ℝ) (W : ℝ → ℂ) (t : ℝ) : ℂ :=
  𝓕 (fun u => (Real.exp (a*|u|):ℂ)*W u) ((t-τ)/(2*Real.pi))

lemma weighted_row_transfer {ι : Type*} [Countable ι]
    (a τ : ℝ) (ha : 0 < a) (W : ℝ → ℂ)
    (hW : Integrable (fun u => (Real.exp (a*|u|):ℂ)*W u))
    (γ : ι → ℝ) (m : ι → ℝ) (R : ℝ → ℂ)
    (hR : ∀ t, R t = ∑' i, (m i:ℂ)*poisson a (t-γ i))
    (hInt : ∀ i, Integrable (fun t => kernel a τ W t *((m i:ℂ)*poisson a (t-γ i))))
    (hSum : Summable fun i => ∫ t, ‖kernel a τ W t *((m i:ℂ)*poisson a (t-γ i))‖) :
    (∑' i, (m i:ℂ)*𝓕 W ((γ i-τ)/(2*Real.pi))) =
      ∫ t, kernel a τ W t * R t := by
  let J := kernel a τ W
  have h (i : ι) : (m i:ℂ)*𝓕 W ((γ i-τ)/(2*Real.pi)) =
      ∫ t, J t * ((m i:ℂ)*poisson a (t-γ i)) := by
    have hz := (angular_cancel_shift a τ (γ i) ha W hW).symm.trans (convolution_pairing a (γ i) J)
    rw [hz, ← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    change (m i:ℂ)*(J t*poisson a (t-γ i)) = J t*((m i:ℂ)*poisson a (t-γ i))
    ring
  simp_rw [h]
  rw [integral_tsum_of_summable_integral_norm hInt hSum]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by dsimp only; rw [hR, tsum_mul_left]

def rowTerm (a : ℝ) (γ m t : ℝ) : ℝ :=
  m * (a/(Real.pi*(a^2+(t-γ)^2)))

lemma weighted_row_integrable {ι : Type*} [Countable ι]
    (a τ : ℝ) (ha : 0 < a) (W : ℝ → ℂ)
    (hW : Integrable (fun u => (Real.exp (a*|u|):ℂ)*W u))
    (γ : ι → ℝ) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (R : ℝ → ℝ)
    (hR : ∀ t, HasSum (fun i => rowTerm a (γ i) (m i) t) (R t))
    (hJ : AEStronglyMeasurable (kernel a τ W))
    (hprod : Integrable (fun t => ‖kernel a τ W t‖ * R t)) :
    (∑' i, (m i:ℂ)*𝓕 W ((γ i-τ)/(2*Real.pi))) =
      ∫ t, kernel a τ W t * (R t:ℂ) := by
  let J := kernel a τ W
  let p (i : ι) (t : ℝ) : ℝ := rowTerm a (γ i) (m i) t
  let F (i : ι) (t : ℝ) : ℂ := J t * (p i t:ℂ)
  let G (i : ι) (t : ℝ) := ‖J t‖ * p i t
  have hPt (i : ι) : Continuous (p i) := by
    unfold p rowTerm
    fun_prop (disch := intro t; positivity)
  have hP (i : ι) (t : ℝ) : 0 ≤ p i t := by
    unfold p rowTerm
    positivity [hm i]
  have hmeas (i : ι) : AEStronglyMeasurable (F i) := by
    exact hJ.mul (Complex.continuous_ofReal.comp (hPt i)).aestronglyMeasurable
  have hlim (t : ℝ) : HasSum (fun i => F i t) (J t * (R t:ℂ)) := by
    exact ((Complex.ofRealCLM.hasSum (hR t))).mul_left _
  have hs (t : ℝ) : HasSum (fun i => G i t) (‖J t‖ * R t) := (hR t).mul_left _
  have hnormal (i : ι) (t : ℝ) : ‖F i t‖ = G i t := by
    simp only [F, G, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP i t)]
  have hsum := hasSum_integral_of_dominated_convergence G hmeas
    (fun i => Filter.Eventually.of_forall fun t => (hnormal i t).le)
    (Filter.Eventually.of_forall fun t => (hs t).summable)
    (hprod.congr (Filter.Eventually.of_forall fun t => (hs t).tsum_eq.symm))
    (Filter.Eventually.of_forall hlim)
  rw [← hsum.tsum_eq]
  congr 1
  funext i
  have hz := (angular_cancel_shift a τ (γ i) ha W hW).symm.trans (convolution_pairing a (γ i) J)
  rw [hz, ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  change (m i:ℂ)*(J t*poisson a (t-γ i)) = J t*(p i t:ℂ)
  unfold p rowTerm
  rw [Complex.ofReal_mul]
  unfold poisson
  ring

#print axioms weighted_row_integrable
#print axioms weighted_row_transfer
end GBLinnikWeilWeightedRow
