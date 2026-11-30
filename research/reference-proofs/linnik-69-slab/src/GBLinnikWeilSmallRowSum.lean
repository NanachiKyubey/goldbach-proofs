import GBLinnikWeilActualVarianceJensen
import GBLinnikWeilRowL1
open MeasureTheory
open scoped FourierTransform Convolution
noncomputable section
namespace GBLinnikWeilSmallShift
open GBLinnikMinorPoisson GBLinnikWeilWeightedRow
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMajorAnalyticHadamardBridge
open GBLinnikWeilActualDecay GBLinnikWeilActualArchimedean GBLinnikWeilFormula
open GBLinnikWeilRowL1 GBLinnikMinorWeilCos

lemma weighted_row_hasSum {ι : Type*} [Countable ι]
    (a τ : ℝ) (ha : 0 < a) (W : ℝ → ℂ)
    (hW : Integrable (fun u => (Real.exp (a*|u|):ℂ)*W u))
    (γ : ι → ℝ) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (R : ℝ → ℝ)
    (hR : ∀ t, HasSum (fun i => rowTerm a (γ i) (m i) t) (R t))
    (hJ : AEStronglyMeasurable (kernel a τ W))
    (hprod : Integrable (fun t => ‖kernel a τ W t‖ * R t)) :
    HasSum (fun i => (m i:ℂ)*𝓕 W ((γ i-τ)/(2*Real.pi)))
      (∫ t, kernel a τ W t * (R t:ℂ)) := by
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
  have hterm : (fun i => (m i:ℂ)*𝓕 W ((γ i-τ)/(2*Real.pi))) =
      fun i => ∫ t, F i t := by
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

  rw [hterm]
  exact hsum

/-- Actual positive smoothed finite zero row is bounded by the full checked
script row, with multiplicities counted by the existing analytic order. -/
theorem nonprincipal_ps_row {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (u c Y Y₀ τ : ℝ) (hu : 0 < u) (hc : 0 < c) (hY : 1 < Y)
    (hY₀ : 0 < Y₀) (hYY : Y₀ ≤ Real.log Y) (hQY : (q:ℝ) ≤ u*c*Real.sqrt Y)
    (Z : Finset (zeros χ)) :
    (∑ r ∈ Z, (analyticOrderNatAt χ.LFunction r.val:ℝ)*η (9/2) 0 (r.val.im-τ)) ≤
      Real.log Y/(2*Real.pi)*scriptRhs u c (9/2) 5.69300021 Y₀ τ := by
  let V : ℝ := 9/2
  let J := kernel 2 τ (W V)
  let R (t : ℝ) := (logDeriv (completion χ) (point (5/2) t)).re/Real.pi
  let _ : Countable (zeros χ) := zeros_countable χ hχ hp hGRH
  have hR (t : ℝ) : HasSum (fun r : zeros χ =>
      rowTerm 2 r.val.im (analyticOrderNatAt χ.LFunction r.val : ℝ) t) (R t) := by
    simpa only [R,rowTerm,show (5/2:ℝ)-1/2=2 by norm_num] using
      actual_dirichlet_poisson_row χ hχ hp hGRH (σ := (5/2:ℝ)) (by norm_num) t
  have hJ : Integrable J := shifted_integrable 2 V τ (by norm_num [V])
  have hP : Integrable (fun t => ‖J t‖*R t) :=
    row_product χ hχ hp hGRH J hJ (shifted_log_integrable 2 V τ 2 1 (by norm_num [V]) (by norm_num))
  have h := weighted_row_hasSum 2 τ (by norm_num) (W V) (amplified_integrable 2 V)
    (fun r : zeros χ => r.val.im) (fun r => (analyticOrderNatAt χ.LFunction r.val:ℝ))
    (fun _ => by positivity) R hR hJ.aestronglyMeasurable hP
  have he (t : ℝ) : 𝓕 (W V) (t/(2*Real.pi)) = (weilHatWidth V t:ℂ) := by
    rw [W_eq_corrWidth V (by norm_num [V])]
    exact corr_width_fourier V t (by norm_num [V])
  have hreal := (Complex.reCLM.hasSum h).div_const (2*Real.pi)
  have heq (r : zeros χ) :
      Complex.reCLM ((analyticOrderNatAt χ.LFunction r.val:ℂ)*
        𝓕 (W V) ((r.val.im-τ)/(2*Real.pi)))/(2*Real.pi) =
      (analyticOrderNatAt χ.LFunction r.val:ℝ)*η V 0 (r.val.im-τ) := by
    rw [he]
    change ((analyticOrderNatAt χ.LFunction r.val:ℂ)*(weilHatWidth V (r.val.im-τ):ℂ)).re/(2*Real.pi) = _
    unfold η
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.natCast_re,sub_zero]
    ring
  have hreal' : HasSum (fun r : zeros χ =>
      (analyticOrderNatAt χ.LFunction r.val:ℝ)*η V 0 (r.val.im-τ))
      ((∫ t, J t * (R t:ℂ)).re/(2*Real.pi)) := by
    convert hreal using 1
    · funext r
      exact (heq r).symm
    · rfl
  have hh := hreal'.summable.sum_le_tsum Z (fun i _ => mul_nonneg (by positivity)
    (eta_nonneg V 0 (i.val.im-τ) (by norm_num [V])))
  rw [hreal'.tsum_eq] at hh
  have hbound := actual_script_rhs_9_2 χ hχ hp hGRH u c Y Y₀ τ hu hc hY hY₀ hYY hQY
  have hs : (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ) *
      𝓕 (W (9/2)) ((r.val.im-τ)/(2*Real.pi))) = ∫ t, J t*(R t:ℂ) := by
    simpa only [V,J,Complex.ofReal_natCast] using h.tsum_eq
  rw [hs] at hbound
  have hLog : 0 < Real.log Y := hY₀.trans_le hYY
  have hπ : 0 < 2*Real.pi := by positivity
  have hB := div_le_div_of_nonneg_right ((div_le_iff₀ hLog).mp hbound) hπ.le
  have hE : scriptRhs u c (9/2) 5.69300021 Y₀ τ * Real.log Y / (2*Real.pi) =
      Real.log Y/(2*Real.pi)*scriptRhs u c (9/2) 5.69300021 Y₀ τ := by ring
  rw [hE] at hB
  exact hh.trans hB

#print axioms weighted_row_hasSum
#print axioms nonprincipal_ps_row
end GBLinnikWeilSmallShift
