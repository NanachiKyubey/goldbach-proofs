import GBLinnikMajorAnalyticGammaQuarterSharp
import GBLinnikMajorAnalyticQuarterMoments
import GBLinnikMajorAnalyticContourPrincipalNorm

open Complex Set MeasureTheory Filter
namespace GBLinnikMajorAnalyticQuarterIntegral
open GBLinnikMajorAnalyticGammaQuarter
open GBLinnikMajorAnalyticGammaQuarterSharp
open GBLinnikMajorAnalyticGammaLaplace (K)
open GBLinnikMajorAnalyticQuarterMoments
noncomputable section

def delta (z : ℂ) (e : ℝ) := Real.pi/2-e*z.arg

lemma delta_pos {z : ℂ} (hz : 0<z.re) {e : ℝ} (he : e=1 ∨ e= -1) :
    0<delta z e := by
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  unfold delta
  rcases he with rfl|rfl <;> linarith [h.1,h.2]

/-- Fully explicit pointwise Γ envelope for either vertical half-line. -/
lemma K_quarter_half {z : ℂ} (hz : 0<z.re) {e : ℝ} (he : e=1 ∨ e= -1)
    {x : ℝ} (hx : 0<x) :
    ‖K z (p (1/4) (e*x))‖ ≤ (4*‖z‖^(-(1/4:ℝ)))*W (delta z e) x := by
  have hz0 : z≠0 := by intro z0; simp [z0] at hz
  have hex : e*x ≠ 0 := by rcases he with rfl|rfl <;> simp [hx.ne']
  have ha : |e*x|=x := by rcases he with rfl|rfl <;> simp [abs_of_pos hx]
  have h := gamma_quarter_bound_sharp hex
  rw [ha] at h
  unfold K W delta
  rw [norm_mul, norm_cpow_of_ne_zero hz0,neg_re,neg_im,p_re,p_im,mul_neg,Real.exp_neg,div_inv_eq_mul]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  rw [show -(Real.pi/2-e*z.arg)*x = (z.arg*(e*x))+(-(Real.pi/2)*x) by ring,Real.exp_add]
  ring

def boundHalf (z : ℂ) (e q c A : ℝ) : ℝ :=
  (4*‖z‖^(-(1/4:ℝ)))*M (delta z e)*
     (A+(9/2)*(Real.log (q*(4+3/(4*delta z e)))+1+c))

/-- Integrate the sharply quantified quarter-line norm on one sign.
The two actual characters use different row offsets, but this analytic
step is independent of the branch. -/
theorem vertical_half_integral {z : ℂ} (hz : 0<z.re)
    {e q c A : ℝ} (he : e=1 ∨ e= -1) (hq : 1≤q) (hc : 0≤c) (hA : 0≤A)
    (G : ℂ → ℂ)
    (hG : ∀ x>0, ‖G (p (1/4) (e*x))‖ ≤ A+(9/2)*(Real.log (q*(x+4))+1+c)) :
    ‖∫ x in Ioi (0:ℝ), G (p (1/4) (e*x))*K z (p (1/4) (e*x))‖ ≤
      boundHalf z e q c A := by
  let b := delta z e
  let C := 4*‖z‖^(-(1/4:ℝ))
  let J (x : ℝ) := W b x*Real.log (q*(x+4))
  let F (x : ℝ) := C*(((A+(9/2)*(1+c))*W b x)+(9/2)*J x)
  have hb : 0<b := delta_pos hz he
  have hC : 0≤C := by unfold C; positivity
  have hJ := (log_weight_int hb hq).1
  have hF : IntegrableOn F (Ioi 0) :=
    (((W_integrable hb).const_mul _).add (hJ.const_mul _)).const_mul _
  calc
    _ ≤ ∫ x in Ioi (0:ℝ), F x := by
      apply norm_integral_le_of_norm_le hF
      apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro x hx
      have hx' : 0<x := hx
      rw [norm_mul]
      have hG' := hG x hx'
      have hk := K_quarter_half hz he hx'
      have h := mul_le_mul hG' hk (norm_nonneg _)
        ((norm_nonneg _).trans hG')
      apply h.trans_eq
      unfold F J
      ring
    _ = C*((A+(9/2)*(1+c))*M b+(9/2)*(∫ x in Ioi (0:ℝ), J x)) := by
      unfold F
      rw [integral_const_mul,integral_add ((W_integrable hb).const_mul _) (hJ.const_mul _),
        integral_const_mul,integral_const_mul,W_int hb]
    _ ≤ _ := by
      have h := (log_weight_int hb hq).2
      change (∫ x in Ioi (0:ℝ), J x)≤_ at h
      apply (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (show 0≤(9/2:ℝ) by positivity))) hC).trans_eq
      unfold boundHalf b C
      ring

/-- Explicit bound on the whole 1/4 contour, with the opposite sign decaying
at its own rate rather than doubled at the slower rate. -/
theorem vertical_full_bound {z : ℂ} (hz : 0<z.re)
    {q c A : ℝ} (hq : 1≤q) (hc : 0≤c) (hA : 0≤A)
    (G : ℂ → ℂ)
    (hG : ∀ t : ℝ, ‖G (p (1/4) t)‖ ≤ A+(9/2)*(Real.log (q*(|t|+4))+1+c))
    (hI : Integrable (fun t : ℝ => G (p (1/4) t)*K z (p (1/4) t))) :
    ‖(1/(2*Real.pi):ℝ) • (∫ t : ℝ, G (p (1/4) t)*K z (p (1/4) t))‖ ≤
      (boundHalf z 1 q c A + boundHalf z (-1) q c A)/(2*Real.pi) := by
  let F (t : ℝ) := G (p (1/4) t)*K z (p (1/4) t)
  have hF := hI
  change Integrable F at hF
  have hN : (∫ t in Iic (0:ℝ), F t) = ∫ t in Ioi (0:ℝ), F (-t) := by
    simpa only [neg_neg,neg_zero] using (integral_comp_neg_Iic 0 (fun t => F (-t)))
  have h₁ := vertical_half_integral hz (e:=1) (Or.inl rfl) hq hc hA G
    (fun t ht => by simpa only [one_mul,abs_of_pos ht] using hG t)
  have h₂ := vertical_half_integral hz (e:=-1) (Or.inr rfl) hq hc hA G
    (fun t ht => by simpa only [neg_one_mul,abs_neg,abs_of_pos ht] using hG (-t))
  have h₁' : ‖∫ t in Ioi (0:ℝ), F t‖ ≤ boundHalf z 1 q c A := by simpa only [one_mul] using h₁
  have h₂' : ‖∫ t in Ioi (0:ℝ), F (-t)‖ ≤ boundHalf z (-1) q c A :=
    by simpa only [neg_one_mul] using h₂
  change ‖(1/(2*Real.pi):ℝ) • (∫ t : ℝ, F t)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    ← integral_add_compl measurableSet_Iic hF,hN,compl_Iic]
  have h := (norm_add_le (∫ t in Ioi (0:ℝ), F (-t)) (∫ t in Ioi (0:ℝ), F t)).trans (add_le_add h₂' h₁')
  have h' := mul_le_mul_of_nonneg_left h (show 0≤(1/(2*Real.pi):ℝ) by positivity)
  convert h' using 1 <;> ring

end
end GBLinnikMajorAnalyticQuarterIntegral
#print axioms GBLinnikMajorAnalyticQuarterIntegral.vertical_half_integral
#print axioms GBLinnikMajorAnalyticQuarterIntegral.vertical_full_bound
