import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Set Real
namespace GBLinnikE2Mass

def K (r : ℝ) : ℝ := 4/(4+r^2)
def w (T r : ℝ) : ℝ := K r * Real.exp (-2*|r|/T)
def mass (T : ℝ) : ℝ := (∫ r : ℝ, w T r)/(2*Real.pi)

lemma K_nonneg (x : ℝ) : 0 ≤ K x := by unfold K; positivity

lemma K_cont : Continuous K := by
  unfold K
  exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
    (fun x => (show 0 < 4+x^2 by positivity).ne')

lemma K_integrable : Integrable K := by
  have h := integrable_inv_one_add_mul_sq (b := 1/2) (by norm_num)
  convert h using 1
  ext r
  unfold K
  have hp : 0 < 4+r^2 := by positivity
  have hp' : 0 < 1+((1/2:ℝ)*r)^2 := by positivity
  field_simp
  ring

lemma w_cont (T : ℝ) : Continuous (w T) := by
  unfold w
  exact K_cont.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).div_const T))

lemma w_integrable {T : ℝ} (hT : 0 < T) : Integrable (w T) := by
  refine K_integrable.mono' (w_cont T).aestronglyMeasurable ?_
  filter_upwards [] with r
  unfold w
  rw [Real.norm_of_nonneg (mul_nonneg (K_nonneg r) (Real.exp_pos _).le)]
  have h : Real.exp (-2*|r|/T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg r]) hT.le)
  simpa using mul_le_mul_of_nonneg_left h (K_nonneg r)

lemma mass_mono {T U : ℝ} (hT : 0 < T) (hTU : T ≤ U) : mass T ≤ mass U := by
  have hU := hT.trans_le hTU
  unfold mass
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono (w_integrable hT) (w_integrable hU)
  intro r
  unfold w
  apply mul_le_mul_of_nonneg_left _ (K_nonneg r)
  rw [Real.exp_le_exp]
  have hh : 2*|r|/U ≤ 2*|r|/T :=
    div_le_div_of_nonneg_left (by positivity) hT hTU
  simp only [neg_mul, neg_div]
  exact neg_le_neg hh

lemma int_K (h : ℝ) : (∫ r in 0..h, K r) = 2*arctan (h/2) := by
  have he (r : ℝ) : K (2*r) = 1/(1+r^2) := by
    unfold K
    have hp : 0 < 1+r^2 := by positivity
    field_simp
    <;> ring
  have hI := intervalIntegral.integral_comp_mul_left K (a := 0) (b := h/2) (c := 2) (by norm_num)
  simp_rw [he, integral_one_div_one_add_sq, arctan_zero, sub_zero,
    show (2:ℝ)*0=0 by ring, show 2*(h/2)=h by ring, smul_eq_mul] at hI
  linarith

lemma int_rK (h : ℝ) : (∫ r in 0..h, r*K r) = 2*Real.log (1+h^2/4) := by
  let f (x : ℝ) := 2 * Real.log (1+x^2/4)
  have hf (x : ℝ) : HasDerivAt f (x*K x) x := by
    have hp : 0 < 1+x^2/4 := by positivity
    have hD := ((hasDerivAt_id x).pow 2 |>.div_const 4 |>.const_add 1).log hp.ne' |>.const_mul 2
    convert hD using 1
    · rfl
    · unfold K
      dsimp
      field_simp <;> ring
  have hc := continuous_id.mul K_cont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hc.intervalIntegrable _ _)]
  unfold f
  simp

lemma mass_lower {T h : ℝ} (hT : 0 < T) (hh : 0 ≤ h) :
    (2/Real.pi)*(arctan (h/2)-(2/T)*Real.log (1+h^2/4)) ≤ mass T := by
  have hi := w_integrable hT
  have hmon : (∫ r in -h..h, w T r) ≤ ∫ r : ℝ, w T r := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun r =>
      mul_nonneg (K_nonneg r) (Real.exp_pos _).le)
  have he (r : ℝ) : w T (-r) = w T r := by simp [w,K]
  have hpair : (∫ r in -h..h, w T r) = 2*(∫ r in 0..h, w T r) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((w_cont T).intervalIntegrable (-h) 0) ((w_cont T).intervalIntegrable 0 h)]
    have hd := intervalIntegral.integral_comp_neg (w T) (a := 0) (b := h)
    simp only [he, neg_zero] at hd
    rw [← hd]
    ring
  rw [hpair] at hmon
  have hB : (∫ r in 0..h, K r * (1-2*r/T)) ≤ ∫ r in 0..h, w T r := by
    apply intervalIntegral.integral_mono_on hh
      ((K_cont.mul (by fun_prop)).intervalIntegrable _ _) ((w_cont T).intervalIntegrable _ _)
    intro r hr
    change K r * (1-2*r/T) ≤ w T r
    unfold w
    rw [abs_of_nonneg hr.1]
    apply mul_le_mul_of_nonneg_left _ (K_nonneg _)
    have hE := Real.add_one_le_exp (-2*r/T)
    convert hE using 1 <;> ring
  have hEval : (∫ r in 0..h, K r * (1-2*r/T)) =
      2*arctan (h/2)-(2/T)*(2*Real.log (1+h^2/4)) := by
    have he' (r : ℝ) : K r*(1-2*r/T) = K r-(2/T)*(r*K r) := by ring
    simp_rw [he']
    have hJ : IntervalIntegrable (fun r : ℝ => (2/T)*(r*K r)) volume 0 h :=
      ((continuous_id.mul K_cont).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (K_cont.intervalIntegrable 0 h) hJ,
      intervalIntegral.integral_const_mul, int_K, int_rK]
  rw [hEval] at hB
  unfold mass
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).2
  have heval : (2/Real.pi)*(arctan (h/2)-(2/T)*Real.log (1+h^2/4))*(2*Real.pi) =
      2*(2*arctan (h/2)-(2/T)*(2*Real.log (1+h^2/4))) := by field_simp
  rw [heval]
  linarith

#print axioms mass_lower
end GBLinnikE2Mass
