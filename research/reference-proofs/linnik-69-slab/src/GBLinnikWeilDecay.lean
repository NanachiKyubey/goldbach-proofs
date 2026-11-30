import GBLinnikWeilExponentialTail
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set
namespace GBLinnikWeilDecay
open GBLinnikWeilExponentialTail

noncomputable def L (T x : ℝ) := x/(1+Real.exp (2*T*x))

theorem deriv_L (T x : ℝ) :
    HasDerivAt (L T) ((1+Real.exp (2*T*x) - x*(Real.exp (2*T*x)*(2*T))) /
      (1+Real.exp (2*T*x))^2) x := by
  have h := (((hasDerivAt_id x).const_mul (2*T)).exp).const_add 1
  convert (hasDerivAt_id x).div h (by positivity : 1+Real.exp (2*T*x) ≠ 0) using 1
  · funext y; rfl
  · simp

theorem L_antitone {T a : ℝ} (hT : 0 ≤ T) (ha : 1 ≤ T*a) :
    AntitoneOn (L T) (Ici a) := by
  have hd (x : ℝ) : DifferentiableAt ℝ (L T) x := (deriv_L T x).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableWithinAt)
  intro x hx
  have hax : a ≤ x := by rw [interior_Ici] at hx; exact hx.le
  have hTx : 1 ≤ T*x := ha.trans (mul_le_mul_of_nonneg_left hax hT)
  rw [(deriv_L T x).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have hE : 1 ≤ Real.exp (2*T*x) := Real.one_le_exp_iff.mpr (by linarith)
  have h2 := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 2*T*x by linarith) (Real.exp_nonneg (2*T*x))
  nlinarith only [hE,h2]

noncomputable def scaledLog (α t : ℝ) :=
  Real.log (1+Real.exp (-2*α*t)) - (1/2)*Real.log (1+Real.exp (-2*Real.pi*t))

theorem log_exp_deriv (k t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (1+Real.exp (-k*t))) (-k/(1+Real.exp (k*t))) t := by
  have h := ((((hasDerivAt_id t).const_mul (-k)).exp).const_add 1).log (by positivity)
  convert h using 1
  simp only [id]
  rw [neg_mul,Real.exp_neg]
  have hp : Real.exp (k*t) ≠ 0 := (Real.exp_pos _).ne'
  have hp' : 1+Real.exp (k*t) ≠ 0 := by positivity
  have hp'' : 1+(Real.exp (k*t))⁻¹ ≠ 0 := by positivity
  field_simp; simp [id,add_comm]

theorem deriv_scaledLog (α t : ℝ) :
    HasDerivAt (scaledLog α) (-2*L t α + L t Real.pi) t := by
  unfold scaledLog L
  have h := (log_exp_deriv (2*α) t).sub ((log_exp_deriv (2*Real.pi) t).const_mul (1/2))
  convert h using 1
  · funext z
    simp only [Pi.sub_apply,neg_mul]
  ·
    simp only [neg_mul]
    rw [show 2*t*α = 2*α*t by ring,show 2*t*Real.pi = 2*Real.pi*t by ring]
    ring

theorem scaledLog_antitone {α T : ℝ} (hα : 0 ≤ α) (hα' : α ≤ Real.pi)
    (hT : 0 ≤ T) (hTα : 1 ≤ T*α) : AntitoneOn (scaledLog α) (Ici T) := by
  have hd (x : ℝ) := (deriv_scaledLog α x).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableWithinAt)
  intro x hx
  have hxT : T ≤ x := by rw [interior_Ici] at hx; exact hx.le
  have hh : 1 ≤ x*α := hTα.trans (mul_le_mul_of_nonneg_right hxT hα)
  have hc := L_antitone (hT.trans hxT) hh
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hα') hα'
  have hA : 0 ≤ L x α := by unfold L; positivity
  rw [(deriv_scaledLog α x).deriv]
  linarith

theorem exp_scaledLog (α t : ℝ) :
    Real.exp (scaledLog α t) =
      Real.exp ((Real.pi/2-α)*t)*envelope (Real.pi/2-α) t := by
  have hD : 0 < 1+Real.exp (-2*Real.pi*t) := by positivity
  have hR : Real.exp ((1/2)*Real.log (1+Real.exp (-2*Real.pi*t))) = den t := by
    unfold den
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hD]
    congr 1
    ring
  rw [scaledLog,Real.exp_sub,Real.exp_log (by positivity),hR]
  unfold envelope num
  rw [← mul_div_assoc,mul_add,← Real.exp_add,← Real.exp_add]
  have h₀ : (Real.pi/2-α)*t + -(Real.pi/2-α)*t = 0 := by ring
  have h₁ : (Real.pi/2-α)*t + -(Real.pi-(Real.pi/2-α))*t = -2*α*t := by ring
  rw [h₀,h₁,Real.exp_zero]

theorem endpoint_exp_decay {α T u : ℝ} (hα : 0 ≤ α) (hα' : α ≤ Real.pi)
    (hT : 0 ≤ T) (hTα : 1 ≤ T*α) (hu : 0 ≤ u) :
    envelope (Real.pi/2-α) (T+u) ≤ envelope (Real.pi/2-α) T *
      Real.exp (-(Real.pi/2-α)*u) := by
  let δ := Real.pi/2-α
  have h := scaledLog_antitone hα hα' hT hTα
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith : T ≤ T+u))
    (by linarith : T ≤ T+u)
  have he := Real.exp_le_exp.mpr h
  rw [exp_scaledLog,exp_scaledLog] at he
  change Real.exp (δ*(T+u))*envelope δ (T+u) ≤ Real.exp (δ*T)*envelope δ T at he
  have he' := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (-(δ*(T+u))))
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel, Real.exp_zero,one_mul,← mul_assoc,← Real.exp_add] at he'
  rw [show -(δ*(T+u))+δ*T = -δ*u by ring] at he'
  exact he'.trans_eq (mul_comm _ _)

#print axioms endpoint_exp_decay
#print axioms scaledLog_antitone
end GBLinnikWeilDecay
