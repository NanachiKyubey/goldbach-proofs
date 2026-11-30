import GBLinnikWeilLogIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Set
namespace GBLinnikWeilActualDecay
open Real
noncomputable section

def b (V : ℝ) := π/V
def W0 (V u : ℝ) := (1-u/V)*cos (b V*u)+sin (b V*u)/π
def W1 (V u : ℝ) := -(b V)*(1-u/V)*sin (b V*u)
def W2 (V u : ℝ) := (b V/V)*sin (b V*u)-(b V)^2*(1-u/V)*cos (b V*u)

def g (a V u : ℝ) := rexp (a*u)*W0 V u
def g1 (a V u : ℝ) := rexp (a*u)*(a*W0 V u+W1 V u)
def g2 (a V u : ℝ) := rexp (a*u)*(a^2*W0 V u+2*a*W1 V u+W2 V u)

private theorem scaleDeriv (k u : ℝ) : HasDerivAt (fun x : ℝ => k*x) k u := by
  simpa only [id,mul_one] using (hasDerivAt_id u).const_mul k

private theorem weightDeriv (V u : ℝ) :
    HasDerivAt (fun x : ℝ => 1-x/V) (-(1/V)) u := by
  simpa only [id] using ((hasDerivAt_id u).div_const V).const_sub 1

theorem W0_deriv {V : ℝ} (hv : 0 < V) (u : ℝ) :
    HasDerivAt (W0 V) (W1 V u) u := by
  have h := ((weightDeriv V u).mul (scaleDeriv (b V) u).cos).add
    ((scaleDeriv (b V) u).sin.div_const π)
  have hpi := pi_ne_zero
  have hv' := hv.ne'
  convert h using 1
  · rfl
  unfold W1 b
  field_simp
  ring

theorem W1_deriv (V u : ℝ) : HasDerivAt (W1 V) (W2 V u) u := by
  have h := ((weightDeriv V u).const_mul (-(b V))).mul (scaleDeriv (b V) u).sin
  convert h using 1
  · rfl
  unfold W2
  ring

theorem g_deriv {V : ℝ} (hv : 0 < V) (a u : ℝ) :
    HasDerivAt (g a V) (g1 a V u) u := by
  have h := (scaleDeriv a u).exp.mul (W0_deriv hv u)
  convert h using 1
  · rfl
  unfold g1
  ring

theorem g1_deriv {V : ℝ} (hv : 0 < V) (a u : ℝ) :
    HasDerivAt (g1 a V) (g2 a V u) u := by
  have h := (scaleDeriv a u).exp.mul (((W0_deriv hv u).const_mul a).add (W1_deriv V u))
  convert h using 1
  · rfl
  unfold g2
  simp only [Pi.add_apply]
  ring

theorem g_V {V : ℝ} (hv : 0 < V) (a : ℝ) : g a V V = 0 := by
  have hb : b V*V = π := div_mul_cancel₀ π hv.ne'
  simp [g,W0,hb,hv.ne']

theorem g1_V {V : ℝ} (hv : 0 < V) (a : ℝ) : g1 a V V = 0 := by
  have hb : b V*V = π := div_mul_cancel₀ π hv.ne'
  simp [g1,W0,W1,hb,hv.ne']

theorem g1_zero (a V : ℝ) : g1 a V 0 = a := by simp [g1,W0,W1]

theorem g_continuous (a V : ℝ) : Continuous (g a V) := by unfold g W0; fun_prop
theorem g1_continuous (a V : ℝ) : Continuous (g1 a V) := by unfold g1 W0 W1; fun_prop
theorem g2_continuous (a V : ℝ) : Continuous (g2 a V) := by unfold g2 W0 W1 W2; fun_prop

theorem two_IBP (a V r : ℝ) (hv : 0 < V) (hr : r ≠ 0) :
    (2*∫ u in (0:ℝ)..V, g a V u*cos (r*u)) =
      -2/r^2*(a+∫ u in (0:ℝ)..V, g2 a V u*cos (r*u)) := by
  let S := fun u : ℝ => sin (r*u)
  let C := fun u : ℝ => cos (r*u)
  have hS : Continuous S := continuous_sin.comp (continuous_const.mul continuous_id)
  have hC : Continuous C := continuous_cos.comp (continuous_const.mul continuous_id)
  have hdS (u : ℝ) : HasDerivAt S (r*C u) u := by
    simpa only [S,C,mul_comm] using (scaleDeriv r u).sin
  have hdC (u : ℝ) : HasDerivAt C (-(r*S u)) u := by
    convert (scaleDeriv r u).cos using 1
    unfold S
    ring
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := V) (g_continuous a V).continuousOn hS.continuousOn
    (fun u _ => g_deriv hv a u) (fun u _ => hdS u)
    ((g1_continuous a V).intervalIntegrable _ _)
    ((continuous_const.mul hC).intervalIntegrable _ _)
  have hj := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := V) (g1_continuous a V).continuousOn hC.continuousOn
    (fun u _ => g1_deriv hv a u) (fun u _ => hdC u)
    ((g2_continuous a V).intervalIntegrable _ _)
    ((continuous_const.mul hS).neg.intervalIntegrable _ _)
  have e₁ (u : ℝ) : g a V u*(r*C u) = r*(g a V u*C u) := by ring
  have e₂ (u : ℝ) : g1 a V u* -(r*S u) = -r*(g1 a V u*S u) := by ring
  simp_rw [e₁,intervalIntegral.integral_const_mul,g_V hv a] at hi
  simp_rw [e₂,intervalIntegral.integral_const_mul,g1_V hv a,g1_zero] at hj
  have hs0 : S 0 = 0 := by simp [S]
  have hc0 : C 0 = 1 := by simp [C]
  rw [hs0,mul_zero,zero_mul,sub_zero,zero_sub] at hi
  rw [hc0,mul_one,zero_mul,zero_sub] at hj
  change 2*(∫ u in (0:ℝ)..V, g a V u*C u) =
    -2/r^2*(a+∫ u in (0:ℝ)..V, g2 a V u*C u)
  have hh : r^2*(∫ u in (0:ℝ)..V, g a V u*C u) =
      -(a+∫ u in (0:ℝ)..V, g2 a V u*C u) := by
    linear_combination r*hi+hj
  field_simp
  nlinarith only [hh]

#print axioms g1_deriv
#print axioms two_IBP
end
end GBLinnikWeilActualDecay
