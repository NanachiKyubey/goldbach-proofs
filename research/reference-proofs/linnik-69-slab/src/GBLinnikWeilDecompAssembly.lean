import GBLinnikWeilRightDecomp
import GBLinnikWeilPrincipalPole
import GBLinnikWeilWeightedRow
import GBLinnikMajorAnalyticHadamardBridge
import GBLinnikRowConstant

open Complex Filter MeasureTheory
open scoped FourierTransform Convolution Topology
namespace GBLinnikWeilDecompAssembly
open GBLinnikWeilRightDecomp
open GBLinnikWeilPrimeBridge
open GBLinnikWeilPrincipalPole
open GBLinnikWeilDigammaPair GBLinnikWeilDigammaActual
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow
open GBLinnikMajorAnalyticHadamardBridge
open GBLinnikMajorAnalyticHadamardInputs
open GBLinnikWeilWeightedRow
open Classical
noncomputable section

def parity {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ := if χ.Even then 0 else 1

lemma re_logDeriv_point {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (σ t : ℝ) (hσ : 1 < σ) :
    (logDeriv (completion χ) (point σ t)).re =
        Real.log ((q:ℝ)/Real.pi)/2 + (digamma (z (σ+parity χ) t)).re/2 +
          (logDeriv χ.LFunction (point σ t)).re := by
  have hs : 1 < (point σ t).re := by simpa [point] using hσ
  rw [log_deriv_normalized_right χ hχ hs,
    logDeriv_gammaFactor_eq_digamma (GBLinnikWeilRightDecomp.gamma_nonzero χ (by linarith))]
  have hp : (if χ.Even then (0:ℂ) else 1) = (parity χ : ℂ) := by
    unfold parity; split_ifs <;> simp
  rw [hp]
  have hz : (point σ t + (parity χ:ℂ))/2 = z (σ+parity χ) t := by
    unfold point z
    push_cast
    ring
  rw [hz]
  rw [← Complex.natCast_log, ← Complex.ofReal_log (by positivity : 0 ≤ Real.pi)]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.div_ofNat_re]
  rw [Real.log_div (by exact_mod_cast (NeZero.ne q)) Real.pi_ne_zero]
  ring

theorem actual_zero_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (τ : ℝ)
    (W : ℝ → ℂ) (hW : Integrable (fun u => (Real.exp (2*|u|):ℂ)*W u))
    (hJ : AEStronglyMeasurable (kernel 2 τ W))
    (hprod : Integrable (fun t => ‖kernel 2 τ W t‖ *
      ((logDeriv (completion χ) (point (5/2) t)).re/Real.pi))) :
    (∑' r : zeros χ,
        (analyticOrderNatAt χ.LFunction r.val : ℂ) * 𝓕 W ((r.val.im-τ)/(2*Real.pi))) =
      ∫ t, kernel 2 τ W t * ↑((logDeriv (completion χ) (point (5/2) t)).re/Real.pi) := by
  let _ : Countable (zeros χ) := GBLinnikMajorAnalyticHadamardInputs.zeros_countable χ hχ hp hGRH
  have hEq (t : ℝ) := actual_dirichlet_poisson_row χ hχ hp hGRH
    (σ := (5/2:ℝ)) (by norm_num) t
  have hS (t : ℝ) : HasSum (fun r : zeros χ =>
      rowTerm 2 r.val.im (analyticOrderNatAt χ.LFunction r.val : ℝ) t)
      ((logDeriv (completion χ) (point (5/2) t)).re/Real.pi) := by
    simpa only [rowTerm, show (5/2:ℝ)-1/2=2 by norm_num] using hEq t
  simpa using weighted_row_integrable 2 τ (by norm_num) W hW
    (fun r : zeros χ => r.val.im)
    (fun r : zeros χ => (analyticOrderNatAt χ.LFunction r.val : ℝ))
    (fun _ => by positivity) _ hS hJ hprod

theorem completion_row_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) :
    2*(logDeriv (completion χ) (point (5/2) t)).re ≤
      Real.log ((q:ℝ)*(|t|+4))+1 := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : 0 ≤ parity χ ∧ parity χ ≤ 1 := by unfold parity; split_ifs <;> norm_num
  let x : ℝ := (5/2+parity χ)/2
  have hx : 1 ≤ x := by unfold x; linarith [hp.1]
  have hx' : x ≤ 7/4 := by unfold x; linarith [hp.2]
  let D := (digamma (z (5/2+parity χ) t)).re
  have hD : D ≤ Real.log (x^2+(t/2)^2)/2+1 := by
    have hr : (z (5/2+parity χ) t).re = x := z_re _ _
    have hi : (z (5/2+parity χ) t).im = t/2 := by simp [z]
    have hlim := GBLinnikWeilDigammaEuler.tendsto_euler_digamma
      (z := z (5/2+parity χ) t) (by rw [hr]; linarith)
    have h := GBLinnikDigammaUpper.digamma_re_le_from_euler (by rw [hr]; exact hx) hlim
    simpa [D, hr, hi] using h
  let L := logDeriv χ.LFunction (point (5/2) t)
  have hL : L.re ≤ 3/4 := by
    have h := GBLinnikWeilEulerBound.norm_right_le χ t
    rw [neg_div, norm_neg] at h
    apply (Complex.re_le_norm L).trans
    exact h
  have hb := GBLinnikRowConstant.row_offset hq (by linarith : 0 ≤ x) hx' hD hL
    (show 0 < x^2+(t/2)^2 by
      have hx0 : 0 < x := by linarith
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hx0) (sq_nonneg _))
  rw [re_logDeriv_point χ hχ _ _ (by norm_num),
    Real.log_div hq.ne' Real.pi_ne_zero]
  linarith only [hb]

#print axioms completion_row_upper
#print axioms re_logDeriv_point
#print axioms actual_zero_pair
end
end GBLinnikWeilDecompAssembly
