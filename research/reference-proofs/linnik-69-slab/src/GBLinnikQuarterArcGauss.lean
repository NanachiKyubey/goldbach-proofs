import GBLinnikQuarterArcAveraged
import GBLinnikMinorGaussNorm

open Real Finset
namespace GBLinnikQuarterArcAveraged
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactGauss
open scoped BigOperators

/-- Exact additive phase and original weighted normalization on the
quarter contour, using the independently verified Gauss row bound. -/
theorem actual_averaged_vertical (hGRH : rightNonvanishing) {N q : ℕ} [NeZero q]
    (hN : (2^13-2)*2^61+4*10^18<N)
    (hq : (q:ℝ) ≤ cD*√(Yof N)) {w : ℝ} (hw : |w| ≤ Umax q (Yof N))
    (a : ℕ) :
    ‖(∑ ψ : DirichletCharacter ℂ q, gauss (phase q a) ψ*residual ψ (Yof N) w)/(q.totient:ℂ)‖ ≤
      (1/20000:ℝ)*((Yof N)^(3/4:ℝ)*Real.log (Yof N)) := by
  let A : AddChar (ZMod q) ℂ := (ZMod.stdAddChar).mulShift (a:ZMod q)
  have ha (u : ZMod q) : phase q a u = A u := by
    rw [GBLinnikMajorAnalyticCompactParseval.packet_phase]
    rfl
  apply averaged_vertical hGRH hN hq hw
  simp_rw [show phase q a = fun u => A u from funext ha,
    ← GBLinnikMinorGaussNorm.gaussSum_inv_eq_unit]
  have he := Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q)) (fun χ => ‖gaussSum χ A‖)
  change (∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ⁻¹ A‖) = _ at he
  exact le_of_eq_of_le he (GBLinnikMinorGaussNorm.sum_norm A)

/-- Actual Dirichlet arc half-width in the coordinate w = 2πY β. -/
theorem physical_arc_window {Y β : ℝ} (hY : 0<Y) {q : ℕ} [NeZero q]
    (hβ : |β| ≤ 1/((q:ℝ)*cD*√Y)) :
    |2*π*Y*β| ≤ Umax q Y := by
  have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hs : 0<√Y := Real.sqrt_pos.2 hY
  have hc : 0<cD := by norm_num [cD]
  rw [abs_mul, abs_of_pos (by positivity : 0<2*π*Y)]
  apply (mul_le_mul_of_nonneg_left hβ (by positivity)).trans
  unfold Umax
  apply le_of_eq
  field_simp [hq.ne',hs.ne',hc.ne']
  simpa only [pow_two] using (Real.sq_sqrt hY.le).symm

#print axioms physical_arc_window
#print axioms actual_averaged_vertical
end GBLinnikQuarterArcAveraged
