import GBLinnikWeilSmallMass
import GBLinnikWeilSmallRowSum
import GBLinnikWeilSmallShift
import GBLinnikMajorAnalyticPrincipalBudget
import GBLinnikSmallScalar

open MeasureTheory
namespace GBLinnikWeilSmallShift
open Real GBLinnikSmallScalar GBLinnikWeilActualArchimedean
open GBLinnikMajorAnalyticXiCore GBLinnikMajorAnalyticXiRow GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive XiZeros
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
noncomputable section

def Rnon (Y U L t : ℝ) : ℝ := Real.log Y/(2*π)*(1/2+(5.7+|t|/U)/L)
def Rprin (U t : ℝ) : ℝ := (Real.log (U+4)+47/15+|t|/U)/(2*π)

theorem nonprincipal_finite_simple {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (u U Y L t : ℝ) (hu : 0 < u) (hu' : u ≤ 1/250)
    (hU : U = 2*π/(u*cD^2)) (hY : 1 < Y) (hL : 50 ≤ L)
    (hYY : L ≤ Real.log Y) (hQY : (q:ℝ) ≤ u*cD*Real.sqrt Y)
    (Z : Finset (zeros χ)) :
    (∑ r ∈ Z, (analyticOrderNatAt χ.LFunction r.val:ℝ)*η (9/2) 0 (r.val.im-t)) ≤
      Rnon Y U L t := by
  have hc : 0 < cD := by unfold cD; positivity
  have hL' : 0 < L := by linarith
  have hh := nonprincipal_ps_row χ hχ hp hGRH u cD Y L t hu hc hY hL' hYY hQY Z
  have hS : (π/(9/2))^2+9/4 ≤ (4:ℝ) := by
    have h := pow_le_pow_left₀ Real.pi_pos.le (show π ≤ 4 from Real.pi_lt_four.le) 2
    norm_num
    nlinarith only [h]
  have hs₀ : 0 ≤ (π/(9/2))^2+(9/4:ℝ) := by positivity
  have hU' : 290 ≤ U := small_fraction_U hu hu' hU
  have hweight := weight_nonprincipal (p := 5.69300021) (T := |t|) hU' hu hU hL (by norm_num)
    hs₀ hS (abs_nonneg t)
  have he : scriptRhs u cD (9/2) 5.69300021 L t =
      1/2+max 0 (Real.log (u*cD/(2*π))+5.69300021+
        (Real.log (|t|^2+((π/(9/2))^2+9/4)))/2)/L := by
    unfold scriptRhs
    rw [Real.log_div (mul_ne_zero hu.ne' hc.ne') (show 2*π≠0 by positivity),sq_abs]
    congr 2
    have hi : t^2+(π/(9/2))^2+9/4=t^2+((π/(9/2))^2+9/4) := by ring
    rw [hi]
    congr 1 <;> ring
  rw [← he] at hweight
  exact hh.trans (mul_le_mul_of_nonneg_left hweight
    (div_nonneg (hL'.le.trans hYY) (by positivity)))

private theorem log_row_upper (t U : ℝ) (hU : 0 < U) :
    Real.log (|t|+4) ≤ Real.log (U+4)+|t|/U := by
  have ht : 0 < |t|+4 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos ht (by positivity : 0 < U+4))
  rw [Real.log_div ht.ne' (by positivity : U+4≠0)] at h
  have hl : (|t|+4)/(U+4)-1 ≤ |t|/U := by
    have h' := div_le_div_of_nonneg_left (abs_nonneg t) hU (by linarith : U ≤ U+4)
    have hs : (|t|+4)/(U+4)-1 ≤ |t|/(U+4) := by
      have h4 : 4/(U+4) ≤ (1:ℝ) := (div_le_one (by positivity : 0 < U+4)).2 (by linarith)
      rw [add_div]
      linarith only [h4]
    exact hs.trans h'
  linarith only [h,hl]

theorem principal_finite_simple (hGRH : rightNonvanishing) (t U : ℝ) (hU : 0 < U)
    (Z : Finset NontrivialZero) :
    (∑ r ∈ Z, (analyticOrderNatAt riemannZeta r.val:ℝ)*principalρ (r.val.im-t)) ≤
      Rprin U t := by
  have h := xi_poisson_row hGRH (σ := (5/2:ℝ)) (by norm_num) t
  have he (r : NontrivialZero) :
      (analyticOrderNatAt riemannZeta r.val:ℝ)*((5/2-1/2)/(π*((5/2-1/2)^2+(t-r.val.im)^2))) =
      (analyticOrderNatAt riemannZeta r.val:ℝ)*principalρ (r.val.im-t) := by
    unfold principalρ
    rw [show r.val.im-t=-(t-r.val.im) by ring,neg_sq]
    norm_num
  simp_rw [he] at h
  have hb := h.summable.sum_le_tsum Z (fun r _ =>
    mul_nonneg (by positivity) (principalρ_nonneg _))
  rw [h.tsum_eq] at hb
  have hr := xi_row_budget t
  have hl := log_row_upper t U hU
  have hp := pi_pos
  have hbound : (logDeriv riemannXi (point (5/2) t)).re/π ≤ Rprin U t := by
    unfold Rprin
    rw [div_le_div_iff₀ hp (by positivity : 0 < 2*π)]
    unfold GBLinnikMajorAnalyticRowsRepeated.rowBudget at hr
    norm_num at hr
    have h₁ : 2*(logDeriv riemannXi (point (5/2) t)).re ≤
        Real.log (U+4)+47/15+|t|/U := by linarith only [hr,hl]
    have h₂ := mul_le_mul_of_nonneg_right h₁ hp.le
    nlinarith only [h₂]
  exact hb.trans hbound

#print axioms nonprincipal_finite_simple
#print axioms principal_finite_simple
end
end GBLinnikWeilSmallShift
