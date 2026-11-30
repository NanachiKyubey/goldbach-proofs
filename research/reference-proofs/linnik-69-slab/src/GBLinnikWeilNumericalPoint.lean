import GBLinnikWeilBracketEnclosure
import GBLinnikWeilOptimizerReplay
import GBLinnikWeilFastExp

open Set
namespace GBLinnikWeilNumericalPoint
open GBLinnikWeilJointShape GBLinnikWeilEndpoint GBLinnikWeilExponentialTail
open GBLinnikWeilJointIntervals GBLinnikWeilBracketEnclosure
open GBLinnikWeilOptimizerReplay GBLinnikWeilAtanCertificate

theorem fast_checked {x lo hi : ℚ} (hx : |x| ≤ 32)
    (hl : lo ≤ (GBLinnikWeilFastExp.bounds x).1)
    (hh : (GBLinnikWeilFastExp.bounds x).2 ≤ hi) :
    (lo:ℝ) ≤ Real.exp (x:ℝ) ∧ Real.exp (x:ℝ) ≤ (hi:ℝ) := by
  have h := GBLinnikWeilFastExp.bounds_spec hx
  exact ⟨((Rat.cast_le (K:=ℝ)).mpr hl).trans h.1,
    h.2.trans ((Rat.cast_le (K:=ℝ)).mpr hh)⟩

theorem actual_sample {U : ℝ} (hU : (right:ℝ) ≤ U) :
    (0.463666:ℝ) ≤ maxJoint U (T0:ℝ) ∧ maxJoint U (T0:ℝ) ≤ (0.463670:ℝ) := by
  have pL : (piLo:ℝ) ≤ Real.pi := by simpa [piLo] using Real.pi_gt_d20.le
  have pH : Real.pi ≤ (piHi:ℝ) := by simpa [piHi] using Real.pi_lt_d20.le
  have ht : 0 ≤ (T0:ℝ) := by norm_num [T0]
  have ha₀ : 0 ≤ (left:ℝ) := by norm_num [left]
  have hright := grid_point_bound (x:=right) (l:=1.00503164480) (h:=1.00503164482)
    (by norm_num [right]) 12 (by decide +kernel) (by decide +kernel)
  have hleft := grid_point_bound (x:=left) (l:=1.00502877117) (h:=1.00502877118)
    (by norm_num [left]) 12 (by decide +kernel) (by decide +kernel)
  have q1 := fast_checked (x:= -(piLo/2-1.00503164482)*T0) (lo:=0) (hi:=0.5615357)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have q2 := fast_checked (x:= -(piLo/2+1.00503164480)*T0) (lo:=0) (hi:=0.0722702)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have q3 := fast_checked (x:= -(piHi/2-1.00502877117)*T0) (lo:=0.5615340) (hi:=1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have q4 := fast_checked (x:= -(piHi/2+1.00502877118)*T0) (lo:=0.0722703) (hi:=1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have q5 := fast_checked (x:= -2*piHi*T0) (lo:=0.0016469) (hi:=1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have q6 := fast_checked (x:= -2*piLo*T0) (lo:=0) (hi:=0.00164693)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hnum := numerator_enclosure ht hright.1 hright.2 pL
    (by exact_mod_cast q1.2) (by exact_mod_cast q2.2)
  have hlow := numerator_lower ht hleft.1 hleft.2 pH
    (by exact_mod_cast q3.1) (by exact_mod_cast q4.1)
  have hden := denominator_enclosure (D:=1.0008230) ht pH
    (by exact_mod_cast q5.1 : (0.0016469:ℝ) ≤ Real.exp (-2*(piHi:ℝ)*(T0:ℝ)))
    (by norm_num) (by norm_num)
  have hden' := denominator_upper (D:=1.0008232) ht pL
    (by exact_mod_cast q6.2 : Real.exp (-2*(piLo:ℝ)*(T0:ℝ)) ≤ (0.00164693:ℝ))
    (by norm_num) (by norm_num)
  constructor
  · have h := joint_lower_point (A:=0.7321638) ha₀
      ((by norm_num [left,right] : (left:ℝ) ≤ (right:ℝ)).trans hU)
      (by norm_num) (by norm_num [left])
      (show (0.5615340:ℝ)+0.0722703 ≤ _ from hlow) (by norm_num) hden'
    exact le_trans (by norm_num) h
  · obtain ⟨u,hu,he⟩ := actual_grid_point hU
    rw [he]
    have h := joint_cell (A:=0.7321639) ht ha₀ hu (by norm_num) (by norm_num [left])
      (show _ ≤ (0.5615357:ℝ)+0.0722702 from hnum) (by norm_num) hden
    exact le_trans h (by norm_num)

#print axioms actual_sample
end GBLinnikWeilNumericalPoint
