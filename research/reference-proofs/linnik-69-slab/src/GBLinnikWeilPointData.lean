import GBLinnikWeilIntegralWeights

open Set
namespace GBLinnikWeilPointData
open GBLinnikWeilJointShape GBLinnikWeilEndpoint GBLinnikWeilExponentialTail
open GBLinnikWeilJointIntervals GBLinnikWeilBracketEnclosure
open GBLinnikWeilOptimizer GBLinnikWeilAtanCertificate

theorem exp_upper_wide {x h : ℚ} (hx : x ≤ 32)
    (hcheck : (GBLinnikWeilFastExp.bounds (max (-32) x)).2 ≤ h) :
    Real.exp (x:ℝ) ≤ (h:ℝ) := by
  have hm : |max (-32) x| ≤ 32 := abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) hx⟩
  have hm' : (x:ℝ) ≤ ((max (-32) x:ℚ):ℝ) := by exact_mod_cast le_max_right (-32:ℚ) x
  exact (Real.exp_le_exp.mpr hm').trans ((GBLinnikWeilFastExp.bounds_spec hm).2.trans
    ((Rat.cast_le (K:=ℝ)).mpr hcheck))

theorem exp_lower_wide {x l : ℚ} (hx : x ≤ 32)
    (hcheck : l ≤ (if x < -32 then 0 else (GBLinnikWeilFastExp.bounds x).1)) :
    (l:ℝ) ≤ Real.exp (x:ℝ) := by
  split at hcheck
  · exact ((Rat.cast_le (K:=ℝ)).mpr (show l ≤ 0 from hcheck)).trans (Real.exp_nonneg _)
  · rename_i h
    have hm : |x| ≤ 32 := abs_le.mpr ⟨le_of_not_gt h,hx⟩
    exact ((Rat.cast_le (K:=ℝ)).mpr hcheck).trans (GBLinnikWeilFastExp.bounds_spec hm).1

structure PointUpper where
  a : ℚ
  b : ℚ
  aLo : ℚ
  aHi : ℚ
  ePlus : ℚ
  eMinus : ℚ
  r : ℚ
  shape : ℚ
  den : ℚ
  output : ℚ

namespace PointUpper
def xp (T : ℚ) (p : PointUpper) : ℚ := -(piLo/2-p.aHi)*T
def xm (T : ℚ) (p : PointUpper) : ℚ := -(piLo/2+p.aLo)*T
def xd (T : ℚ) : ℚ := -2*piHi*T
def upper (x : ℚ) : ℚ := (GBLinnikWeilFastExp.bounds (max (-32) x)).2
def lower (x : ℚ) : ℚ := if x < -32 then 0 else (GBLinnikWeilFastExp.bounds x).1

def checks (T : ℚ) (p : PointUpper) : Prop :=
  0 ≤ T ∧ 0 ≤ p.a ∧ p.a ≤ p.b ∧
  p.aLo ≤ (GBLinnikWeilAtanCertificate.bounds piLo piHi 12 p.b).1 ∧
  (GBLinnikWeilAtanCertificate.bounds piLo piHi 12 p.b).2 ≤ p.aHi ∧
  p.xp T ≤ 32 ∧ p.xm T ≤ 32 ∧ xd T ≤ 32 ∧
  upper (p.xp T) ≤ p.ePlus ∧ upper (p.xm T) ≤ p.eMinus ∧
  p.r ≤ lower (xd T) ∧ 0 ≤ p.shape ∧ 1 ≤ p.shape^4*(1+p.a^2) ∧
  0 < p.den ∧ p.den^2 ≤ 1+p.r ∧ p.shape*(p.ePlus+p.eMinus)/p.den ≤ p.output

instance (T : ℚ) (p : PointUpper) : Decidable (checks T p) := by unfold checks; infer_instance

theorem join {T : ℚ} {p : PointUpper} (h : checks T p) {v : ℝ}
    (hv : v ∈ Icc (p.a:ℝ) (p.b:ℝ)) : joint (T:ℝ) v ≤ (p.output:ℝ) := by
  obtain ⟨hT,ha,hab,hal,hah,hxp,hxm,hxd,hep,hem,hr,hs,h4,hd,h2,ho⟩ := h
  have hπL : (piLo:ℝ) ≤ Real.pi := by simpa [piLo] using Real.pi_gt_d20.le
  have hπH : Real.pi ≤ (piHi:ℝ) := by simpa [piHi] using Real.pi_lt_d20.le
  have hta : 0 ≤ (T:ℝ) := by exact_mod_cast hT
  have hau : 0 ≤ (p.a:ℝ) := by exact_mod_cast ha
  have ang := grid_point_bound (ha.trans hab) 12 hal hah
  have hEP := exp_upper_wide hxp hep
  have hEM := exp_upper_wide hxm hem
  have hED := exp_lower_wide hxd hr
  have hn := numerator_enclosure hta ang.1 ang.2 hπL
    (by exact_mod_cast (by simpa [xp] using hEP :
      Real.exp ((-(piLo/2-p.aHi)*T:ℚ):ℝ) ≤ (p.ePlus:ℝ)))
    (by exact_mod_cast (by simpa [xm] using hEM :
      Real.exp ((-(piLo/2+p.aLo)*T:ℚ):ℝ) ≤ (p.eMinus:ℝ)))
  have D : 0 < (p.den:ℝ) := by exact_mod_cast hd
  have hd' := denominator_enclosure (D:=(p.den:ℝ)) hta hπH
    (by exact_mod_cast (by simpa [xd] using hED :
      (p.r:ℝ) ≤ Real.exp ((-2*piHi*T:ℚ):ℝ))) D.le (by exact_mod_cast h2)
  have hj := joint_cell (A:=(p.shape:ℝ)) hta hau hv (by exact_mod_cast hs)
    (by exact_mod_cast h4) hn D hd'
  exact hj.trans (by exact_mod_cast ho)

theorem bound {T : ℚ} {p : PointUpper} {U : ℝ} (h : checks T p)
    (hx : ∃ v ∈ Icc (p.a:ℝ) (p.b:ℝ), maxJoint U (T:ℝ) = joint (T:ℝ) v) :
    maxJoint U (T:ℝ) ≤ (p.output:ℝ) := by
  obtain ⟨v,hv,he⟩ := hx
  rw [he]
  exact join h hv
end PointUpper

#print axioms PointUpper.bound
end GBLinnikWeilPointData
