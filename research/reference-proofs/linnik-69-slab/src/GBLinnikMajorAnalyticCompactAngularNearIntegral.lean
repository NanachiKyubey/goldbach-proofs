import GBLinnikMajorAnalyticCompactAngularTailZones

open MeasureTheory Set
namespace GBLinnikMajorAnalyticCompactGeometryPull
noncomputable section
set_option maxHeartbeats 800000

def kern2 (x : ℝ) : ℝ := 1/(x^2*(x+1)^2)
def anti2 (x : ℝ) : ℝ := -1/x-1/(x+1)+2*(Real.log (x+1)-Real.log x)

lemma anti2_deriv {x : ℝ} (hx : 0<x) : HasDerivAt anti2 (kern2 x) x := by
  have h1 : x≠0 := hx.ne'
  have h2 : x+1≠0 := by positivity
  have hX := hasDerivAt_id x
  have hY := hX.add_const 1
  have hA := (hasDerivAt_const x (-1:ℝ)).div hX h1
  have hB := (hasDerivAt_const x (1:ℝ)).div hY h2
  have hC := (Real.hasDerivAt_log h2).comp x hY
  have hD := Real.hasDerivAt_log h1
  have h := (hA.sub hB).add ((hC.sub hD).const_mul (2:ℝ))
  convert h using 1
  · rfl
  · unfold kern2
    simp only [id_eq,zero_mul,zero_sub,neg_neg,mul_one,one_mul]
    field_simp [h1,h2]
    <;> ring

theorem integral_kern2 : (∫ x in (1:ℝ)..2,kern2 x)= 2/3-2*Real.log (4/3) := by
  have hI : IntervalIntegrable kern2 volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    unfold kern2
    apply continuousOn_const.div ((continuousOn_id.pow 2).mul ((continuousOn_id.add continuousOn_const).pow 2))
    intro x hx
    have hh : 1≤x := (by simpa only [uIcc_of_le (by norm_num : (1:ℝ)≤2)] using hx : x∈Icc (1:ℝ) 2).1
    have hx0 : 0<x := by linarith
    change x^2*(x+1)^2≠0
    positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=anti2) (f':=kern2)
    (fun x hx => anti2_deriv (by
      have hh : 1≤x := (by simpa only [uIcc_of_le (by norm_num : (1:ℝ)≤2)] using hx : x∈Icc (1:ℝ) 2).1
      linarith)) hI
  rw [h]
  unfold anti2
  norm_num
  have he : Real.log (4/3:ℝ) = 2*Real.log 2-Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  linarith

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.integral_kern2
