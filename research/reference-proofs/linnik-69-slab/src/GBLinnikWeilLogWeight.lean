import GBLinnikWeilUpperTail

namespace GBLinnikWeilLogWeight

noncomputable def weight (b c logY t : ℝ) : ℝ :=
  1/2 + max 0 (b+Real.log (t^2+c)/2)/logY

theorem logSq_step {T u c : ℝ} (hT : 0 < T) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    Real.log ((T+u)^2+c)/2 ≤ Real.log (T^2+c)/2+u/T := by
  let r := (T+u)/T
  have hr : 1 ≤ r := (one_le_div hT).2 (by linarith)
  have hr₀ : 0<r := by linarith
  have hT' : 0 < T+u := by linarith
  have hP : 0 < (T+u)^2+c := add_pos_of_pos_of_nonneg (sq_pos_of_pos hT') hc
  have hQ : 0 < T^2+c := add_pos_of_pos_of_nonneg (sq_pos_of_pos hT) hc
  have h1 : c ≤ r^2*c := by
    have hu := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hr 2)
    simpa using mul_le_mul_of_nonneg_right hu hc
  have h2 : r^2*T^2 = (T+u)^2 := by dsimp [r]; field_simp
  have h3 : (T+u)^2+c ≤ r^2*(T^2+c) := by rw [mul_add,h2]; linarith
  have h := Real.log_le_log hP h3
  rw [Real.log_mul (by positivity) hQ.ne',Real.log_pow] at h
  have hL : Real.log r ≤ u/T := by
    have hh := Real.log_le_sub_one_of_pos hr₀
    have he : r-1 = u/T := by dsimp [r]; field_simp; ring
    exact hh.trans_eq he
  norm_num at h
  linarith only [h,hL]

theorem weight_step {b c logY T u : ℝ} (hY : 0<logY) (hT : 0<T) (hu : 0≤u) (hc : 0≤c) :
    weight b c logY (T+u) ≤ weight b c logY T + u/(T*logY) := by
  have hp : 0 ≤ u/T := by positivity
  have h := logSq_step hT hu hc
  have hm : max 0 (b+Real.log ((T+u)^2+c)/2) ≤
      max 0 (b+Real.log (T^2+c)/2)+u/T := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) hp
    · have h' := le_max_right (0:ℝ) (b+Real.log (T^2+c)/2)
      linarith only [h,h']
  have hd := div_le_div_of_nonneg_right hm hY.le
  rw [add_div] at hd
  have hD : u/T/logY = u/(T*logY) := by rw [div_div]
  rw [hD] at hd
  unfold weight
  linarith only [hd]

theorem weight_nonneg (b c t : ℝ) {logY : ℝ} (hY : 0<logY) :
    0 ≤ weight b c logY t := by
  unfold weight
  exact add_nonneg (by norm_num) (div_nonneg (le_max_left _ _) hY.le)

#print axioms weight_step
end GBLinnikWeilLogWeight
