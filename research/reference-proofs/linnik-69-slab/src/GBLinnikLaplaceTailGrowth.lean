import GBLinnikLaplaceTail

namespace GBLinnikLaplaceTail

/-- Elementary analytic inequality bounding the log-weighted convolution tail. -/
theorem sqrt_log_le (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1+x) * (1+Real.log (1+x)/6) ≤
      1+(5/3)*x^(1/2:ℝ)+(2/3)*x^(3/4:ℝ) := by
  let y := Real.sqrt x
  let z := Real.sqrt y
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hy2 : y^2 = x := Real.sq_sqrt hx
  have hz2 : z^2 = y := Real.sq_sqrt hy
  have hz4 : z^4 = x := by rw [show (4:ℕ)=2*2 by decide, pow_mul, hz2, hy2]
  have hc : Real.sqrt (1+x) ≤ 1+y := by
    have hs := Real.sq_sqrt (show 0 ≤ 1+x by positivity)
    nlinarith [Real.sqrt_nonneg (1+x)]
  have l0 (t : ℝ) (ht : 0 ≤ t) : Real.log (1+t) ≤ t := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+t by positivity)
    linarith
  have lh : Real.log (1+x) ≤ 4*y := by
    refine (Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (show 0 < (1+y)^2 by positivity)) ?_).trans ?_
    · rw [← hy2]
      nlinarith only [hy]
    · rw [Real.log_pow]
      norm_num
      have := l0 y hy
      nlinarith
  have lq : Real.log (1+x) ≤ 4*z := by
    refine (Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (show 0 < (1+z)^4 by positivity)) ?_).trans ?_
    · rw [← hz4]
      have h2 : 0 ≤ z^2 := sq_nonneg _
      have h3 : 0 ≤ z^3 := pow_nonneg hz _
      nlinarith only [hz,h2,h3]
    · rw [Real.log_pow]
      norm_num
      have := l0 z hz
      nlinarith
  have hlog : 0 ≤ Real.log (1+x) := Real.log_nonneg (by linarith)
  have h1 : y = x^(1/2:ℝ) := by unfold y; exact Real.sqrt_eq_rpow x
  have h2 : z = x^(1/4:ℝ) := by
    unfold z
    rw [Real.sqrt_eq_rpow, h1, ← Real.rpow_mul hx]
    norm_num
  have h3 : y*z = x^(3/4:ℝ) := by
    rw [h1,h2, ← Real.rpow_add' hx (by norm_num)]
    norm_num
  rw [← h1, ← h3]
  calc
    _ ≤ (1+y)*(1+Real.log (1+x)/6) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 1+y+(Real.log (1+x)+y*Real.log (1+x))/6 := by ring
    _ ≤ _ := by
      have hmul := mul_le_mul_of_nonneg_left lq hy
      linarith only [lh,hmul]

#print axioms sqrt_log_le

end GBLinnikLaplaceTail
