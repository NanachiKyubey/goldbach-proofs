import GBLinnikMajorAnalyticWindowPacket

namespace GBLinnikMajorAnalyticAmplitudeDecay
open GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticLogAngle
  GBLinnikMajorAnalyticCriticalGamma

theorem cos_theta {v : ℝ} (hv : 0 ≤ v) : Real.cos (theta v) = Real.exp (-v) := by
  unfold theta
  rw [Real.cos_arctan, Real.sq_sqrt (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))),
    show 1 + (Real.exp (2*v)-1) = Real.exp (2*v) by ring, two_mul, Real.exp_add, ← sq,
     Real.sqrt_sq (Real.exp_pos _).le, Real.exp_neg, one_div]

theorem tail_angle {v : ℝ} (hv : 0 ≤ v) : Real.exp (-v) ≤ Real.pi/2-theta v := by
  have hlt := Real.arctan_lt_pi_div_two (Real.sqrt (Real.exp (2*v)-1))
  have hθ : 0 ≤ Real.pi/2-theta v := by unfold theta; linarith
  rw [← cos_theta hv, ← Real.sin_pi_div_two_sub]
  exact Real.sin_le hθ

theorem cosh_exp_abs (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  rw [← Real.cosh_abs,Real.cosh_eq]
  linarith [Real.exp_pos (-|x|)]

theorem amp_sq_decay {v ε : ℝ} (hv : 0 ≤ v) (hε : |ε| ≤ 1) (γ : ℝ) :
    ‖amp ε γ v‖^2 ≤ 2*Real.pi * Real.exp (-2*|γ| *Real.exp (-v)) := by
  have hθ : 0 ≤ theta v := by unfold theta; exact Real.arctan_nonneg.mpr (Real.sqrt_nonneg _)
  have hc : 0 < Real.cosh (Real.pi*γ) := Real.cosh_pos _
  have hb (x : ℝ) : (Real.exp x)^2 = Real.exp (2*x) := by rw [two_mul,Real.exp_add,pow_two]
  have hden : Real.exp (Real.pi*|γ|)/2 ≤ Real.cosh (Real.pi*γ) := by
    simpa only [abs_mul, abs_of_pos Real.pi_pos] using cosh_exp_abs (Real.pi*γ)
  have hE : ε*γ*theta v ≤ |γ| *theta v := by
    apply mul_le_mul_of_nonneg_right _ hθ
    calc
      ε*γ ≤ |ε*γ| := le_abs_self _
      _ = |ε| *|γ| := abs_mul _ _
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hε (abs_nonneg γ)
  have hD : 2*(ε*γ*theta v) - Real.pi*|γ| ≤ -2*|γ| *Real.exp (-v) := by
    have h := mul_le_mul_of_nonneg_left (tail_angle hv) (show 0 ≤ 2*|γ| by positivity)
    nlinarith only [hE,h]
  unfold amp
  rw [norm_mul,mul_pow,gamma_norm_sq,Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),hb]
  calc
    _ ≤ (Real.pi/(Real.exp (Real.pi*|γ|)/2))*Real.exp (2*(ε*γ*theta v)) := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left Real.pi_pos.le
        (by positivity) hden) (le_of_lt (Real.exp_pos _))
    _ = 2*Real.pi*Real.exp (2*(ε*γ*theta v)-Real.pi*|γ|) := by
      rw [Real.exp_sub]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD) (by positivity)

theorem ampD_sq_decay {v ε : ℝ} (hv : 1 ≤ v) (hε : |ε| ≤ 1) (γ : ℝ) :
    ‖ampD ε γ v‖^2 ≤
      (2*Real.pi * Real.exp (-2*|γ| *Real.exp (-v))) *
        ((269/250:ℝ)*Real.exp (-v)*|γ|)^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (amp_diff_bound hε hv) 2).trans
    (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (amp_sq_decay (by linarith) hε γ) (sq_nonneg _))

end GBLinnikMajorAnalyticAmplitudeDecay
#print axioms GBLinnikMajorAnalyticAmplitudeDecay.ampD_sq_decay
