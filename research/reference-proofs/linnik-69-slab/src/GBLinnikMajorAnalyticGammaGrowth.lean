import GBLinnikMajorAnalyticDirichletStrip
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set Complex
namespace GBLinnikMajorAnalyticGammaGrowth

theorem gamma_upper_int (n : ℕ) (s : ℂ) (hs : 1 ≤ s.re) (hN : s.re ≤ (n:ℝ)+1) :
    ‖Complex.Gamma s‖ ≤ 1 + (n.factorial:ℝ) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (x : ℝ) := Real.exp (-x) * x ^ (s.re-1)
  let A (x : ℝ) := Real.exp (-x) * x ^ ((1:ℝ)-1)
  let B (x : ℝ) := Real.exp (-x) * x ^ (((n:ℝ)+1)-1)
  have hA : Integrable A μ := Real.GammaIntegral_convergent zero_lt_one
  have hB : Integrable B μ := Real.GammaIntegral_convergent (by positivity)
  have hBg : Integrable (fun x => A x + B x) μ := hA.add hB
  have hf : ∀ᵐ x ∂μ, x ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hG : ‖Complex.Gamma s‖ ≤ ∫ x, (A x+B x) ∂μ := by
    rw [Complex.Gamma_eq_integral (by linarith : 0 < s.re)]
    unfold Complex.GammaIntegral
    apply norm_integral_le_of_norm_le hBg
    filter_upwards [hf] with x hx
    have hx' : 0 < x := hx
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      norm_cpow_eq_rpow_re_of_pos hx',sub_re,one_re]
    by_cases h : 1 ≤ x
    · have hh := Real.rpow_le_rpow_of_exponent_le h (by linarith : s.re-1 ≤ ((n:ℝ)+1)-1)
      exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
        (le_add_of_nonneg_left (by unfold A; positivity))
    · have hh := Real.rpow_le_rpow_of_exponent_ge hx' (le_of_not_ge h)
        (by linarith : (1:ℝ)-1 ≤ s.re-1)
      exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right (by unfold B; positivity))
  refine hG.trans_eq ?_
  rw [integral_add hA hB]
  have ha : (∫ x, A x ∂μ) = Real.Gamma 1 := (Real.Gamma_eq_integral zero_lt_one).symm
  have hb : (∫ x, B x ∂μ) = Real.Gamma ((n:ℝ)+1) := (Real.Gamma_eq_integral (by positivity)).symm
  rw [ha,hb,Real.Gamma_one,Real.Gamma_nat_eq_factorial]

theorem gamma_upper_shape (s : ℂ) (hs : 1 ≤ s.re) {R : ℝ} (hR : s.re ≤ R+1)
    (hR₀ : 1 ≤ R) :
    ‖Complex.Gamma s‖ ≤ 2 * Real.exp ((R+1)*Real.log (R+1)) := by
  let n := ⌈R⌉₊
  have hnR : R ≤ (n:ℝ) := Nat.le_ceil R
  have hnR' : (n:ℝ) ≤ R+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R)).le
  have hn : 1 ≤ (n:ℝ) := hR₀.trans hnR
  have hnPos : 0 < (n:ℝ) := by linarith
  have hn' : (((n.factorial : ℕ) : ℝ)) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have hp : (n:ℝ)^n ≤ Real.exp ((R+1)*Real.log (R+1)) := by
    rw [← Real.rpow_natCast, mul_comm (R+1) (Real.log (R+1)), ← Real.rpow_def_of_pos (by positivity : 0 < R+1)]
    exact (Real.rpow_le_rpow (by positivity) hnR' (Nat.cast_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hnR')
  have hE : 1 ≤ Real.exp ((R+1)*Real.log (R+1)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  have h := gamma_upper_int n s hs (by linarith)
  linarith only [h,hn'.trans hp,hE]

end GBLinnikMajorAnalyticGammaGrowth
#print axioms GBLinnikMajorAnalyticGammaGrowth.gamma_upper_shape
