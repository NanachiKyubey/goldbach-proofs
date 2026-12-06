import Goldbach.DoubleSieve7PoissonDyad
import Goldbach.DoubleSieve7ModulusAnalyticSupport

namespace Goldbach.DS7

open scoped ContDiff

noncomputable section

/-- The fixed modulus bump with the squared relative Poisson prefactor. -/
def poissonModulusWeight (u : ℝ) : ℂ := (modulusBump u * (smoothReciprocal u) ^ 2 : ℝ)

theorem poissonModulusWeight_smooth : ContDiff ℝ ∞ poissonModulusWeight :=
  Complex.ofRealCLM.contDiff.comp (modulusBump_smooth.mul (smoothReciprocal_smooth.pow 2))

theorem poissonModulusWeight_support :
    Function.support poissonModulusWeight ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
  intro u hu
  apply modulusBump_support
  intro h
  exact hu (by simp [poissonModulusWeight, h])

theorem poissonModulusWeight_eq (u : ℝ) :
    poissonModulusWeight u = (modulusBump u / u ^ 2 : ℝ) := by
  by_cases h : modulusBump u = 0
  · simp [poissonModulusWeight, h]
  · have hu := modulusBump_support (show u ∈ Function.support modulusBump from h)
    rw [poissonModulusWeight, smoothReciprocal_eq hu, inv_pow, div_eq_mul_inv]

theorem norm_poissonModulusWeight_le (u : ℝ) : ‖poissonModulusWeight u‖ ≤ 4 := by
  rw [poissonModulusWeight_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
    exact div_nonneg (modulusBump_nonneg _) (sq_nonneg _))]
  by_cases hu : modulusBump u = 0
  · simp [hu]
  · have hl := (modulusBump_support (show u ∈ Function.support modulusBump from hu)).1
    have hq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl 2
    exact (div_le_iff₀ (by positivity : 0 < u ^ 2)).mpr (by linarith [modulusBump_le_one u])

theorem poissonModulusWeight_normalization (A B H h : ℝ) (hH : 0 < H) (hh : 0 < h) :
    (A * B / h) ^ 2 * modulusBump (h / H) =
      (A * B / H) ^ 2 * (poissonModulusWeight (h / H)).re := by
  rw [poissonModulusWeight_eq, Complex.ofReal_re]
  field_simp

theorem poissonModulusWeight_not_analytic : ¬ ContDiff ℝ ω poissonModulusWeight := by
  intro h
  have he := congrFun (analyticModulusWeight_eq_zero h poissonModulusWeight_support) 1
  have ho : modulusBump 1 = 1 := modulusBump_one (by constructor <;> norm_num)
  simp [poissonModulusWeight_eq, ho] at he

end

end Goldbach.DS7
