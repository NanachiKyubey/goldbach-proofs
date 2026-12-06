import Goldbach.DoubleSieve7MajorantStrata
import Mathlib.Analysis.Analytic.Uniqueness

namespace Goldbach.DS7

open scoped ContDiff Topology

/-- Real analyticity and the modulus support condition force the weight to
vanish. The outer top of the differentiability index is analytic. -/
theorem analyticModulusWeight_eq_zero {weight : ℝ → ℂ} (h : ContDiff ℝ ω weight)
    (hs : Function.support weight ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2)) : weight = 0 := by
  have han : AnalyticOnNhd ℝ weight Set.univ := h.analyticOnNhd
  have hzero : weight =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    exact Function.notMem_support.mp (fun ht' => (not_le_of_gt ht) (hs ht').1)
  exact funext fun t =>
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ _) hzero (Set.mem_univ t)

theorem modulusBump_not_analytic : ¬ ContDiff ℝ ω (fun t => (modulusBump t : ℂ)) := by
  intro ha
  have hs : Function.support (fun t => (modulusBump t : ℂ)) ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
    intro t ht
    exact modulusBump_support (by simpa using ht)
  have hz := congrFun (analyticModulusWeight_eq_zero ha hs) 1
  have ho : modulusBump 1 = 1 := modulusBump_one (by constructor <;> norm_num)
  simp [ho] at hz

end Goldbach.DS7
