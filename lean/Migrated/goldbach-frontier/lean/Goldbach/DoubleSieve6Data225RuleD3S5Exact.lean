import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD3S5Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD3S5_orbits :
    momentRows 3 11 =
      momentsD3S5Chunk001 ++ momentsD3S5Chunk002 := by decide +kernel

theorem compactRuleD3S5_exact : ((massRule 3 5).cubature 3).Exact 11 := by
  have h1 := momentsD3S5Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD3S5Chunk001.all ((massRule 3 5).checkMoment 45045) = true := h1.2
  have h2 := momentsD3S5Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD3S5Chunk002.all ((massRule 3 5).checkMoment 45045) = true := h2.2
  apply massRule_exact_from_rows 2 5 45045
  · exact h1.1
  · rw [compactRuleD3S5_orbits]
    simp only [List.all_append, checked1, checked2, Bool.and_self]

end Goldbach.DS6.Finite
