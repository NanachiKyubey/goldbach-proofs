import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD7S1Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD7S1_orbits :
    momentRows 7 3 =
      momentsD7S1Chunk001 := by decide +kernel

theorem compactRuleD7S1_exact : ((massRule 7 1).cubature 7).Exact 3 := by
  have h1 := momentsD7S1Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD7S1Chunk001.all ((massRule 7 1).checkMoment 63) = true := h1.2
  apply massRule_exact_from_rows 6 1 63
  · exact h1.1
  · rw [compactRuleD7S1_orbits]
    exact checked1

end Goldbach.DS6.Finite
