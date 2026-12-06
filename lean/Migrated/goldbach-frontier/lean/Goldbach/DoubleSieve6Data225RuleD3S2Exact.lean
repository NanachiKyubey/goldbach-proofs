import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD3S2Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD3S2_orbits :
    momentRows 3 5 =
      momentsD3S2Chunk001 := by decide +kernel

theorem compactRuleD3S2_exact : ((massRule 3 2).cubature 3).Exact 5 := by
  have h1 := momentsD3S2Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD3S2Chunk001.all ((massRule 3 2).checkMoment 105) = true := h1.2
  apply massRule_exact_from_rows 2 2 105
  · exact h1.1
  · rw [compactRuleD3S2_orbits]
    exact checked1

end Goldbach.DS6.Finite
