import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD4S2Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD4S2_orbits :
    momentRows 4 5 =
      momentsD4S2Chunk001 := by decide +kernel

theorem compactRuleD4S2_exact : ((massRule 4 2).cubature 4).Exact 5 := by
  have h1 := momentsD4S2Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD4S2Chunk001.all ((massRule 4 2).checkMoment 24) = true := h1.2
  apply massRule_exact_from_rows 3 2 24
  · exact h1.1
  · rw [compactRuleD4S2_orbits]
    exact checked1

end Goldbach.DS6.Finite
