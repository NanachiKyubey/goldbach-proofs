import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD7S2Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD7S2_orbits :
    momentRows 7 5 =
      momentsD7S2Chunk001 := by decide +kernel

theorem compactRuleD7S2_exact : ((massRule 7 2).cubature 7).Exact 5 := by
  have h1 := momentsD7S2Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD7S2Chunk001.all ((massRule 7 2).checkMoment 693) = true := h1.2
  apply massRule_exact_from_rows 6 2 693
  · exact h1.1
  · rw [compactRuleD7S2_orbits]
    exact checked1

end Goldbach.DS6.Finite
