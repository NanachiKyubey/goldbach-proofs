import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD5S2Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD5S2_orbits :
    momentRows 5 5 =
      momentsD5S2Chunk001 := by decide +kernel

theorem compactRuleD5S2_exact : ((massRule 5 2).cubature 5).Exact 5 := by
  have h1 := momentsD5S2Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD5S2Chunk001.all ((massRule 5 2).checkMoment 315) = true := h1.2
  apply massRule_exact_from_rows 4 2 315
  · exact h1.1
  · rw [compactRuleD5S2_orbits]
    exact checked1

end Goldbach.DS6.Finite
