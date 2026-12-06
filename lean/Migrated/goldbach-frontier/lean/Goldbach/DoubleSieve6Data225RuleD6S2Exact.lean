import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD6S2Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD6S2_orbits :
    momentRows 6 5 =
      momentsD6S2Chunk001 := by decide +kernel

theorem compactRuleD6S2_exact : ((massRule 6 2).cubature 6).Exact 5 := by
  have h1 := momentsD6S2Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD6S2Chunk001.all ((massRule 6 2).checkMoment 120) = true := h1.2
  apply massRule_exact_from_rows 5 2 120
  · exact h1.1
  · rw [compactRuleD6S2_orbits]
    exact checked1

end Goldbach.DS6.Finite
