import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD2S2Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD2S2_orbits :
    momentRows 2 5 =
      momentsD2S2Chunk001 := by decide +kernel

theorem compactRuleD2S2_exact : ((massRule 2 2).cubature 2).Exact 5 := by
  have h1 := momentsD2S2Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD2S2Chunk001.all ((massRule 2 2).checkMoment 12) = true := h1.2
  apply massRule_exact_from_rows 1 2 12
  · exact h1.1
  · rw [compactRuleD2S2_orbits]
    exact checked1

end Goldbach.DS6.Finite
