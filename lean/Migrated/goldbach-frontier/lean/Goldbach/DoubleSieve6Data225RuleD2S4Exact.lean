import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD2S4Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD2S4_orbits :
    momentRows 2 9 =
      momentsD2S4Chunk001 := by decide +kernel

theorem compactRuleD2S4_exact : ((massRule 2 4).cubature 2).Exact 9 := by
  have h1 := momentsD2S4Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD2S4Chunk001.all ((massRule 2 4).checkMoment 120) = true := h1.2
  apply massRule_exact_from_rows 1 4 120
  · exact h1.1
  · rw [compactRuleD2S4_orbits]
    exact checked1

end Goldbach.DS6.Finite
