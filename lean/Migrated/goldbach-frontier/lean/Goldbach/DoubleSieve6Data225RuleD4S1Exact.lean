import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD4S1Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD4S1_orbits :
    momentRows 4 3 =
      momentsD4S1Chunk001 := by decide +kernel

theorem compactRuleD4S1_exact : ((massRule 4 1).cubature 4).Exact 3 := by
  have h1 := momentsD4S1Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD4S1Chunk001.all ((massRule 4 1).checkMoment 12) = true := h1.2
  apply massRule_exact_from_rows 3 1 12
  · exact h1.1
  · rw [compactRuleD4S1_orbits]
    exact checked1

end Goldbach.DS6.Finite
