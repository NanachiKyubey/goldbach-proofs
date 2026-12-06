import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD2S5Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD2S5_orbits :
    momentRows 2 11 =
      momentsD2S5Chunk001 := by decide +kernel

theorem compactRuleD2S5_exact : ((massRule 2 5).cubature 2).Exact 11 := by
  have h1 := momentsD2S5Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD2S5Chunk001.all ((massRule 2 5).checkMoment 120) = true := h1.2
  apply massRule_exact_from_rows 1 5 120
  · exact h1.1
  · rw [compactRuleD2S5_orbits]
    exact checked1

end Goldbach.DS6.Finite
