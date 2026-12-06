import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD3S3Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD3S3_orbits :
    momentRows 3 7 =
      momentsD3S3Chunk001 := by decide +kernel

theorem compactRuleD3S3_exact : ((massRule 3 3).cubature 3).Exact 7 := by
  have h1 := momentsD3S3Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD3S3Chunk001.all ((massRule 3 3).checkMoment 315) = true := h1.2
  apply massRule_exact_from_rows 2 3 315
  · exact h1.1
  · rw [compactRuleD3S3_orbits]
    exact checked1

end Goldbach.DS6.Finite
