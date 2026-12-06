import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD4S3Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD4S3_orbits :
    momentRows 4 7 =
      momentsD4S3Chunk001 := by decide +kernel

theorem compactRuleD4S3_exact : ((massRule 4 3).cubature 4).Exact 7 := by
  have h1 := momentsD4S3Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD4S3Chunk001.all ((massRule 4 3).checkMoment 120) = true := h1.2
  apply massRule_exact_from_rows 3 3 120
  · exact h1.1
  · rw [compactRuleD4S3_orbits]
    exact checked1

end Goldbach.DS6.Finite
