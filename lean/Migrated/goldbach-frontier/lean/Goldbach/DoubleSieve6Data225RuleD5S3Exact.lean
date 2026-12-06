import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD5S3Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD5S3_orbits :
    momentRows 5 7 =
      momentsD5S3Chunk001 := by decide +kernel

theorem compactRuleD5S3_exact : ((massRule 5 3).cubature 5).Exact 7 := by
  have h1 := momentsD5S3Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD5S3Chunk001.all ((massRule 5 3).checkMoment 3465) = true := h1.2
  apply massRule_exact_from_rows 4 3 3465
  · exact h1.1
  · rw [compactRuleD5S3_orbits]
    exact checked1

end Goldbach.DS6.Finite
