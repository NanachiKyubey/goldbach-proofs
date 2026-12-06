import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD7S3Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD7S3_orbits :
    momentRows 7 7 =
      momentsD7S3Chunk001 ++ momentsD7S3Chunk002 := by decide +kernel

theorem compactRuleD7S3_exact : ((massRule 7 3).cubature 7).Exact 7 := by
  have h1 := momentsD7S3Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD7S3Chunk001.all ((massRule 7 3).checkMoment 9009) = true := h1.2
  have h2 := momentsD7S3Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD7S3Chunk002.all ((massRule 7 3).checkMoment 9009) = true := h2.2
  apply massRule_exact_from_rows 6 3 9009
  · exact h1.1
  · rw [compactRuleD7S3_orbits]
    simp only [List.all_append, checked1, checked2, Bool.and_self]

end Goldbach.DS6.Finite
