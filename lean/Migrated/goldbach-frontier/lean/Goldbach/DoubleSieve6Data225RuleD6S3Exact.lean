import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD6S3Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD6S3_orbits :
    momentRows 6 7 =
      momentsD6S3Chunk001 ++ momentsD6S3Chunk002 := by decide +kernel

theorem compactRuleD6S3_exact : ((massRule 6 3).cubature 6).Exact 7 := by
  have h1 := momentsD6S3Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD6S3Chunk001.all ((massRule 6 3).checkMoment 120) = true := h1.2
  have h2 := momentsD6S3Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD6S3Chunk002.all ((massRule 6 3).checkMoment 120) = true := h2.2
  apply massRule_exact_from_rows 5 3 120
  · exact h1.1
  · rw [compactRuleD6S3_orbits]
    simp only [List.all_append, checked1, checked2, Bool.and_self]

end Goldbach.DS6.Finite
