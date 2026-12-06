import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD5S4Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD5S4_orbits :
    momentRows 5 9 =
      momentsD5S4Chunk001 ++ momentsD5S4Chunk002 ++ momentsD5S4Chunk003 := by decide +kernel

theorem compactRuleD5S4_exact : ((massRule 5 4).cubature 5).Exact 9 := by
  have h1 := momentsD5S4Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD5S4Chunk001.all ((massRule 5 4).checkMoment 45045) = true := h1.2
  have h2 := momentsD5S4Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD5S4Chunk002.all ((massRule 5 4).checkMoment 45045) = true := h2.2
  have h3 := momentsD5S4Chunk003_checked
  simp only [Bool.and_eq_true] at h3
  have checked3 : momentsD5S4Chunk003.all ((massRule 5 4).checkMoment 45045) = true := h3.2
  apply massRule_exact_from_rows 4 4 45045
  · exact h1.1
  · rw [compactRuleD5S4_orbits]
    simp only [List.all_append, checked1, checked2, checked3, Bool.and_self]

end Goldbach.DS6.Finite
