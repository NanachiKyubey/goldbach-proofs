import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD4S4Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD4S4_orbits :
    momentRows 4 9 =
      momentsD4S4Chunk001 ++ momentsD4S4Chunk002 := by decide +kernel

theorem compactRuleD4S4_exact : ((massRule 4 4).cubature 4).Exact 9 := by
  have h1 := momentsD4S4Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD4S4Chunk001.all ((massRule 4 4).checkMoment 120) = true := h1.2
  have h2 := momentsD4S4Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD4S4Chunk002.all ((massRule 4 4).checkMoment 120) = true := h2.2
  apply massRule_exact_from_rows 3 4 120
  · exact h1.1
  · rw [compactRuleD4S4_orbits]
    simp only [List.all_append, checked1, checked2, Bool.and_self]

end Goldbach.DS6.Finite
