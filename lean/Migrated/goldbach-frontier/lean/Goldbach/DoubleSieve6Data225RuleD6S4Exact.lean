import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD6S4Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD6S4_orbits :
    momentRows 6 9 =
      momentsD6S4Chunk001 ++ momentsD6S4Chunk002 ++ momentsD6S4Chunk003 ++ momentsD6S4Chunk004 ++ momentsD6S4Chunk005 ++ momentsD6S4Chunk006 := by decide +kernel

theorem compactRuleD6S4_exact : ((massRule 6 4).cubature 6).Exact 9 := by
  have h1 := momentsD6S4Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD6S4Chunk001.all ((massRule 6 4).checkMoment 840) = true := h1.2
  have h2 := momentsD6S4Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD6S4Chunk002.all ((massRule 6 4).checkMoment 840) = true := h2.2
  have h3 := momentsD6S4Chunk003_checked
  simp only [Bool.and_eq_true] at h3
  have checked3 : momentsD6S4Chunk003.all ((massRule 6 4).checkMoment 840) = true := h3.2
  have h4 := momentsD6S4Chunk004_checked
  simp only [Bool.and_eq_true] at h4
  have checked4 : momentsD6S4Chunk004.all ((massRule 6 4).checkMoment 840) = true := h4.2
  have h5 := momentsD6S4Chunk005_checked
  simp only [Bool.and_eq_true] at h5
  have checked5 : momentsD6S4Chunk005.all ((massRule 6 4).checkMoment 840) = true := h5.2
  have h6 := momentsD6S4Chunk006_checked
  simp only [Bool.and_eq_true] at h6
  have checked6 : momentsD6S4Chunk006.all ((massRule 6 4).checkMoment 840) = true := h6.2
  apply massRule_exact_from_rows 5 4 840
  · exact h1.1
  · rw [compactRuleD6S4_orbits]
    simp only [List.all_append, checked1, checked2, checked3, checked4, checked5, checked6, Bool.and_self]

end Goldbach.DS6.Finite
