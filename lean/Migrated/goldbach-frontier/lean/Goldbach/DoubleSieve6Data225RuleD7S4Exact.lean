import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD7S4Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD7S4_orbits :
    momentRows 7 9 =
      momentsD7S4Chunk001 ++ momentsD7S4Chunk002 ++ momentsD7S4Chunk003 ++ momentsD7S4Chunk004 ++ momentsD7S4Chunk005 ++ momentsD7S4Chunk006 ++ momentsD7S4Chunk007 ++ momentsD7S4Chunk008 ++ momentsD7S4Chunk009 ++ momentsD7S4Chunk010 := by decide +kernel

theorem compactRuleD7S4_exact : ((massRule 7 4).cubature 7).Exact 9 := by
  have h1 := momentsD7S4Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD7S4Chunk001.all ((massRule 7 4).checkMoment 45045) = true := h1.2
  have h2 := momentsD7S4Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD7S4Chunk002.all ((massRule 7 4).checkMoment 45045) = true := h2.2
  have h3 := momentsD7S4Chunk003_checked
  simp only [Bool.and_eq_true] at h3
  have checked3 : momentsD7S4Chunk003.all ((massRule 7 4).checkMoment 45045) = true := h3.2
  have h4 := momentsD7S4Chunk004_checked
  simp only [Bool.and_eq_true] at h4
  have checked4 : momentsD7S4Chunk004.all ((massRule 7 4).checkMoment 45045) = true := h4.2
  have h5 := momentsD7S4Chunk005_checked
  simp only [Bool.and_eq_true] at h5
  have checked5 : momentsD7S4Chunk005.all ((massRule 7 4).checkMoment 45045) = true := h5.2
  have h6 := momentsD7S4Chunk006_checked
  simp only [Bool.and_eq_true] at h6
  have checked6 : momentsD7S4Chunk006.all ((massRule 7 4).checkMoment 45045) = true := h6.2
  have h7 := momentsD7S4Chunk007_checked
  simp only [Bool.and_eq_true] at h7
  have checked7 : momentsD7S4Chunk007.all ((massRule 7 4).checkMoment 45045) = true := h7.2
  have h8 := momentsD7S4Chunk008_checked
  simp only [Bool.and_eq_true] at h8
  have checked8 : momentsD7S4Chunk008.all ((massRule 7 4).checkMoment 45045) = true := h8.2
  have h9 := momentsD7S4Chunk009_checked
  simp only [Bool.and_eq_true] at h9
  have checked9 : momentsD7S4Chunk009.all ((massRule 7 4).checkMoment 45045) = true := h9.2
  have h10 := momentsD7S4Chunk010_checked
  simp only [Bool.and_eq_true] at h10
  have checked10 : momentsD7S4Chunk010.all ((massRule 7 4).checkMoment 45045) = true := h10.2
  apply massRule_exact_from_rows 6 4 45045
  · exact h1.1
  · rw [compactRuleD7S4_orbits]
    simp only [List.all_append, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, Bool.and_self]

end Goldbach.DS6.Finite
