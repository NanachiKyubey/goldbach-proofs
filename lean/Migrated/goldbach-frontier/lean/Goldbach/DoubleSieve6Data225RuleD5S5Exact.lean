import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD5S5Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD5S5_orbits :
    momentRows 5 11 =
      momentsD5S5Chunk001 ++ momentsD5S5Chunk002 ++ momentsD5S5Chunk003 ++ momentsD5S5Chunk004 ++ momentsD5S5Chunk005 ++ momentsD5S5Chunk006 ++ momentsD5S5Chunk007 ++ momentsD5S5Chunk008 ++ momentsD5S5Chunk009 ++ momentsD5S5Chunk010 ++ momentsD5S5Chunk011 := by decide +kernel

theorem compactRuleD5S5_exact : ((massRule 5 5).cubature 5).Exact 11 := by
  have h1 := momentsD5S5Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD5S5Chunk001.all ((massRule 5 5).checkMoment 45045) = true := h1.2
  have h2 := momentsD5S5Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD5S5Chunk002.all ((massRule 5 5).checkMoment 45045) = true := h2.2
  have h3 := momentsD5S5Chunk003_checked
  simp only [Bool.and_eq_true] at h3
  have checked3 : momentsD5S5Chunk003.all ((massRule 5 5).checkMoment 45045) = true := h3.2
  have h4 := momentsD5S5Chunk004_checked
  simp only [Bool.and_eq_true] at h4
  have checked4 : momentsD5S5Chunk004.all ((massRule 5 5).checkMoment 45045) = true := h4.2
  have h5 := momentsD5S5Chunk005_checked
  simp only [Bool.and_eq_true] at h5
  have checked5 : momentsD5S5Chunk005.all ((massRule 5 5).checkMoment 45045) = true := h5.2
  have h6 := momentsD5S5Chunk006_checked
  simp only [Bool.and_eq_true] at h6
  have checked6 : momentsD5S5Chunk006.all ((massRule 5 5).checkMoment 45045) = true := h6.2
  have h7 := momentsD5S5Chunk007_checked
  simp only [Bool.and_eq_true] at h7
  have checked7 : momentsD5S5Chunk007.all ((massRule 5 5).checkMoment 45045) = true := h7.2
  have h8 := momentsD5S5Chunk008_checked
  simp only [Bool.and_eq_true] at h8
  have checked8 : momentsD5S5Chunk008.all ((massRule 5 5).checkMoment 45045) = true := h8.2
  have h9 := momentsD5S5Chunk009_checked
  simp only [Bool.and_eq_true] at h9
  have checked9 : momentsD5S5Chunk009.all ((massRule 5 5).checkMoment 45045) = true := h9.2
  have h10 := momentsD5S5Chunk010_checked
  simp only [Bool.and_eq_true] at h10
  have checked10 : momentsD5S5Chunk010.all ((massRule 5 5).checkMoment 45045) = true := h10.2
  have h11 := momentsD5S5Chunk011_checked
  simp only [Bool.and_eq_true] at h11
  have checked11 : momentsD5S5Chunk011.all ((massRule 5 5).checkMoment 45045) = true := h11.2
  apply massRule_exact_from_rows 4 5 45045
  · exact h1.1
  · rw [compactRuleD5S5_orbits]
    simp only [List.all_append, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, Bool.and_self]

end Goldbach.DS6.Finite
