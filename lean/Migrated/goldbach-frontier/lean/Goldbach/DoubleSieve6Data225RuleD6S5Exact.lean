import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD6S5Part01
import Goldbach.DoubleSieve6Data225RuleD6S5Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD6S5_orbits :
    momentRows 6 11 =
      momentsD6S5Chunk001 ++ momentsD6S5Chunk002 ++ momentsD6S5Chunk003 ++ momentsD6S5Chunk004 ++ momentsD6S5Chunk005 ++ momentsD6S5Chunk006 ++ momentsD6S5Chunk007 ++ momentsD6S5Chunk008 ++ momentsD6S5Chunk009 ++ momentsD6S5Chunk010 ++ momentsD6S5Chunk011 ++ momentsD6S5Chunk012 ++ momentsD6S5Chunk013 ++ momentsD6S5Chunk014 ++ momentsD6S5Chunk015 ++ momentsD6S5Chunk016 ++ momentsD6S5Chunk017 ++ momentsD6S5Chunk018 ++ momentsD6S5Chunk019 ++ momentsD6S5Chunk020 ++ momentsD6S5Chunk021 ++ momentsD6S5Chunk022 ++ momentsD6S5Chunk023 ++ momentsD6S5Chunk024 ++ momentsD6S5Chunk025 := by decide +kernel

theorem compactRuleD6S5_exact : ((massRule 6 5).cubature 6).Exact 11 := by
  have h1 := momentsD6S5Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD6S5Chunk001.all ((massRule 6 5).checkMoment 1680) = true := h1.2
  have h2 := momentsD6S5Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD6S5Chunk002.all ((massRule 6 5).checkMoment 1680) = true := h2.2
  have h3 := momentsD6S5Chunk003_checked
  simp only [Bool.and_eq_true] at h3
  have checked3 : momentsD6S5Chunk003.all ((massRule 6 5).checkMoment 1680) = true := h3.2
  have h4 := momentsD6S5Chunk004_checked
  simp only [Bool.and_eq_true] at h4
  have checked4 : momentsD6S5Chunk004.all ((massRule 6 5).checkMoment 1680) = true := h4.2
  have h5 := momentsD6S5Chunk005_checked
  simp only [Bool.and_eq_true] at h5
  have checked5 : momentsD6S5Chunk005.all ((massRule 6 5).checkMoment 1680) = true := h5.2
  have h6 := momentsD6S5Chunk006_checked
  simp only [Bool.and_eq_true] at h6
  have checked6 : momentsD6S5Chunk006.all ((massRule 6 5).checkMoment 1680) = true := h6.2
  have h7 := momentsD6S5Chunk007_checked
  simp only [Bool.and_eq_true] at h7
  have checked7 : momentsD6S5Chunk007.all ((massRule 6 5).checkMoment 1680) = true := h7.2
  have h8 := momentsD6S5Chunk008_checked
  simp only [Bool.and_eq_true] at h8
  have checked8 : momentsD6S5Chunk008.all ((massRule 6 5).checkMoment 1680) = true := h8.2
  have h9 := momentsD6S5Chunk009_checked
  simp only [Bool.and_eq_true] at h9
  have checked9 : momentsD6S5Chunk009.all ((massRule 6 5).checkMoment 1680) = true := h9.2
  have h10 := momentsD6S5Chunk010_checked
  simp only [Bool.and_eq_true] at h10
  have checked10 : momentsD6S5Chunk010.all ((massRule 6 5).checkMoment 1680) = true := h10.2
  have h11 := momentsD6S5Chunk011_checked
  simp only [Bool.and_eq_true] at h11
  have checked11 : momentsD6S5Chunk011.all ((massRule 6 5).checkMoment 1680) = true := h11.2
  have h12 := momentsD6S5Chunk012_checked
  simp only [Bool.and_eq_true] at h12
  have checked12 : momentsD6S5Chunk012.all ((massRule 6 5).checkMoment 1680) = true := h12.2
  have h13 := momentsD6S5Chunk013_checked
  simp only [Bool.and_eq_true] at h13
  have checked13 : momentsD6S5Chunk013.all ((massRule 6 5).checkMoment 1680) = true := h13.2
  have h14 := momentsD6S5Chunk014_checked
  simp only [Bool.and_eq_true] at h14
  have checked14 : momentsD6S5Chunk014.all ((massRule 6 5).checkMoment 1680) = true := h14.2
  have h15 := momentsD6S5Chunk015_checked
  simp only [Bool.and_eq_true] at h15
  have checked15 : momentsD6S5Chunk015.all ((massRule 6 5).checkMoment 1680) = true := h15.2
  have h16 := momentsD6S5Chunk016_checked
  simp only [Bool.and_eq_true] at h16
  have checked16 : momentsD6S5Chunk016.all ((massRule 6 5).checkMoment 1680) = true := h16.2
  have h17 := momentsD6S5Chunk017_checked
  simp only [Bool.and_eq_true] at h17
  have checked17 : momentsD6S5Chunk017.all ((massRule 6 5).checkMoment 1680) = true := h17.2
  have h18 := momentsD6S5Chunk018_checked
  simp only [Bool.and_eq_true] at h18
  have checked18 : momentsD6S5Chunk018.all ((massRule 6 5).checkMoment 1680) = true := h18.2
  have h19 := momentsD6S5Chunk019_checked
  simp only [Bool.and_eq_true] at h19
  have checked19 : momentsD6S5Chunk019.all ((massRule 6 5).checkMoment 1680) = true := h19.2
  have h20 := momentsD6S5Chunk020_checked
  simp only [Bool.and_eq_true] at h20
  have checked20 : momentsD6S5Chunk020.all ((massRule 6 5).checkMoment 1680) = true := h20.2
  have h21 := momentsD6S5Chunk021_checked
  simp only [Bool.and_eq_true] at h21
  have checked21 : momentsD6S5Chunk021.all ((massRule 6 5).checkMoment 1680) = true := h21.2
  have h22 := momentsD6S5Chunk022_checked
  simp only [Bool.and_eq_true] at h22
  have checked22 : momentsD6S5Chunk022.all ((massRule 6 5).checkMoment 1680) = true := h22.2
  have h23 := momentsD6S5Chunk023_checked
  simp only [Bool.and_eq_true] at h23
  have checked23 : momentsD6S5Chunk023.all ((massRule 6 5).checkMoment 1680) = true := h23.2
  have h24 := momentsD6S5Chunk024_checked
  simp only [Bool.and_eq_true] at h24
  have checked24 : momentsD6S5Chunk024.all ((massRule 6 5).checkMoment 1680) = true := h24.2
  have h25 := momentsD6S5Chunk025_checked
  simp only [Bool.and_eq_true] at h25
  have checked25 : momentsD6S5Chunk025.all ((massRule 6 5).checkMoment 1680) = true := h25.2
  apply massRule_exact_from_rows 5 5 1680
  · exact h1.1
  · rw [compactRuleD6S5_orbits]
    simp only [List.all_append, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, Bool.and_self]

end Goldbach.DS6.Finite
