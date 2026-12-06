import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD7S5Part01
import Goldbach.DoubleSieve6Data225RuleD7S5Part02
import Goldbach.DoubleSieve6Data225RuleD7S5Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD7S5_orbits :
    momentRows 7 11 =
      momentsD7S5Chunk001 ++ momentsD7S5Chunk002 ++ momentsD7S5Chunk003 ++ momentsD7S5Chunk004 ++ momentsD7S5Chunk005 ++ momentsD7S5Chunk006 ++ momentsD7S5Chunk007 ++ momentsD7S5Chunk008 ++ momentsD7S5Chunk009 ++ momentsD7S5Chunk010 ++ momentsD7S5Chunk011 ++ momentsD7S5Chunk012 ++ momentsD7S5Chunk013 ++ momentsD7S5Chunk014 ++ momentsD7S5Chunk015 ++ momentsD7S5Chunk016 ++ momentsD7S5Chunk017 ++ momentsD7S5Chunk018 ++ momentsD7S5Chunk019 ++ momentsD7S5Chunk020 ++ momentsD7S5Chunk021 ++ momentsD7S5Chunk022 ++ momentsD7S5Chunk023 ++ momentsD7S5Chunk024 ++ momentsD7S5Chunk025 ++ momentsD7S5Chunk026 ++ momentsD7S5Chunk027 ++ momentsD7S5Chunk028 ++ momentsD7S5Chunk029 ++ momentsD7S5Chunk030 ++ momentsD7S5Chunk031 ++ momentsD7S5Chunk032 ++ momentsD7S5Chunk033 ++ momentsD7S5Chunk034 ++ momentsD7S5Chunk035 ++ momentsD7S5Chunk036 ++ momentsD7S5Chunk037 ++ momentsD7S5Chunk038 ++ momentsD7S5Chunk039 ++ momentsD7S5Chunk040 ++ momentsD7S5Chunk041 ++ momentsD7S5Chunk042 ++ momentsD7S5Chunk043 ++ momentsD7S5Chunk044 ++ momentsD7S5Chunk045 ++ momentsD7S5Chunk046 := by decide +kernel

theorem compactRuleD7S5_exact : ((massRule 7 5).cubature 7).Exact 11 := by
  have h1 := momentsD7S5Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD7S5Chunk001.all ((massRule 7 5).checkMoment 765765) = true := h1.2
  have h2 := momentsD7S5Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD7S5Chunk002.all ((massRule 7 5).checkMoment 765765) = true := h2.2
  have h3 := momentsD7S5Chunk003_checked
  simp only [Bool.and_eq_true] at h3
  have checked3 : momentsD7S5Chunk003.all ((massRule 7 5).checkMoment 765765) = true := h3.2
  have h4 := momentsD7S5Chunk004_checked
  simp only [Bool.and_eq_true] at h4
  have checked4 : momentsD7S5Chunk004.all ((massRule 7 5).checkMoment 765765) = true := h4.2
  have h5 := momentsD7S5Chunk005_checked
  simp only [Bool.and_eq_true] at h5
  have checked5 : momentsD7S5Chunk005.all ((massRule 7 5).checkMoment 765765) = true := h5.2
  have h6 := momentsD7S5Chunk006_checked
  simp only [Bool.and_eq_true] at h6
  have checked6 : momentsD7S5Chunk006.all ((massRule 7 5).checkMoment 765765) = true := h6.2
  have h7 := momentsD7S5Chunk007_checked
  simp only [Bool.and_eq_true] at h7
  have checked7 : momentsD7S5Chunk007.all ((massRule 7 5).checkMoment 765765) = true := h7.2
  have h8 := momentsD7S5Chunk008_checked
  simp only [Bool.and_eq_true] at h8
  have checked8 : momentsD7S5Chunk008.all ((massRule 7 5).checkMoment 765765) = true := h8.2
  have h9 := momentsD7S5Chunk009_checked
  simp only [Bool.and_eq_true] at h9
  have checked9 : momentsD7S5Chunk009.all ((massRule 7 5).checkMoment 765765) = true := h9.2
  have h10 := momentsD7S5Chunk010_checked
  simp only [Bool.and_eq_true] at h10
  have checked10 : momentsD7S5Chunk010.all ((massRule 7 5).checkMoment 765765) = true := h10.2
  have h11 := momentsD7S5Chunk011_checked
  simp only [Bool.and_eq_true] at h11
  have checked11 : momentsD7S5Chunk011.all ((massRule 7 5).checkMoment 765765) = true := h11.2
  have h12 := momentsD7S5Chunk012_checked
  simp only [Bool.and_eq_true] at h12
  have checked12 : momentsD7S5Chunk012.all ((massRule 7 5).checkMoment 765765) = true := h12.2
  have h13 := momentsD7S5Chunk013_checked
  simp only [Bool.and_eq_true] at h13
  have checked13 : momentsD7S5Chunk013.all ((massRule 7 5).checkMoment 765765) = true := h13.2
  have h14 := momentsD7S5Chunk014_checked
  simp only [Bool.and_eq_true] at h14
  have checked14 : momentsD7S5Chunk014.all ((massRule 7 5).checkMoment 765765) = true := h14.2
  have h15 := momentsD7S5Chunk015_checked
  simp only [Bool.and_eq_true] at h15
  have checked15 : momentsD7S5Chunk015.all ((massRule 7 5).checkMoment 765765) = true := h15.2
  have h16 := momentsD7S5Chunk016_checked
  simp only [Bool.and_eq_true] at h16
  have checked16 : momentsD7S5Chunk016.all ((massRule 7 5).checkMoment 765765) = true := h16.2
  have h17 := momentsD7S5Chunk017_checked
  simp only [Bool.and_eq_true] at h17
  have checked17 : momentsD7S5Chunk017.all ((massRule 7 5).checkMoment 765765) = true := h17.2
  have h18 := momentsD7S5Chunk018_checked
  simp only [Bool.and_eq_true] at h18
  have checked18 : momentsD7S5Chunk018.all ((massRule 7 5).checkMoment 765765) = true := h18.2
  have h19 := momentsD7S5Chunk019_checked
  simp only [Bool.and_eq_true] at h19
  have checked19 : momentsD7S5Chunk019.all ((massRule 7 5).checkMoment 765765) = true := h19.2
  have h20 := momentsD7S5Chunk020_checked
  simp only [Bool.and_eq_true] at h20
  have checked20 : momentsD7S5Chunk020.all ((massRule 7 5).checkMoment 765765) = true := h20.2
  have h21 := momentsD7S5Chunk021_checked
  simp only [Bool.and_eq_true] at h21
  have checked21 : momentsD7S5Chunk021.all ((massRule 7 5).checkMoment 765765) = true := h21.2
  have h22 := momentsD7S5Chunk022_checked
  simp only [Bool.and_eq_true] at h22
  have checked22 : momentsD7S5Chunk022.all ((massRule 7 5).checkMoment 765765) = true := h22.2
  have h23 := momentsD7S5Chunk023_checked
  simp only [Bool.and_eq_true] at h23
  have checked23 : momentsD7S5Chunk023.all ((massRule 7 5).checkMoment 765765) = true := h23.2
  have h24 := momentsD7S5Chunk024_checked
  simp only [Bool.and_eq_true] at h24
  have checked24 : momentsD7S5Chunk024.all ((massRule 7 5).checkMoment 765765) = true := h24.2
  have h25 := momentsD7S5Chunk025_checked
  simp only [Bool.and_eq_true] at h25
  have checked25 : momentsD7S5Chunk025.all ((massRule 7 5).checkMoment 765765) = true := h25.2
  have h26 := momentsD7S5Chunk026_checked
  simp only [Bool.and_eq_true] at h26
  have checked26 : momentsD7S5Chunk026.all ((massRule 7 5).checkMoment 765765) = true := h26.2
  have h27 := momentsD7S5Chunk027_checked
  simp only [Bool.and_eq_true] at h27
  have checked27 : momentsD7S5Chunk027.all ((massRule 7 5).checkMoment 765765) = true := h27.2
  have h28 := momentsD7S5Chunk028_checked
  simp only [Bool.and_eq_true] at h28
  have checked28 : momentsD7S5Chunk028.all ((massRule 7 5).checkMoment 765765) = true := h28.2
  have h29 := momentsD7S5Chunk029_checked
  simp only [Bool.and_eq_true] at h29
  have checked29 : momentsD7S5Chunk029.all ((massRule 7 5).checkMoment 765765) = true := h29.2
  have h30 := momentsD7S5Chunk030_checked
  simp only [Bool.and_eq_true] at h30
  have checked30 : momentsD7S5Chunk030.all ((massRule 7 5).checkMoment 765765) = true := h30.2
  have h31 := momentsD7S5Chunk031_checked
  simp only [Bool.and_eq_true] at h31
  have checked31 : momentsD7S5Chunk031.all ((massRule 7 5).checkMoment 765765) = true := h31.2
  have h32 := momentsD7S5Chunk032_checked
  simp only [Bool.and_eq_true] at h32
  have checked32 : momentsD7S5Chunk032.all ((massRule 7 5).checkMoment 765765) = true := h32.2
  have h33 := momentsD7S5Chunk033_checked
  simp only [Bool.and_eq_true] at h33
  have checked33 : momentsD7S5Chunk033.all ((massRule 7 5).checkMoment 765765) = true := h33.2
  have h34 := momentsD7S5Chunk034_checked
  simp only [Bool.and_eq_true] at h34
  have checked34 : momentsD7S5Chunk034.all ((massRule 7 5).checkMoment 765765) = true := h34.2
  have h35 := momentsD7S5Chunk035_checked
  simp only [Bool.and_eq_true] at h35
  have checked35 : momentsD7S5Chunk035.all ((massRule 7 5).checkMoment 765765) = true := h35.2
  have h36 := momentsD7S5Chunk036_checked
  simp only [Bool.and_eq_true] at h36
  have checked36 : momentsD7S5Chunk036.all ((massRule 7 5).checkMoment 765765) = true := h36.2
  have h37 := momentsD7S5Chunk037_checked
  simp only [Bool.and_eq_true] at h37
  have checked37 : momentsD7S5Chunk037.all ((massRule 7 5).checkMoment 765765) = true := h37.2
  have h38 := momentsD7S5Chunk038_checked
  simp only [Bool.and_eq_true] at h38
  have checked38 : momentsD7S5Chunk038.all ((massRule 7 5).checkMoment 765765) = true := h38.2
  have h39 := momentsD7S5Chunk039_checked
  simp only [Bool.and_eq_true] at h39
  have checked39 : momentsD7S5Chunk039.all ((massRule 7 5).checkMoment 765765) = true := h39.2
  have h40 := momentsD7S5Chunk040_checked
  simp only [Bool.and_eq_true] at h40
  have checked40 : momentsD7S5Chunk040.all ((massRule 7 5).checkMoment 765765) = true := h40.2
  have h41 := momentsD7S5Chunk041_checked
  simp only [Bool.and_eq_true] at h41
  have checked41 : momentsD7S5Chunk041.all ((massRule 7 5).checkMoment 765765) = true := h41.2
  have h42 := momentsD7S5Chunk042_checked
  simp only [Bool.and_eq_true] at h42
  have checked42 : momentsD7S5Chunk042.all ((massRule 7 5).checkMoment 765765) = true := h42.2
  have h43 := momentsD7S5Chunk043_checked
  simp only [Bool.and_eq_true] at h43
  have checked43 : momentsD7S5Chunk043.all ((massRule 7 5).checkMoment 765765) = true := h43.2
  have h44 := momentsD7S5Chunk044_checked
  simp only [Bool.and_eq_true] at h44
  have checked44 : momentsD7S5Chunk044.all ((massRule 7 5).checkMoment 765765) = true := h44.2
  have h45 := momentsD7S5Chunk045_checked
  simp only [Bool.and_eq_true] at h45
  have checked45 : momentsD7S5Chunk045.all ((massRule 7 5).checkMoment 765765) = true := h45.2
  have h46 := momentsD7S5Chunk046_checked
  simp only [Bool.and_eq_true] at h46
  have checked46 : momentsD7S5Chunk046.all ((massRule 7 5).checkMoment 765765) = true := h46.2
  apply massRule_exact_from_rows 6 5 765765
  · exact h1.1
  · rw [compactRuleD7S5_orbits]
    simp only [List.all_append, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31, checked32, checked33, checked34, checked35, checked36, checked37, checked38, checked39, checked40, checked41, checked42, checked43, checked44, checked45, checked46, Bool.and_self]

end Goldbach.DS6.Finite
