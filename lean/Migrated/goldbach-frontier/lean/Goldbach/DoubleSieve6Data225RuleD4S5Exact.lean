import Goldbach.DoubleSieve6MassRuleEnumeration
import Goldbach.DoubleSieve6Data225RuleD4S5Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem compactRuleD4S5_orbits :
    momentRows 4 11 =
      momentsD4S5Chunk001 ++ momentsD4S5Chunk002 ++ momentsD4S5Chunk003 ++ momentsD4S5Chunk004 ++ momentsD4S5Chunk005 := by decide +kernel

theorem compactRuleD4S5_exact : ((massRule 4 5).cubature 4).Exact 11 := by
  have h1 := momentsD4S5Chunk001_checked
  simp only [Bool.and_eq_true] at h1
  have checked1 : momentsD4S5Chunk001.all ((massRule 4 5).checkMoment 840) = true := h1.2
  have h2 := momentsD4S5Chunk002_checked
  simp only [Bool.and_eq_true] at h2
  have checked2 : momentsD4S5Chunk002.all ((massRule 4 5).checkMoment 840) = true := h2.2
  have h3 := momentsD4S5Chunk003_checked
  simp only [Bool.and_eq_true] at h3
  have checked3 : momentsD4S5Chunk003.all ((massRule 4 5).checkMoment 840) = true := h3.2
  have h4 := momentsD4S5Chunk004_checked
  simp only [Bool.and_eq_true] at h4
  have checked4 : momentsD4S5Chunk004.all ((massRule 4 5).checkMoment 840) = true := h4.2
  have h5 := momentsD4S5Chunk005_checked
  simp only [Bool.and_eq_true] at h5
  have checked5 : momentsD4S5Chunk005.all ((massRule 4 5).checkMoment 840) = true := h5.2
  apply massRule_exact_from_rows 3 5 840
  · exact h1.1
  · rw [compactRuleD4S5_orbits]
    simp only [List.all_append, checked1, checked2, checked3, checked4, checked5, Bool.and_self]

end Goldbach.DS6.Finite
