import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0009Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8568, 8892, 9423, 10074, 10272, 10371], 16⟩, ⟨⟨0, 184923184⟩, ⟨0, 240000000⟩, ⟨0, 103077022⟩, ⟨45333474, 0⟩, ⟨105897354, 0⟩⟩⟩]

theorem w150D6Samples0009Chunk01_first : w150D6Samples0009Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0009Chunk01_second : w150D6Samples0009Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0009Chunk01_third : w150D6Samples0009Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0009Chunk01_fourth : w150D6Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0009Chunk01_fifth : w150D6Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0009Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3244, 3296, 3661, 3700, 3778, 3921], 6⟩, ⟨⟨0, 184923184⟩, ⟨0, 240000000⟩, ⟨0, 103077022⟩, ⟨45333474, 0⟩, ⟨105897354, 0⟩⟩⟩]

theorem w150D6Samples0009Chunk02_first : w150D6Samples0009Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0009Chunk02_second : w150D6Samples0009Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0009Chunk02_third : w150D6Samples0009Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0009Chunk02_fourth : w150D6Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0009Chunk02_fifth : w150D6Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0009 : List (SampleRow 6) :=
  w150D6Samples0009Chunk01 ++ w150D6Samples0009Chunk02

theorem w150D6Samples0009_first {row : SampleRow 6} (h : row ∈ w150D6Samples0009) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0009.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0009, List.all_append, Bool.and_self,
      w150D6Samples0009Chunk01_first, w150D6Samples0009Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0009_second {row : SampleRow 6} (h : row ∈ w150D6Samples0009) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0009.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0009, List.all_append, Bool.and_self,
      w150D6Samples0009Chunk01_second, w150D6Samples0009Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0009_third {row : SampleRow 6} (h : row ∈ w150D6Samples0009) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0009.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0009, List.all_append, Bool.and_self,
      w150D6Samples0009Chunk01_third, w150D6Samples0009Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0009_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0009) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0009.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0009, List.all_append, Bool.and_self,
      w150D6Samples0009Chunk01_fourth, w150D6Samples0009Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0009_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0009) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0009.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0009, List.all_append, Bool.and_self,
      w150D6Samples0009Chunk01_fifth, w150D6Samples0009Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0010Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7453, 8279, 8366, 8642, 8708, 8952], 14⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

theorem w150D6Samples0010Chunk01_first : w150D6Samples0010Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0010Chunk01_second : w150D6Samples0010Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0010Chunk01_third : w150D6Samples0010Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0010Chunk01_fourth : w150D6Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0010Chunk01_fifth : w150D6Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0010 : List (SampleRow 6) :=
  w150D6Samples0010Chunk01

theorem w150D6Samples0010_first {row : SampleRow 6} (h : row ∈ w150D6Samples0010) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0010.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0010, List.all_append, Bool.and_self,
      w150D6Samples0010Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0010_second {row : SampleRow 6} (h : row ∈ w150D6Samples0010) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0010.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0010, List.all_append, Bool.and_self,
      w150D6Samples0010Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0010_third {row : SampleRow 6} (h : row ∈ w150D6Samples0010) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0010.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0010, List.all_append, Bool.and_self,
      w150D6Samples0010Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0010_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0010) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0010.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0010, List.all_append, Bool.and_self,
      w150D6Samples0010Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0010_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0010) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0010.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0010, List.all_append, Bool.and_self,
      w150D6Samples0010Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0011Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8658, 9330, 9441, 9741, 10119, 10311], 16⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

theorem w150D6Samples0011Chunk01_first : w150D6Samples0011Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0011Chunk01_second : w150D6Samples0011Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0011Chunk01_third : w150D6Samples0011Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0011Chunk01_fourth : w150D6Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0011Chunk01_fifth : w150D6Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0011 : List (SampleRow 6) :=
  w150D6Samples0011Chunk01

theorem w150D6Samples0011_first {row : SampleRow 6} (h : row ∈ w150D6Samples0011) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0011.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0011, List.all_append, Bool.and_self,
      w150D6Samples0011Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0011_second {row : SampleRow 6} (h : row ∈ w150D6Samples0011) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0011.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0011, List.all_append, Bool.and_self,
      w150D6Samples0011Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0011_third {row : SampleRow 6} (h : row ∈ w150D6Samples0011) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0011.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0011, List.all_append, Bool.and_self,
      w150D6Samples0011Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0011_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0011) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0011.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0011, List.all_append, Bool.and_self,
      w150D6Samples0011Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0011_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0011) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0011.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0011, List.all_append, Bool.and_self,
      w150D6Samples0011Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0012Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8766, 9246, 9381, 9822, 10056, 10329], 16⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

theorem w150D6Samples0012Chunk01_first : w150D6Samples0012Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0012Chunk01_second : w150D6Samples0012Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0012Chunk01_third : w150D6Samples0012Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0012Chunk01_fourth : w150D6Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0012Chunk01_fifth : w150D6Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0012 : List (SampleRow 6) :=
  w150D6Samples0012Chunk01

theorem w150D6Samples0012_first {row : SampleRow 6} (h : row ∈ w150D6Samples0012) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0012.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0012, List.all_append, Bool.and_self,
      w150D6Samples0012Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0012_second {row : SampleRow 6} (h : row ∈ w150D6Samples0012) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0012.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0012, List.all_append, Bool.and_self,
      w150D6Samples0012Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0012_third {row : SampleRow 6} (h : row ∈ w150D6Samples0012) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0012.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0012, List.all_append, Bool.and_self,
      w150D6Samples0012Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0012_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0012) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0012.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0012, List.all_append, Bool.and_self,
      w150D6Samples0012Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0012_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0012) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0012.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0012, List.all_append, Bool.and_self,
      w150D6Samples0012Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0013Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8844, 9144, 9255, 9879, 10167, 10311], 16⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

theorem w150D6Samples0013Chunk01_first : w150D6Samples0013Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0013Chunk01_second : w150D6Samples0013Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0013Chunk01_third : w150D6Samples0013Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0013Chunk01_fourth : w150D6Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0013Chunk01_fifth : w150D6Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0013 : List (SampleRow 6) :=
  w150D6Samples0013Chunk01

theorem w150D6Samples0013_first {row : SampleRow 6} (h : row ∈ w150D6Samples0013) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0013.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0013, List.all_append, Bool.and_self,
      w150D6Samples0013Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0013_second {row : SampleRow 6} (h : row ∈ w150D6Samples0013) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0013.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0013, List.all_append, Bool.and_self,
      w150D6Samples0013Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0013_third {row : SampleRow 6} (h : row ∈ w150D6Samples0013) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0013.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0013, List.all_append, Bool.and_self,
      w150D6Samples0013Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0013_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0013) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0013.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0013, List.all_append, Bool.and_self,
      w150D6Samples0013Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0013_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0013) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0013.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0013, List.all_append, Bool.and_self,
      w150D6Samples0013Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
