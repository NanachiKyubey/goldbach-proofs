import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0426Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3336, 3368, 3376, 3384, 4064, 4072], 6⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨49333470, 0⟩, ⟨93082004, 0⟩⟩⟩]

theorem w150D6Samples0426Chunk01_first : w150D6Samples0426Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk01_second : w150D6Samples0426Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk01_third : w150D6Samples0426Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk01_fourth : w150D6Samples0426Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk01_fifth : w150D6Samples0426Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0426Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3344, 3360, 3368, 3384, 4064, 4080], 6⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨49333470, 0⟩, ⟨93082004, 0⟩⟩⟩]

theorem w150D6Samples0426Chunk02_first : w150D6Samples0426Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk02_second : w150D6Samples0426Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk02_third : w150D6Samples0426Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk02_fourth : w150D6Samples0426Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk02_fifth : w150D6Samples0426Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0426Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3348, 3356, 3364, 3396, 4064, 4072], 6⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨49333470, 0⟩, ⟨93082004, 0⟩⟩⟩]

theorem w150D6Samples0426Chunk03_first : w150D6Samples0426Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk03_second : w150D6Samples0426Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk03_third : w150D6Samples0426Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk03_fourth : w150D6Samples0426Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk03_fifth : w150D6Samples0426Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0426Chunk04 : List (SampleRow 6) := [
  ⟨⟨![3348, 3356, 3368, 3376, 4064, 4088], 6⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨49333470, 0⟩, ⟨93082004, 0⟩⟩⟩]

theorem w150D6Samples0426Chunk04_first : w150D6Samples0426Chunk04.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk04_second : w150D6Samples0426Chunk04.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk04_third : w150D6Samples0426Chunk04.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk04_fourth : w150D6Samples0426Chunk04.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0426Chunk04_fifth : w150D6Samples0426Chunk04.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0426 : List (SampleRow 6) :=
  w150D6Samples0426Chunk01 ++ w150D6Samples0426Chunk02 ++ w150D6Samples0426Chunk03 ++ w150D6Samples0426Chunk04

theorem w150D6Samples0426_first {row : SampleRow 6} (h : row ∈ w150D6Samples0426) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0426.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0426, List.all_append, Bool.and_self,
      w150D6Samples0426Chunk01_first, w150D6Samples0426Chunk02_first, w150D6Samples0426Chunk03_first, w150D6Samples0426Chunk04_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0426_second {row : SampleRow 6} (h : row ∈ w150D6Samples0426) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0426.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0426, List.all_append, Bool.and_self,
      w150D6Samples0426Chunk01_second, w150D6Samples0426Chunk02_second, w150D6Samples0426Chunk03_second, w150D6Samples0426Chunk04_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0426_third {row : SampleRow 6} (h : row ∈ w150D6Samples0426) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0426.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0426, List.all_append, Bool.and_self,
      w150D6Samples0426Chunk01_third, w150D6Samples0426Chunk02_third, w150D6Samples0426Chunk03_third, w150D6Samples0426Chunk04_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0426_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0426) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0426.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0426, List.all_append, Bool.and_self,
      w150D6Samples0426Chunk01_fourth, w150D6Samples0426Chunk02_fourth, w150D6Samples0426Chunk03_fourth, w150D6Samples0426Chunk04_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0426_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0426) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0426.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0426, List.all_append, Bool.and_self,
      w150D6Samples0426Chunk01_fifth, w150D6Samples0426Chunk02_fifth, w150D6Samples0426Chunk03_fifth, w150D6Samples0426Chunk04_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
