import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0192Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3328, 3379, 3532, 3566, 4195, 7200], 7⟩, ⟨⟨0, 57000106⟩, ⟨0, 144000000⟩, ⟨0, 1948812⟩, ⟨209333440, 0⟩, ⟨65955058, 0⟩⟩⟩]

theorem w150D6Samples0192Chunk01_first : w150D6Samples0192Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk01_second : w150D6Samples0192Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk01_third : w150D6Samples0192Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk01_fourth : w150D6Samples0192Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk01_fifth : w150D6Samples0192Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0192Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4900, 4968, 5002, 5206, 5461, 10463], 10⟩, ⟨⟨0, 59307806⟩, ⟨0, 144000000⟩, ⟨0, 52718042⟩, ⟨256000110, 0⟩, ⟨113576848, 0⟩⟩⟩]

theorem w150D6Samples0192Chunk02_first : w150D6Samples0192Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk02_second : w150D6Samples0192Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk02_third : w150D6Samples0192Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk02_fourth : w150D6Samples0192Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk02_fifth : w150D6Samples0192Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0192Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3362, 3413, 3464, 3498, 4263, 7200], 7⟩, ⟨⟨0, 56538566⟩, ⟨0, 144000000⟩, ⟨8205034, 0⟩, ⟨200000106, 0⟩, ⟨56430700, 0⟩⟩⟩]

theorem w150D6Samples0192Chunk03_first : w150D6Samples0192Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk03_second : w150D6Samples0192Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk03_third : w150D6Samples0192Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk03_fourth : w150D6Samples0192Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk03_fifth : w150D6Samples0192Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0192Chunk04 : List (SampleRow 6) := [
  ⟨⟨![4764, 4883, 4985, 5342, 5546, 10480], 10⟩, ⟨⟨0, 38615496⟩, ⟨0, 96000000⟩, ⟨0, 6051374⟩, ⟨233333442, 0⟩, ⟨71707620, 0⟩⟩⟩]

theorem w150D6Samples0192Chunk04_first : w150D6Samples0192Chunk04.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk04_second : w150D6Samples0192Chunk04.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk04_third : w150D6Samples0192Chunk04.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk04_fourth : w150D6Samples0192Chunk04.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0192Chunk04_fifth : w150D6Samples0192Chunk04.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0192 : List (SampleRow 6) :=
  w150D6Samples0192Chunk01 ++ w150D6Samples0192Chunk02 ++ w150D6Samples0192Chunk03 ++ w150D6Samples0192Chunk04

theorem w150D6Samples0192_first {row : SampleRow 6} (h : row ∈ w150D6Samples0192) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0192.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0192, List.all_append, Bool.and_self,
      w150D6Samples0192Chunk01_first, w150D6Samples0192Chunk02_first, w150D6Samples0192Chunk03_first, w150D6Samples0192Chunk04_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0192_second {row : SampleRow 6} (h : row ∈ w150D6Samples0192) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0192.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0192, List.all_append, Bool.and_self,
      w150D6Samples0192Chunk01_second, w150D6Samples0192Chunk02_second, w150D6Samples0192Chunk03_second, w150D6Samples0192Chunk04_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0192_third {row : SampleRow 6} (h : row ∈ w150D6Samples0192) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0192.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0192, List.all_append, Bool.and_self,
      w150D6Samples0192Chunk01_third, w150D6Samples0192Chunk02_third, w150D6Samples0192Chunk03_third, w150D6Samples0192Chunk04_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0192_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0192) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0192.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0192, List.all_append, Bool.and_self,
      w150D6Samples0192Chunk01_fourth, w150D6Samples0192Chunk02_fourth, w150D6Samples0192Chunk03_fourth, w150D6Samples0192Chunk04_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0192_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0192) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0192.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0192, List.all_append, Bool.and_self,
      w150D6Samples0192Chunk01_fifth, w150D6Samples0192Chunk02_fifth, w150D6Samples0192Chunk03_fifth, w150D6Samples0192Chunk04_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
