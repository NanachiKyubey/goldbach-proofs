import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0042Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8429, 8633, 8973, 9075, 9653, 9721, 10316], 18⟩, ⟨⟨0, 279538786⟩, ⟨0, 384000000⟩, ⟨0, 112461792⟩, ⟨750000314, 0⟩, ⟨203867732, 0⟩⟩⟩]

theorem w150D7Samples0042Chunk01_first : w150D7Samples0042Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0042Chunk01_second : w150D7Samples0042Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0042Chunk01_third : w150D7Samples0042Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0042Chunk01_fourth : w150D7Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0042Chunk01_fifth : w150D7Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0042Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10018, 10256, 10307, 10409, 11378, 11412, 11820], 21⟩, ⟨⟨0, 279538786⟩, ⟨0, 384000000⟩, ⟨0, 112461792⟩, ⟨750000314, 0⟩, ⟨203867732, 0⟩⟩⟩]

theorem w150D7Samples0042Chunk02_first : w150D7Samples0042Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0042Chunk02_second : w150D7Samples0042Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0042Chunk02_third : w150D7Samples0042Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0042Chunk02_fourth : w150D7Samples0042Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0042Chunk02_fifth : w150D7Samples0042Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0042 : List (SampleRow 7) :=
  w150D7Samples0042Chunk01 ++ w150D7Samples0042Chunk02

theorem w150D7Samples0042_first {row : SampleRow 7} (h : row ∈ w150D7Samples0042) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0042.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0042, List.all_append, Bool.and_self,
      w150D7Samples0042Chunk01_first, w150D7Samples0042Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0042_second {row : SampleRow 7} (h : row ∈ w150D7Samples0042) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0042.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0042, List.all_append, Bool.and_self,
      w150D7Samples0042Chunk01_second, w150D7Samples0042Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0042_third {row : SampleRow 7} (h : row ∈ w150D7Samples0042) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0042.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0042, List.all_append, Bool.and_self,
      w150D7Samples0042Chunk01_third, w150D7Samples0042Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0042_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0042) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0042.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0042, List.all_append, Bool.and_self,
      w150D7Samples0042Chunk01_fourth, w150D7Samples0042Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0042_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0042) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0042.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0042, List.all_append, Bool.and_self,
      w150D7Samples0042Chunk01_fifth, w150D7Samples0042Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0043Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11522, 11760, 11828, 12151, 12440, 12848, 13851], 24⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

theorem w150D7Samples0043Chunk01_first : w150D7Samples0043Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0043Chunk01_second : w150D7Samples0043Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0043Chunk01_third : w150D7Samples0043Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0043Chunk01_fourth : w150D7Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0043Chunk01_fifth : w150D7Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0043 : List (SampleRow 7) :=
  w150D7Samples0043Chunk01

theorem w150D7Samples0043_first {row : SampleRow 7} (h : row ∈ w150D7Samples0043) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0043.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0043, List.all_append, Bool.and_self,
      w150D7Samples0043Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0043_second {row : SampleRow 7} (h : row ∈ w150D7Samples0043) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0043.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0043, List.all_append, Bool.and_self,
      w150D7Samples0043Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0043_third {row : SampleRow 7} (h : row ∈ w150D7Samples0043) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0043.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0043, List.all_append, Bool.and_self,
      w150D7Samples0043Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0043_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0043) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0043.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0043, List.all_append, Bool.and_self,
      w150D7Samples0043Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0043_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0043) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0043.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0043, List.all_append, Bool.and_self,
      w150D7Samples0043Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
