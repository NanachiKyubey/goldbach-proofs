import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0034Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6503, 6758, 6996, 7098, 7472, 7591, 7982], 14⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

theorem w150D7Samples0034Chunk01_first : w150D7Samples0034Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0034Chunk01_second : w150D7Samples0034Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0034Chunk01_third : w150D7Samples0034Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0034Chunk01_fourth : w150D7Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0034Chunk01_fifth : w150D7Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0034Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7078, 7367, 7418, 7520, 8081, 8166, 8370], 15⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

theorem w150D7Samples0034Chunk02_first : w150D7Samples0034Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0034Chunk02_second : w150D7Samples0034Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0034Chunk02_third : w150D7Samples0034Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0034Chunk02_fourth : w150D7Samples0034Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0034Chunk02_fifth : w150D7Samples0034Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0034 : List (SampleRow 7) :=
  w150D7Samples0034Chunk01 ++ w150D7Samples0034Chunk02

theorem w150D7Samples0034_first {row : SampleRow 7} (h : row ∈ w150D7Samples0034) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0034.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0034, List.all_append, Bool.and_self,
      w150D7Samples0034Chunk01_first, w150D7Samples0034Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0034_second {row : SampleRow 7} (h : row ∈ w150D7Samples0034) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0034.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0034, List.all_append, Bool.and_self,
      w150D7Samples0034Chunk01_second, w150D7Samples0034Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0034_third {row : SampleRow 7} (h : row ∈ w150D7Samples0034) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0034.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0034, List.all_append, Bool.and_self,
      w150D7Samples0034Chunk01_third, w150D7Samples0034Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0034_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0034) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0034.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0034, List.all_append, Bool.and_self,
      w150D7Samples0034Chunk01_fourth, w150D7Samples0034Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0034_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0034) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0034.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0034, List.all_append, Bool.and_self,
      w150D7Samples0034Chunk01_fifth, w150D7Samples0034Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0035Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10525, 10814, 10882, 11154, 11358, 11817, 12650], 22⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

theorem w150D7Samples0035Chunk01_first : w150D7Samples0035Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0035Chunk01_second : w150D7Samples0035Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0035Chunk01_third : w150D7Samples0035Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0035Chunk01_fourth : w150D7Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0035Chunk01_fifth : w150D7Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0035 : List (SampleRow 7) :=
  w150D7Samples0035Chunk01

theorem w150D7Samples0035_first {row : SampleRow 7} (h : row ∈ w150D7Samples0035) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0035.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0035, List.all_append, Bool.and_self,
      w150D7Samples0035Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0035_second {row : SampleRow 7} (h : row ∈ w150D7Samples0035) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0035.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0035, List.all_append, Bool.and_self,
      w150D7Samples0035Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0035_third {row : SampleRow 7} (h : row ∈ w150D7Samples0035) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0035.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0035, List.all_append, Bool.and_self,
      w150D7Samples0035Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0035_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0035) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0035.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0035, List.all_append, Bool.and_self,
      w150D7Samples0035Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0035_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0035) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0035.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0035, List.all_append, Bool.and_self,
      w150D7Samples0035Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
