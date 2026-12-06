import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0039Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14343, 14547, 14819, 14921, 16145, 16247, 16978], 30⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

theorem w150D7Samples0039Chunk01_first : w150D7Samples0039Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0039Chunk01_second : w150D7Samples0039Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0039Chunk01_third : w150D7Samples0039Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0039Chunk01_fourth : w150D7Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0039Chunk01_fifth : w150D7Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0039 : List (SampleRow 7) :=
  w150D7Samples0039Chunk01

theorem w150D7Samples0039_first {row : SampleRow 7} (h : row ∈ w150D7Samples0039) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0039.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0039, List.all_append, Bool.and_self,
      w150D7Samples0039Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0039_second {row : SampleRow 7} (h : row ∈ w150D7Samples0039) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0039.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0039, List.all_append, Bool.and_self,
      w150D7Samples0039Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0039_third {row : SampleRow 7} (h : row ∈ w150D7Samples0039) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0039.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0039, List.all_append, Bool.and_self,
      w150D7Samples0039Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0039_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0039) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0039.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0039, List.all_append, Bool.and_self,
      w150D7Samples0039Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0039_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0039) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0039.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0039, List.all_append, Bool.and_self,
      w150D7Samples0039Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0040Chunk01 : List (SampleRow 7) := [
  ⟨⟨![15847, 16051, 16340, 16629, 17241, 17717, 18975], 33⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

theorem w150D7Samples0040Chunk01_first : w150D7Samples0040Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0040Chunk01_second : w150D7Samples0040Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0040Chunk01_third : w150D7Samples0040Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0040Chunk01_fourth : w150D7Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0040Chunk01_fifth : w150D7Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0040 : List (SampleRow 7) :=
  w150D7Samples0040Chunk01

theorem w150D7Samples0040_first {row : SampleRow 7} (h : row ∈ w150D7Samples0040) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0040.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0040, List.all_append, Bool.and_self,
      w150D7Samples0040Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0040_second {row : SampleRow 7} (h : row ∈ w150D7Samples0040) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0040.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0040, List.all_append, Bool.and_self,
      w150D7Samples0040Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0040_third {row : SampleRow 7} (h : row ∈ w150D7Samples0040) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0040.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0040, List.all_append, Bool.and_self,
      w150D7Samples0040Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0040_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0040) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0040.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0040, List.all_append, Bool.and_self,
      w150D7Samples0040Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0040_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0040) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0040.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0040, List.all_append, Bool.and_self,
      w150D7Samples0040Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0041Chunk01 : List (SampleRow 7) := [
  ⟨⟨![12822, 13026, 13315, 13706, 14284, 14556, 15491], 27⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

theorem w150D7Samples0041Chunk01_first : w150D7Samples0041Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0041Chunk01_second : w150D7Samples0041Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0041Chunk01_third : w150D7Samples0041Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0041Chunk01_fourth : w150D7Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0041Chunk01_fifth : w150D7Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0041 : List (SampleRow 7) :=
  w150D7Samples0041Chunk01

theorem w150D7Samples0041_first {row : SampleRow 7} (h : row ∈ w150D7Samples0041) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0041.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0041, List.all_append, Bool.and_self,
      w150D7Samples0041Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0041_second {row : SampleRow 7} (h : row ∈ w150D7Samples0041) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0041.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0041, List.all_append, Bool.and_self,
      w150D7Samples0041Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0041_third {row : SampleRow 7} (h : row ∈ w150D7Samples0041) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0041.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0041, List.all_append, Bool.and_self,
      w150D7Samples0041Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0041_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0041) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0041.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0041, List.all_append, Bool.and_self,
      w150D7Samples0041Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0041_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0041) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0041.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0041, List.all_append, Bool.and_self,
      w150D7Samples0041Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
