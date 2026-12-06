import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0036Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7990, 8279, 8347, 8721, 8925, 9180, 9758], 17⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

theorem w150D7Samples0036Chunk01_first : w150D7Samples0036Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0036Chunk01_second : w150D7Samples0036Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0036Chunk01_third : w150D7Samples0036Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0036Chunk01_fourth : w150D7Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0036Chunk01_fifth : w150D7Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0036Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7095, 7435, 7503, 7537, 7741, 7996, 8693], 15⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

theorem w150D7Samples0036Chunk02_first : w150D7Samples0036Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0036Chunk02_second : w150D7Samples0036Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0036Chunk02_third : w150D7Samples0036Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0036Chunk02_fourth : w150D7Samples0036Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0036Chunk02_fifth : w150D7Samples0036Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0036 : List (SampleRow 7) :=
  w150D7Samples0036Chunk01 ++ w150D7Samples0036Chunk02

theorem w150D7Samples0036_first {row : SampleRow 7} (h : row ∈ w150D7Samples0036) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0036.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0036, List.all_append, Bool.and_self,
      w150D7Samples0036Chunk01_first, w150D7Samples0036Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0036_second {row : SampleRow 7} (h : row ∈ w150D7Samples0036) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0036.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0036, List.all_append, Bool.and_self,
      w150D7Samples0036Chunk01_second, w150D7Samples0036Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0036_third {row : SampleRow 7} (h : row ∈ w150D7Samples0036) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0036.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0036, List.all_append, Bool.and_self,
      w150D7Samples0036Chunk01_third, w150D7Samples0036Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0036_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0036) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0036.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0036, List.all_append, Bool.and_self,
      w150D7Samples0036Chunk01_fourth, w150D7Samples0036Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0036_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0036) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0036.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0036, List.all_append, Bool.and_self,
      w150D7Samples0036Chunk01_fifth, w150D7Samples0036Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0037Chunk01 : List (SampleRow 7) := [
  ⟨⟨![21761, 21965, 22186, 22475, 23733, 24243, 25637], 45⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

theorem w150D7Samples0037Chunk01_first : w150D7Samples0037Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0037Chunk01_second : w150D7Samples0037Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0037Chunk01_third : w150D7Samples0037Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0037Chunk01_fourth : w150D7Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0037Chunk01_fifth : w150D7Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0037 : List (SampleRow 7) :=
  w150D7Samples0037Chunk01

theorem w150D7Samples0037_first {row : SampleRow 7} (h : row ∈ w150D7Samples0037) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0037.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0037, List.all_append, Bool.and_self,
      w150D7Samples0037Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0037_second {row : SampleRow 7} (h : row ∈ w150D7Samples0037) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0037.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0037, List.all_append, Bool.and_self,
      w150D7Samples0037Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0037_third {row : SampleRow 7} (h : row ∈ w150D7Samples0037) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0037.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0037, List.all_append, Bool.and_self,
      w150D7Samples0037Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0037_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0037) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0037.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0037, List.all_append, Bool.and_self,
      w150D7Samples0037Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0037_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0037) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0037.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0037, List.all_append, Bool.and_self,
      w150D7Samples0037Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0038Chunk01 : List (SampleRow 7) := [
  ⟨⟨![18736, 18940, 19161, 19552, 20776, 21082, 22153], 39⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

theorem w150D7Samples0038Chunk01_first : w150D7Samples0038Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0038Chunk01_second : w150D7Samples0038Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0038Chunk01_third : w150D7Samples0038Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0038Chunk01_fourth : w150D7Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0038Chunk01_fifth : w150D7Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0038 : List (SampleRow 7) :=
  w150D7Samples0038Chunk01

theorem w150D7Samples0038_first {row : SampleRow 7} (h : row ∈ w150D7Samples0038) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0038.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0038, List.all_append, Bool.and_self,
      w150D7Samples0038Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0038_second {row : SampleRow 7} (h : row ∈ w150D7Samples0038) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0038.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0038, List.all_append, Bool.and_self,
      w150D7Samples0038Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0038_third {row : SampleRow 7} (h : row ∈ w150D7Samples0038) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0038.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0038, List.all_append, Bool.and_self,
      w150D7Samples0038Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0038_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0038) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0038.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0038, List.all_append, Bool.and_self,
      w150D7Samples0038Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0038_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0038) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0038.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0038, List.all_append, Bool.and_self,
      w150D7Samples0038Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
