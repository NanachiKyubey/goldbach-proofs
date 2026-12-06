import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0017Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7044, 7401, 7452, 7554, 8081, 8132, 8336], 15⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

theorem w150D7Samples0017Chunk01_first : w150D7Samples0017Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0017Chunk01_second : w150D7Samples0017Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0017Chunk01_third : w150D7Samples0017Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0017Chunk01_fourth : w150D7Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0017Chunk01_fifth : w150D7Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0017Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5101, 5458, 5526, 5594, 5798, 5849, 6274], 11⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

theorem w150D7Samples0017Chunk02_first : w150D7Samples0017Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0017Chunk02_second : w150D7Samples0017Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0017Chunk02_third : w150D7Samples0017Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0017Chunk02_fourth : w150D7Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0017Chunk02_fifth : w150D7Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0017 : List (SampleRow 7) :=
  w150D7Samples0017Chunk01 ++ w150D7Samples0017Chunk02

theorem w150D7Samples0017_first {row : SampleRow 7} (h : row ∈ w150D7Samples0017) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0017.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0017, List.all_append, Bool.and_self,
      w150D7Samples0017Chunk01_first, w150D7Samples0017Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0017_second {row : SampleRow 7} (h : row ∈ w150D7Samples0017) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0017.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0017, List.all_append, Bool.and_self,
      w150D7Samples0017Chunk01_second, w150D7Samples0017Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0017_third {row : SampleRow 7} (h : row ∈ w150D7Samples0017) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0017.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0017, List.all_append, Bool.and_self,
      w150D7Samples0017Chunk01_third, w150D7Samples0017Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0017_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0017) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0017.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0017, List.all_append, Bool.and_self,
      w150D7Samples0017Chunk01_fourth, w150D7Samples0017Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0017_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0017) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0017.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0017, List.all_append, Bool.and_self,
      w150D7Samples0017Chunk01_fifth, w150D7Samples0017Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0018Chunk01 : List (SampleRow 7) := [
  ⟨⟨![5050, 5407, 5475, 5645, 5849, 5900, 6274], 11⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

theorem w150D7Samples0018Chunk01_first : w150D7Samples0018Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0018Chunk01_second : w150D7Samples0018Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0018Chunk01_third : w150D7Samples0018Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0018Chunk01_fourth : w150D7Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0018Chunk01_fifth : w150D7Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0018Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5067, 5475, 5543, 5577, 5781, 5832, 6325], 11⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

theorem w150D7Samples0018Chunk02_first : w150D7Samples0018Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0018Chunk02_second : w150D7Samples0018Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0018Chunk02_third : w150D7Samples0018Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0018Chunk02_fourth : w150D7Samples0018Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0018Chunk02_fifth : w150D7Samples0018Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0018 : List (SampleRow 7) :=
  w150D7Samples0018Chunk01 ++ w150D7Samples0018Chunk02

theorem w150D7Samples0018_first {row : SampleRow 7} (h : row ∈ w150D7Samples0018) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0018.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0018, List.all_append, Bool.and_self,
      w150D7Samples0018Chunk01_first, w150D7Samples0018Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0018_second {row : SampleRow 7} (h : row ∈ w150D7Samples0018) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0018.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0018, List.all_append, Bool.and_self,
      w150D7Samples0018Chunk01_second, w150D7Samples0018Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0018_third {row : SampleRow 7} (h : row ∈ w150D7Samples0018) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0018.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0018, List.all_append, Bool.and_self,
      w150D7Samples0018Chunk01_third, w150D7Samples0018Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0018_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0018) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0018.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0018, List.all_append, Bool.and_self,
      w150D7Samples0018Chunk01_fourth, w150D7Samples0018Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0018_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0018) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0018.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0018, List.all_append, Bool.and_self,
      w150D7Samples0018Chunk01_fifth, w150D7Samples0018Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
