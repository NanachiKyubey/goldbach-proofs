import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0007Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6707, 6775, 7132, 7268, 7319, 7523, 7676], 14⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

theorem w150D7Samples0007Chunk01_first : w150D7Samples0007Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0007Chunk01_second : w150D7Samples0007Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0007Chunk01_third : w150D7Samples0007Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0007Chunk01_fourth : w150D7Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0007Chunk01_fifth : w150D7Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0007Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6673, 6741, 7149, 7251, 7353, 7557, 7676], 14⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

theorem w150D7Samples0007Chunk02_first : w150D7Samples0007Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0007Chunk02_second : w150D7Samples0007Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0007Chunk02_third : w150D7Samples0007Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0007Chunk02_fourth : w150D7Samples0007Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0007Chunk02_fifth : w150D7Samples0007Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0007 : List (SampleRow 7) :=
  w150D7Samples0007Chunk01 ++ w150D7Samples0007Chunk02

theorem w150D7Samples0007_first {row : SampleRow 7} (h : row ∈ w150D7Samples0007) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0007.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0007, List.all_append, Bool.and_self,
      w150D7Samples0007Chunk01_first, w150D7Samples0007Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0007_second {row : SampleRow 7} (h : row ∈ w150D7Samples0007) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0007.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0007, List.all_append, Bool.and_self,
      w150D7Samples0007Chunk01_second, w150D7Samples0007Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0007_third {row : SampleRow 7} (h : row ∈ w150D7Samples0007) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0007.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0007, List.all_append, Bool.and_self,
      w150D7Samples0007Chunk01_third, w150D7Samples0007Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0007_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0007) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0007.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0007, List.all_append, Bool.and_self,
      w150D7Samples0007Chunk01_fourth, w150D7Samples0007Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0007_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0007) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0007.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0007, List.all_append, Bool.and_self,
      w150D7Samples0007Chunk01_fifth, w150D7Samples0007Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0008Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6166, 6234, 6659, 6761, 6812, 7050, 7118], 13⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

theorem w150D7Samples0008Chunk01_first : w150D7Samples0008Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0008Chunk01_second : w150D7Samples0008Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0008Chunk01_third : w150D7Samples0008Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0008Chunk01_fourth : w150D7Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0008Chunk01_fifth : w150D7Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0008Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5050, 5118, 5747, 5849, 5900, 5934, 6002], 11⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

theorem w150D7Samples0008Chunk02_first : w150D7Samples0008Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0008Chunk02_second : w150D7Samples0008Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0008Chunk02_third : w150D7Samples0008Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0008Chunk02_fourth : w150D7Samples0008Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0008Chunk02_fifth : w150D7Samples0008Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0008 : List (SampleRow 7) :=
  w150D7Samples0008Chunk01 ++ w150D7Samples0008Chunk02

theorem w150D7Samples0008_first {row : SampleRow 7} (h : row ∈ w150D7Samples0008) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0008.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0008, List.all_append, Bool.and_self,
      w150D7Samples0008Chunk01_first, w150D7Samples0008Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0008_second {row : SampleRow 7} (h : row ∈ w150D7Samples0008) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0008.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0008, List.all_append, Bool.and_self,
      w150D7Samples0008Chunk01_second, w150D7Samples0008Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0008_third {row : SampleRow 7} (h : row ∈ w150D7Samples0008) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0008.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0008, List.all_append, Bool.and_self,
      w150D7Samples0008Chunk01_third, w150D7Samples0008Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0008_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0008) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0008.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0008, List.all_append, Bool.and_self,
      w150D7Samples0008Chunk01_fourth, w150D7Samples0008Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0008_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0008) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0008.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0008, List.all_append, Bool.and_self,
      w150D7Samples0008Chunk01_fifth, w150D7Samples0008Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
