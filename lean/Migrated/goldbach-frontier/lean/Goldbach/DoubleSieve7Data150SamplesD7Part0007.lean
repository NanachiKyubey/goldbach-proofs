import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0013Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6639, 6758, 7132, 7234, 7336, 7591, 7710], 14⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

theorem w150D7Samples0013Chunk01_first : w150D7Samples0013Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0013Chunk01_second : w150D7Samples0013Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0013Chunk01_third : w150D7Samples0013Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0013Chunk01_fourth : w150D7Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0013Chunk01_fifth : w150D7Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0013Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6132, 6251, 6642, 6744, 6795, 7084, 7152], 13⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

theorem w150D7Samples0013Chunk02_first : w150D7Samples0013Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0013Chunk02_second : w150D7Samples0013Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0013Chunk02_third : w150D7Samples0013Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0013Chunk02_fourth : w150D7Samples0013Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0013Chunk02_fifth : w150D7Samples0013Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0013 : List (SampleRow 7) :=
  w150D7Samples0013Chunk01 ++ w150D7Samples0013Chunk02

theorem w150D7Samples0013_first {row : SampleRow 7} (h : row ∈ w150D7Samples0013) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0013.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0013, List.all_append, Bool.and_self,
      w150D7Samples0013Chunk01_first, w150D7Samples0013Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0013_second {row : SampleRow 7} (h : row ∈ w150D7Samples0013) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0013.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0013, List.all_append, Bool.and_self,
      w150D7Samples0013Chunk01_second, w150D7Samples0013Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0013_third {row : SampleRow 7} (h : row ∈ w150D7Samples0013) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0013.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0013, List.all_append, Bool.and_self,
      w150D7Samples0013Chunk01_third, w150D7Samples0013Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0013_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0013) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0013.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0013, List.all_append, Bool.and_self,
      w150D7Samples0013Chunk01_fourth, w150D7Samples0013Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0013_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0013) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0013.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0013, List.all_append, Bool.and_self,
      w150D7Samples0013Chunk01_fifth, w150D7Samples0013Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0014Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7636, 7959, 8010, 8044, 8503, 8554, 8894], 16⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

theorem w150D7Samples0014Chunk01_first : w150D7Samples0014Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0014Chunk01_second : w150D7Samples0014Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0014Chunk01_third : w150D7Samples0014Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0014Chunk01_fourth : w150D7Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0014Chunk01_fifth : w150D7Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0014Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7585, 7908, 7959, 8095, 8554, 8605, 8894], 16⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

theorem w150D7Samples0014Chunk02_first : w150D7Samples0014Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0014Chunk02_second : w150D7Samples0014Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0014Chunk02_third : w150D7Samples0014Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0014Chunk02_fourth : w150D7Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0014Chunk02_fifth : w150D7Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0014 : List (SampleRow 7) :=
  w150D7Samples0014Chunk01 ++ w150D7Samples0014Chunk02

theorem w150D7Samples0014_first {row : SampleRow 7} (h : row ∈ w150D7Samples0014) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0014.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0014, List.all_append, Bool.and_self,
      w150D7Samples0014Chunk01_first, w150D7Samples0014Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0014_second {row : SampleRow 7} (h : row ∈ w150D7Samples0014) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0014.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0014, List.all_append, Bool.and_self,
      w150D7Samples0014Chunk01_second, w150D7Samples0014Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0014_third {row : SampleRow 7} (h : row ∈ w150D7Samples0014) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0014.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0014, List.all_append, Bool.and_self,
      w150D7Samples0014Chunk01_third, w150D7Samples0014Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0014_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0014) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0014.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0014, List.all_append, Bool.and_self,
      w150D7Samples0014Chunk01_fourth, w150D7Samples0014Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0014_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0014) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0014.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0014, List.all_append, Bool.and_self,
      w150D7Samples0014Chunk01_fifth, w150D7Samples0014Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
