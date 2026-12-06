import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0011Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8701, 8820, 9075, 9211, 9466, 9721, 9806], 18⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

theorem w150D7Samples0011Chunk01_first : w150D7Samples0011Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0011Chunk01_second : w150D7Samples0011Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0011Chunk01_third : w150D7Samples0011Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0011Chunk01_fourth : w150D7Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0011Chunk01_fifth : w150D7Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0011Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8667, 8786, 9092, 9194, 9500, 9755, 9806], 18⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

theorem w150D7Samples0011Chunk02_first : w150D7Samples0011Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0011Chunk02_second : w150D7Samples0011Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0011Chunk02_third : w150D7Samples0011Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0011Chunk02_fourth : w150D7Samples0011Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0011Chunk02_fifth : w150D7Samples0011Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0011 : List (SampleRow 7) :=
  w150D7Samples0011Chunk01 ++ w150D7Samples0011Chunk02

theorem w150D7Samples0011_first {row : SampleRow 7} (h : row ∈ w150D7Samples0011) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0011.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0011, List.all_append, Bool.and_self,
      w150D7Samples0011Chunk01_first, w150D7Samples0011Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0011_second {row : SampleRow 7} (h : row ∈ w150D7Samples0011) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0011.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0011, List.all_append, Bool.and_self,
      w150D7Samples0011Chunk01_second, w150D7Samples0011Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0011_third {row : SampleRow 7} (h : row ∈ w150D7Samples0011) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0011.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0011, List.all_append, Bool.and_self,
      w150D7Samples0011Chunk01_third, w150D7Samples0011Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0011_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0011) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0011.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0011, List.all_append, Bool.and_self,
      w150D7Samples0011Chunk01_fourth, w150D7Samples0011Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0011_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0011) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0011.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0011, List.all_append, Bool.and_self,
      w150D7Samples0011Chunk01_fifth, w150D7Samples0011Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0012Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6724, 6843, 7166, 7200, 7251, 7506, 7710], 14⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

theorem w150D7Samples0012Chunk01_first : w150D7Samples0012Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0012Chunk01_second : w150D7Samples0012Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0012Chunk01_third : w150D7Samples0012Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0012Chunk01_fourth : w150D7Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0012Chunk01_fifth : w150D7Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0012Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6673, 6792, 7115, 7251, 7302, 7557, 7710], 14⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

theorem w150D7Samples0012Chunk02_first : w150D7Samples0012Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0012Chunk02_second : w150D7Samples0012Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0012Chunk02_third : w150D7Samples0012Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0012Chunk02_fourth : w150D7Samples0012Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0012Chunk02_fifth : w150D7Samples0012Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0012 : List (SampleRow 7) :=
  w150D7Samples0012Chunk01 ++ w150D7Samples0012Chunk02

theorem w150D7Samples0012_first {row : SampleRow 7} (h : row ∈ w150D7Samples0012) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0012.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0012, List.all_append, Bool.and_self,
      w150D7Samples0012Chunk01_first, w150D7Samples0012Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0012_second {row : SampleRow 7} (h : row ∈ w150D7Samples0012) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0012.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0012, List.all_append, Bool.and_self,
      w150D7Samples0012Chunk01_second, w150D7Samples0012Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0012_third {row : SampleRow 7} (h : row ∈ w150D7Samples0012) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0012.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0012, List.all_append, Bool.and_self,
      w150D7Samples0012Chunk01_third, w150D7Samples0012Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0012_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0012) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0012.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0012, List.all_append, Bool.and_self,
      w150D7Samples0012Chunk01_fourth, w150D7Samples0012Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0012_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0012) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0012.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0012, List.all_append, Bool.and_self,
      w150D7Samples0012Chunk01_fifth, w150D7Samples0012Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
