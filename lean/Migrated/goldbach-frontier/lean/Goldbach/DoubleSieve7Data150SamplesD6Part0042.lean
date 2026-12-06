import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0179Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4849, 4900, 5002, 5580, 5784, 9885], 10⟩, ⟨⟨0, 85538568⟩, ⟨0, 192000000⟩, ⟨0, 55538556⟩, ⟨218000110, 0⟩, ⟨112631978, 0⟩⟩⟩]

theorem w150D6Samples0179Chunk01_first : w150D6Samples0179Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk01_second : w150D6Samples0179Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk01_third : w150D6Samples0179Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk01_fourth : w150D6Samples0179Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk01_fifth : w150D6Samples0179Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0179Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4815, 4985, 5291, 5546, 5818, 9545], 10⟩, ⟨⟨0, 84153948⟩, ⟨0, 192000000⟩, ⟨0, 25077018⟩, ⟨190000108, 0⟩, ⟨84058904, 0⟩⟩⟩]

theorem w150D6Samples0179Chunk02_first : w150D6Samples0179Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk02_second : w150D6Samples0179Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk02_third : w150D6Samples0179Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk02_fourth : w150D6Samples0179Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk02_fifth : w150D6Samples0179Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0179Chunk03 : List (SampleRow 6) := [
  ⟨⟨![7333, 7401, 7741, 8200, 8744, 14581], 15⟩, ⟨⟨0, 84615488⟩, ⟨0, 192000000⟩, ⟨0, 35230864⟩, ⟨199333442, 0⟩, ⟨93583262, 0⟩⟩⟩]

theorem w150D6Samples0179Chunk03_first : w150D6Samples0179Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk03_second : w150D6Samples0179Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk03_third : w150D6Samples0179Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk03_fourth : w150D6Samples0179Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0179Chunk03_fifth : w150D6Samples0179Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0179 : List (SampleRow 6) :=
  w150D6Samples0179Chunk01 ++ w150D6Samples0179Chunk02 ++ w150D6Samples0179Chunk03

theorem w150D6Samples0179_first {row : SampleRow 6} (h : row ∈ w150D6Samples0179) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0179.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0179, List.all_append, Bool.and_self,
      w150D6Samples0179Chunk01_first, w150D6Samples0179Chunk02_first, w150D6Samples0179Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0179_second {row : SampleRow 6} (h : row ∈ w150D6Samples0179) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0179.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0179, List.all_append, Bool.and_self,
      w150D6Samples0179Chunk01_second, w150D6Samples0179Chunk02_second, w150D6Samples0179Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0179_third {row : SampleRow 6} (h : row ∈ w150D6Samples0179) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0179.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0179, List.all_append, Bool.and_self,
      w150D6Samples0179Chunk01_third, w150D6Samples0179Chunk02_third, w150D6Samples0179Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0179_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0179) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0179.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0179, List.all_append, Bool.and_self,
      w150D6Samples0179Chunk01_fourth, w150D6Samples0179Chunk02_fourth, w150D6Samples0179Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0179_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0179) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0179.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0179, List.all_append, Bool.and_self,
      w150D6Samples0179Chunk01_fifth, w150D6Samples0179Chunk02_fifth, w150D6Samples0179Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0180Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4866, 4968, 5325, 5580, 5784, 9477], 10⟩, ⟨⟨0, 83692408⟩, ⟨0, 192000000⟩, ⟨0, 14923172⟩, ⟨180666774, 0⟩, ⟨74534546, 0⟩⟩⟩]

theorem w150D6Samples0180Chunk01_first : w150D6Samples0180Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk01_second : w150D6Samples0180Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk01_third : w150D6Samples0180Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk01_fourth : w150D6Samples0180Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk01_fifth : w150D6Samples0180Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0180Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4883, 5053, 5257, 5512, 5852, 9443], 10⟩, ⟨⟨0, 83692408⟩, ⟨0, 192000000⟩, ⟨0, 14923172⟩, ⟨180666774, 0⟩, ⟨74534546, 0⟩⟩⟩]

theorem w150D6Samples0180Chunk02_first : w150D6Samples0180Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk02_second : w150D6Samples0180Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk02_third : w150D6Samples0180Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk02_fourth : w150D6Samples0180Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk02_fifth : w150D6Samples0180Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0180Chunk03 : List (SampleRow 6) := [
  ⟨⟨![7908, 7976, 8214, 8673, 9387, 15442], 16⟩, ⟨⟨0, 84153948⟩, ⟨0, 192000000⟩, ⟨0, 25077018⟩, ⟨190000108, 0⟩, ⟨84058904, 0⟩⟩⟩]

theorem w150D6Samples0180Chunk03_first : w150D6Samples0180Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk03_second : w150D6Samples0180Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk03_third : w150D6Samples0180Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk03_fourth : w150D6Samples0180Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0180Chunk03_fifth : w150D6Samples0180Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0180 : List (SampleRow 6) :=
  w150D6Samples0180Chunk01 ++ w150D6Samples0180Chunk02 ++ w150D6Samples0180Chunk03

theorem w150D6Samples0180_first {row : SampleRow 6} (h : row ∈ w150D6Samples0180) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0180.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0180, List.all_append, Bool.and_self,
      w150D6Samples0180Chunk01_first, w150D6Samples0180Chunk02_first, w150D6Samples0180Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0180_second {row : SampleRow 6} (h : row ∈ w150D6Samples0180) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0180.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0180, List.all_append, Bool.and_self,
      w150D6Samples0180Chunk01_second, w150D6Samples0180Chunk02_second, w150D6Samples0180Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0180_third {row : SampleRow 6} (h : row ∈ w150D6Samples0180) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0180.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0180, List.all_append, Bool.and_self,
      w150D6Samples0180Chunk01_third, w150D6Samples0180Chunk02_third, w150D6Samples0180Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0180_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0180) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0180.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0180, List.all_append, Bool.and_self,
      w150D6Samples0180Chunk01_fourth, w150D6Samples0180Chunk02_fourth, w150D6Samples0180Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0180_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0180) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0180.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0180, List.all_append, Bool.and_self,
      w150D6Samples0180Chunk01_fifth, w150D6Samples0180Chunk02_fifth, w150D6Samples0180Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
