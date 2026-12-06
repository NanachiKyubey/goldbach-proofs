import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0057Chunk01 : List (SampleRow 7) := [
  ⟨⟨![5050, 5339, 5390, 5492, 5849, 6138, 6342], 11⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

theorem w150D7Samples0057Chunk01_first : w150D7Samples0057Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0057Chunk01_second : w150D7Samples0057Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0057Chunk01_third : w150D7Samples0057Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0057Chunk01_fourth : w150D7Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0057Chunk01_fifth : w150D7Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0057Chunk02 : List (SampleRow 7) := [
  ⟨⟨![9984, 10273, 10341, 10579, 10783, 11446, 12194], 21⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

theorem w150D7Samples0057Chunk02_first : w150D7Samples0057Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0057Chunk02_second : w150D7Samples0057Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0057Chunk02_third : w150D7Samples0057Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0057Chunk02_fourth : w150D7Samples0057Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0057Chunk02_fifth : w150D7Samples0057Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0057 : List (SampleRow 7) :=
  w150D7Samples0057Chunk01 ++ w150D7Samples0057Chunk02

theorem w150D7Samples0057_first {row : SampleRow 7} (h : row ∈ w150D7Samples0057) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0057.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0057, List.all_append, Bool.and_self,
      w150D7Samples0057Chunk01_first, w150D7Samples0057Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0057_second {row : SampleRow 7} (h : row ∈ w150D7Samples0057) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0057.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0057, List.all_append, Bool.and_self,
      w150D7Samples0057Chunk01_second, w150D7Samples0057Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0057_third {row : SampleRow 7} (h : row ∈ w150D7Samples0057) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0057.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0057, List.all_append, Bool.and_self,
      w150D7Samples0057Chunk01_third, w150D7Samples0057Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0057_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0057) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0057.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0057, List.all_append, Bool.and_self,
      w150D7Samples0057Chunk01_fourth, w150D7Samples0057Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0057_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0057) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0057.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0057, List.all_append, Bool.and_self,
      w150D7Samples0057Chunk01_fifth, w150D7Samples0057Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0058Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7956, 8245, 8313, 8653, 8857, 9316, 9860], 17⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

theorem w150D7Samples0058Chunk01_first : w150D7Samples0058Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0058Chunk01_second : w150D7Samples0058Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0058Chunk01_third : w150D7Samples0058Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0058Chunk01_fourth : w150D7Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0058Chunk01_fifth : w150D7Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0058Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7044, 7384, 7452, 7486, 7690, 8149, 8795], 15⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

theorem w150D7Samples0058Chunk02_first : w150D7Samples0058Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0058Chunk02_second : w150D7Samples0058Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0058Chunk02_third : w150D7Samples0058Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0058Chunk02_fourth : w150D7Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0058Chunk02_fifth : w150D7Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0058 : List (SampleRow 7) :=
  w150D7Samples0058Chunk01 ++ w150D7Samples0058Chunk02

theorem w150D7Samples0058_first {row : SampleRow 7} (h : row ∈ w150D7Samples0058) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0058.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0058, List.all_append, Bool.and_self,
      w150D7Samples0058Chunk01_first, w150D7Samples0058Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0058_second {row : SampleRow 7} (h : row ∈ w150D7Samples0058) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0058.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0058, List.all_append, Bool.and_self,
      w150D7Samples0058Chunk01_second, w150D7Samples0058Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0058_third {row : SampleRow 7} (h : row ∈ w150D7Samples0058) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0058.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0058, List.all_append, Bool.and_self,
      w150D7Samples0058Chunk01_third, w150D7Samples0058Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0058_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0058) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0058.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0058, List.all_append, Bool.and_self,
      w150D7Samples0058Chunk01_fourth, w150D7Samples0058Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0058_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0058) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0058.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0058, List.all_append, Bool.and_self,
      w150D7Samples0058Chunk01_fifth, w150D7Samples0058Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
