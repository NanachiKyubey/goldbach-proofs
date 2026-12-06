import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0523Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4576, 4592, 6066, 6616, 6776, 7374], 10⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 387230850⟩, ⟨356444534, 0⟩, ⟨419028392, 0⟩⟩⟩]

theorem w150D6Samples0523Chunk01_first : w150D6Samples0523Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0523Chunk01_second : w150D6Samples0523Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0523Chunk01_third : w150D6Samples0523Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0523Chunk01_fourth : w150D6Samples0523Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0523Chunk01_fifth : w150D6Samples0523Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0523Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4592, 5090, 6054, 6616, 6776, 6872], 10⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨0, 234538542⟩, ⟨78888978, 0⟩, ⟨255008736, 0⟩⟩⟩]

theorem w150D6Samples0523Chunk02_first : w150D6Samples0523Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0523Chunk02_second : w150D6Samples0523Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0523Chunk02_third : w150D6Samples0523Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0523Chunk02_fourth : w150D6Samples0523Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0523Chunk02_fifth : w150D6Samples0523Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0523 : List (SampleRow 6) :=
  w150D6Samples0523Chunk01 ++ w150D6Samples0523Chunk02

theorem w150D6Samples0523_first {row : SampleRow 6} (h : row ∈ w150D6Samples0523) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0523.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0523, List.all_append, Bool.and_self,
      w150D6Samples0523Chunk01_first, w150D6Samples0523Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0523_second {row : SampleRow 6} (h : row ∈ w150D6Samples0523) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0523.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0523, List.all_append, Bool.and_self,
      w150D6Samples0523Chunk01_second, w150D6Samples0523Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0523_third {row : SampleRow 6} (h : row ∈ w150D6Samples0523) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0523.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0523, List.all_append, Bool.and_self,
      w150D6Samples0523Chunk01_third, w150D6Samples0523Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0523_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0523) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0523.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0523, List.all_append, Bool.and_self,
      w150D6Samples0523Chunk01_fourth, w150D6Samples0523Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0523_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0523) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0523.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0523, List.all_append, Bool.and_self,
      w150D6Samples0523Chunk01_fifth, w150D6Samples0523Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0524Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12628, 13404, 14956, 17308, 17606, 17698], 26⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨0, 92000080⟩, ⟨0, 53333244⟩, ⟨99556386, 0⟩⟩⟩]

theorem w150D6Samples0524Chunk01_first : w150D6Samples0524Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0524Chunk01_second : w150D6Samples0524Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0524Chunk01_third : w150D6Samples0524Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0524Chunk01_fourth : w150D6Samples0524Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0524Chunk01_fifth : w150D6Samples0524Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0524 : List (SampleRow 6) :=
  w150D6Samples0524Chunk01

theorem w150D6Samples0524_first {row : SampleRow 6} (h : row ∈ w150D6Samples0524) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0524.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0524, List.all_append, Bool.and_self,
      w150D6Samples0524Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0524_second {row : SampleRow 6} (h : row ∈ w150D6Samples0524) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0524.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0524, List.all_append, Bool.and_self,
      w150D6Samples0524Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0524_third {row : SampleRow 6} (h : row ∈ w150D6Samples0524) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0524.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0524, List.all_append, Bool.and_self,
      w150D6Samples0524Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0524_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0524) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0524.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0524, List.all_append, Bool.and_self,
      w150D6Samples0524Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0524_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0524) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0524.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0524, List.all_append, Bool.and_self,
      w150D6Samples0524Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0525Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2752, 2760, 3928, 3968, 4064, 4128], 6⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨0, 377077004⟩, ⟨211111200, 0⟩, ⟨410461086, 0⟩⟩⟩]

theorem w150D6Samples0525Chunk01_first : w150D6Samples0525Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0525Chunk01_second : w150D6Samples0525Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0525Chunk01_third : w150D6Samples0525Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0525Chunk01_fourth : w150D6Samples0525Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0525Chunk01_fifth : w150D6Samples0525Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0525Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4576, 5138, 6102, 6616, 6776, 6792], 10⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 375077004⟩, ⟨199111200, 0⟩, ⟨410877966, 0⟩⟩⟩]

theorem w150D6Samples0525Chunk02_first : w150D6Samples0525Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0525Chunk02_second : w150D6Samples0525Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0525Chunk02_third : w150D6Samples0525Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0525Chunk02_fourth : w150D6Samples0525Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0525Chunk02_fifth : w150D6Samples0525Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0525 : List (SampleRow 6) :=
  w150D6Samples0525Chunk01 ++ w150D6Samples0525Chunk02

theorem w150D6Samples0525_first {row : SampleRow 6} (h : row ∈ w150D6Samples0525) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0525.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0525, List.all_append, Bool.and_self,
      w150D6Samples0525Chunk01_first, w150D6Samples0525Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0525_second {row : SampleRow 6} (h : row ∈ w150D6Samples0525) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0525.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0525, List.all_append, Bool.and_self,
      w150D6Samples0525Chunk01_second, w150D6Samples0525Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0525_third {row : SampleRow 6} (h : row ∈ w150D6Samples0525) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0525.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0525, List.all_append, Bool.and_self,
      w150D6Samples0525Chunk01_third, w150D6Samples0525Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0525_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0525) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0525.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0525, List.all_append, Bool.and_self,
      w150D6Samples0525Chunk01_fourth, w150D6Samples0525Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0525_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0525) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0525.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0525, List.all_append, Bool.and_self,
      w150D6Samples0525Chunk01_fifth, w150D6Samples0525Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0526Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6416, 7158, 8514, 9272, 9480, 9560], 14⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 232538542⟩, ⟨66888978, 0⟩, ⟨255425616, 0⟩⟩⟩]

theorem w150D6Samples0526Chunk01_first : w150D6Samples0526Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0526Chunk01_second : w150D6Samples0526Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0526Chunk01_third : w150D6Samples0526Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0526Chunk01_fourth : w150D6Samples0526Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0526Chunk01_fifth : w150D6Samples0526Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0526 : List (SampleRow 6) :=
  w150D6Samples0526Chunk01

theorem w150D6Samples0526_first {row : SampleRow 6} (h : row ∈ w150D6Samples0526) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0526.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0526, List.all_append, Bool.and_self,
      w150D6Samples0526Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0526_second {row : SampleRow 6} (h : row ∈ w150D6Samples0526) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0526.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0526, List.all_append, Bool.and_self,
      w150D6Samples0526Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0526_third {row : SampleRow 6} (h : row ∈ w150D6Samples0526) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0526.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0526, List.all_append, Bool.and_self,
      w150D6Samples0526Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0526_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0526) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0526.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0526, List.all_append, Bool.and_self,
      w150D6Samples0526Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0526_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0526) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0526.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0526, List.all_append, Bool.and_self,
      w150D6Samples0526Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
