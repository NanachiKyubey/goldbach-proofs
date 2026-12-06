import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0293Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8568, 8676, 9288, 11628, 11988, 14652], 18⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 92615484⟩, ⟨78000074, 0⟩, ⟨95250586, 0⟩⟩⟩]

theorem w150D6Samples0293Chunk01_first : w150D6Samples0293Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0293Chunk01_second : w150D6Samples0293Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0293Chunk01_third : w150D6Samples0293Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0293Chunk01_fourth : w150D6Samples0293Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0293Chunk01_fifth : w150D6Samples0293Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0293 : List (SampleRow 6) :=
  w150D6Samples0293Chunk01

theorem w150D6Samples0293_first {row : SampleRow 6} (h : row ∈ w150D6Samples0293) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0293.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0293, List.all_append, Bool.and_self,
      w150D6Samples0293Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0293_second {row : SampleRow 6} (h : row ∈ w150D6Samples0293) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0293.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0293, List.all_append, Bool.and_self,
      w150D6Samples0293Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0293_third {row : SampleRow 6} (h : row ∈ w150D6Samples0293) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0293.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0293, List.all_append, Bool.and_self,
      w150D6Samples0293Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0293_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0293) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0293.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0293, List.all_append, Bool.and_self,
      w150D6Samples0293Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0293_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0293) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0293.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0293, List.all_append, Bool.and_self,
      w150D6Samples0293Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0294Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9118, 9196, 9280, 12162, 12636, 16008], 19⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 88307792⟩, ⟨78000074, 0⟩, ⟨88307638, 0⟩⟩⟩]

theorem w150D6Samples0294Chunk01_first : w150D6Samples0294Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0294Chunk01_second : w150D6Samples0294Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0294Chunk01_third : w150D6Samples0294Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0294Chunk01_fourth : w150D6Samples0294Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0294Chunk01_fifth : w150D6Samples0294Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0294 : List (SampleRow 6) :=
  w150D6Samples0294Chunk01

theorem w150D6Samples0294_first {row : SampleRow 6} (h : row ∈ w150D6Samples0294) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0294.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0294, List.all_append, Bool.and_self,
      w150D6Samples0294Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0294_second {row : SampleRow 6} (h : row ∈ w150D6Samples0294) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0294.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0294, List.all_append, Bool.and_self,
      w150D6Samples0294Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0294_third {row : SampleRow 6} (h : row ∈ w150D6Samples0294) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0294.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0294, List.all_append, Bool.and_self,
      w150D6Samples0294Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0294_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0294) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0294.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0294, List.all_append, Bool.and_self,
      w150D6Samples0294Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0294_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0294) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0294.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0294, List.all_append, Bool.and_self,
      w150D6Samples0294Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0295Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5508, 5796, 6174, 6930, 7956, 10836], 12⟩, ⟨⟨0, 122923160⟩, ⟨0, 192000000⟩, ⟨0, 51384704⟩, ⟨138666740, 0⟩, ⟨98663410, 0⟩⟩⟩]

theorem w150D6Samples0295Chunk01_first : w150D6Samples0295Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0295Chunk01_second : w150D6Samples0295Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0295Chunk01_third : w150D6Samples0295Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0295Chunk01_fourth : w150D6Samples0295Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0295Chunk01_fifth : w150D6Samples0295Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0295 : List (SampleRow 6) :=
  w150D6Samples0295Chunk01

theorem w150D6Samples0295_first {row : SampleRow 6} (h : row ∈ w150D6Samples0295) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0295.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0295, List.all_append, Bool.and_self,
      w150D6Samples0295Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0295_second {row : SampleRow 6} (h : row ∈ w150D6Samples0295) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0295.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0295, List.all_append, Bool.and_self,
      w150D6Samples0295Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0295_third {row : SampleRow 6} (h : row ∈ w150D6Samples0295) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0295.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0295, List.all_append, Bool.and_self,
      w150D6Samples0295Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0295_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0295) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0295.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0295, List.all_append, Bool.and_self,
      w150D6Samples0295Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0295_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0295) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0295.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0295, List.all_append, Bool.and_self,
      w150D6Samples0295Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0296Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5664, 5856, 6144, 6720, 7968, 10848], 12⟩, ⟨⟨0, 123384700⟩, ⟨0, 192000000⟩, ⟨0, 61538550⟩, ⟨148000074, 0⟩, ⟨107687128, 0⟩⟩⟩]

theorem w150D6Samples0296Chunk01_first : w150D6Samples0296Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0296Chunk01_second : w150D6Samples0296Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0296Chunk01_third : w150D6Samples0296Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0296Chunk01_fourth : w150D6Samples0296Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0296Chunk01_fifth : w150D6Samples0296Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0296 : List (SampleRow 6) :=
  w150D6Samples0296Chunk01

theorem w150D6Samples0296_first {row : SampleRow 6} (h : row ∈ w150D6Samples0296) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0296.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0296, List.all_append, Bool.and_self,
      w150D6Samples0296Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0296_second {row : SampleRow 6} (h : row ∈ w150D6Samples0296) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0296.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0296, List.all_append, Bool.and_self,
      w150D6Samples0296Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0296_third {row : SampleRow 6} (h : row ∈ w150D6Samples0296) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0296.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0296, List.all_append, Bool.and_self,
      w150D6Samples0296Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0296_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0296) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0296.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0296, List.all_append, Bool.and_self,
      w150D6Samples0296Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0296_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0296) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0296.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0296, List.all_append, Bool.and_self,
      w150D6Samples0296Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0297Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4596, 4620, 5100, 6036, 6624, 9024], 10⟩, ⟨⟨0, 122461620⟩, ⟨0, 192000000⟩, ⟨0, 41230858⟩, ⟨129333406, 0⟩, ⟨89639692, 0⟩⟩⟩]

theorem w150D6Samples0297Chunk01_first : w150D6Samples0297Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0297Chunk01_second : w150D6Samples0297Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0297Chunk01_third : w150D6Samples0297Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0297Chunk01_fourth : w150D6Samples0297Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0297Chunk01_fifth : w150D6Samples0297Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0297Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2760, 2772, 2778, 3906, 3972, 5412], 6⟩, ⟨⟨0, 122000080⟩, ⟨0, 192000000⟩, ⟨0, 31077012⟩, ⟨120000072, 0⟩, ⟨80615974, 0⟩⟩⟩]

theorem w150D6Samples0297Chunk02_first : w150D6Samples0297Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0297Chunk02_second : w150D6Samples0297Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0297Chunk02_third : w150D6Samples0297Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0297Chunk02_fourth : w150D6Samples0297Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0297Chunk02_fifth : w150D6Samples0297Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0297 : List (SampleRow 6) :=
  w150D6Samples0297Chunk01 ++ w150D6Samples0297Chunk02

theorem w150D6Samples0297_first {row : SampleRow 6} (h : row ∈ w150D6Samples0297) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0297.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0297, List.all_append, Bool.and_self,
      w150D6Samples0297Chunk01_first, w150D6Samples0297Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0297_second {row : SampleRow 6} (h : row ∈ w150D6Samples0297) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0297.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0297, List.all_append, Bool.and_self,
      w150D6Samples0297Chunk01_second, w150D6Samples0297Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0297_third {row : SampleRow 6} (h : row ∈ w150D6Samples0297) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0297.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0297, List.all_append, Bool.and_self,
      w150D6Samples0297Chunk01_third, w150D6Samples0297Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0297_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0297) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0297.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0297, List.all_append, Bool.and_self,
      w150D6Samples0297Chunk01_fourth, w150D6Samples0297Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0297_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0297) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0297.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0297, List.all_append, Bool.and_self,
      w150D6Samples0297Chunk01_fifth, w150D6Samples0297Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
