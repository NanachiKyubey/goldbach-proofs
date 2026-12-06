import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0469Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7336, 8420, 9820, 10600, 10640, 10784], 16⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨18922976, 0⟩, ⟨192000032, 0⟩, ⟨422931998, 0⟩⟩⟩]

theorem w150D6Samples0469Chunk01_first : w150D6Samples0469Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0469Chunk01_second : w150D6Samples0469Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0469Chunk01_third : w150D6Samples0469Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0469Chunk01_fourth : w150D6Samples0469Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0469Chunk01_fifth : w150D6Samples0469Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0469 : List (SampleRow 6) :=
  w150D6Samples0469Chunk01

theorem w150D6Samples0469_first {row : SampleRow 6} (h : row ∈ w150D6Samples0469) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0469.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0469, List.all_append, Bool.and_self,
      w150D6Samples0469Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0469_second {row : SampleRow 6} (h : row ∈ w150D6Samples0469) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0469.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0469, List.all_append, Bool.and_self,
      w150D6Samples0469Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0469_third {row : SampleRow 6} (h : row ∈ w150D6Samples0469) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0469.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0469, List.all_append, Bool.and_self,
      w150D6Samples0469Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0469_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0469) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0469.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0469, List.all_append, Bool.and_self,
      w150D6Samples0469Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0469_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0469) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0469.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0469, List.all_append, Bool.and_self,
      w150D6Samples0469Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0470Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9200, 10450, 12230, 13256, 13376, 13488], 20⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨23538362, 0⟩, ⟨56000032, 0⟩, ⟨262959776, 0⟩⟩⟩]

theorem w150D6Samples0470Chunk01_first : w150D6Samples0470Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0470Chunk01_second : w150D6Samples0470Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0470Chunk01_third : w150D6Samples0470Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0470Chunk01_fourth : w150D6Samples0470Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0470Chunk01_fifth : w150D6Samples0470Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0470 : List (SampleRow 6) :=
  w150D6Samples0470Chunk01

theorem w150D6Samples0470_first {row : SampleRow 6} (h : row ∈ w150D6Samples0470) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0470.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0470, List.all_append, Bool.and_self,
      w150D6Samples0470Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0470_second {row : SampleRow 6} (h : row ∈ w150D6Samples0470) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0470.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0470, List.all_append, Bool.and_self,
      w150D6Samples0470Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0470_third {row : SampleRow 6} (h : row ∈ w150D6Samples0470) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0470.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0470, List.all_append, Bool.and_self,
      w150D6Samples0470Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0470_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0470) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0470.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0470, List.all_append, Bool.and_self,
      w150D6Samples0470Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0470_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0470) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0470.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0470, List.all_append, Bool.and_self,
      w150D6Samples0470Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0471Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10232, 11476, 13372, 14600, 14680, 14840], 22⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨28153748, 0⟩, ⟨0, 79999968⟩, ⟨102987554, 0⟩⟩⟩]

theorem w150D6Samples0471Chunk01_first : w150D6Samples0471Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0471Chunk01_second : w150D6Samples0471Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0471Chunk01_third : w150D6Samples0471Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0471Chunk01_fourth : w150D6Samples0471Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0471Chunk01_fifth : w150D6Samples0471Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0471 : List (SampleRow 6) :=
  w150D6Samples0471Chunk01

theorem w150D6Samples0471_first {row : SampleRow 6} (h : row ∈ w150D6Samples0471) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0471.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0471, List.all_append, Bool.and_self,
      w150D6Samples0471Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0471_second {row : SampleRow 6} (h : row ∈ w150D6Samples0471) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0471.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0471, List.all_append, Bool.and_self,
      w150D6Samples0471Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0471_third {row : SampleRow 6} (h : row ∈ w150D6Samples0471) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0471.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0471, List.all_append, Bool.and_self,
      w150D6Samples0471Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0471_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0471) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0471.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0471, List.all_append, Bool.and_self,
      w150D6Samples0471Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0471_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0471) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0471.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0471, List.all_append, Bool.and_self,
      w150D6Samples0471Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0472Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11352, 12462, 14442, 15936, 16032, 16176], 24⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨32769134, 0⟩, ⟨0, 79999968⟩, ⟨99030716, 0⟩⟩⟩]

theorem w150D6Samples0472Chunk01_first : w150D6Samples0472Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0472Chunk01_second : w150D6Samples0472Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0472Chunk01_third : w150D6Samples0472Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0472Chunk01_fourth : w150D6Samples0472Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0472Chunk01_fifth : w150D6Samples0472Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0472 : List (SampleRow 6) :=
  w150D6Samples0472Chunk01

theorem w150D6Samples0472_first {row : SampleRow 6} (h : row ∈ w150D6Samples0472) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0472.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0472, List.all_append, Bool.and_self,
      w150D6Samples0472Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0472_second {row : SampleRow 6} (h : row ∈ w150D6Samples0472) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0472.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0472, List.all_append, Bool.and_self,
      w150D6Samples0472Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0472_third {row : SampleRow 6} (h : row ∈ w150D6Samples0472) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0472.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0472, List.all_append, Bool.and_self,
      w150D6Samples0472Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0472_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0472) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0472.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0472, List.all_append, Bool.and_self,
      w150D6Samples0472Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0472_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0472) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0472.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0472, List.all_append, Bool.and_self,
      w150D6Samples0472Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0473Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4600, 4820, 6580, 6620, 6640, 6740], 10⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨15692208, 0⟩, ⟨165333364, 0⟩, ⟨426392254, 0⟩⟩⟩]

theorem w150D6Samples0473Chunk01_first : w150D6Samples0473Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0473Chunk01_second : w150D6Samples0473Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0473Chunk01_third : w150D6Samples0473Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0473Chunk01_fourth : w150D6Samples0473Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0473Chunk01_fifth : w150D6Samples0473Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0473 : List (SampleRow 6) :=
  w150D6Samples0473Chunk01

theorem w150D6Samples0473_first {row : SampleRow 6} (h : row ∈ w150D6Samples0473) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0473.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0473, List.all_append, Bool.and_self,
      w150D6Samples0473Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0473_second {row : SampleRow 6} (h : row ∈ w150D6Samples0473) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0473.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0473, List.all_append, Bool.and_self,
      w150D6Samples0473Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0473_third {row : SampleRow 6} (h : row ∈ w150D6Samples0473) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0473.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0473, List.all_append, Bool.and_self,
      w150D6Samples0473Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0473_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0473) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0473.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0473, List.all_append, Bool.and_self,
      w150D6Samples0473Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0473_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0473) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0473.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0473, List.all_append, Bool.and_self,
      w150D6Samples0473Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0474Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6464, 6676, 9200, 9268, 9352, 9440], 14⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨20307594, 0⟩, ⟨29333364, 0⟩, ⟨266420032, 0⟩⟩⟩]

theorem w150D6Samples0474Chunk01_first : w150D6Samples0474Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0474Chunk01_second : w150D6Samples0474Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0474Chunk01_third : w150D6Samples0474Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0474Chunk01_fourth : w150D6Samples0474Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0474Chunk01_fifth : w150D6Samples0474Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0474 : List (SampleRow 6) :=
  w150D6Samples0474Chunk01

theorem w150D6Samples0474_first {row : SampleRow 6} (h : row ∈ w150D6Samples0474) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0474.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0474, List.all_append, Bool.and_self,
      w150D6Samples0474Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0474_second {row : SampleRow 6} (h : row ∈ w150D6Samples0474) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0474.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0474, List.all_append, Bool.and_self,
      w150D6Samples0474Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0474_third {row : SampleRow 6} (h : row ∈ w150D6Samples0474) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0474.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0474, List.all_append, Bool.and_self,
      w150D6Samples0474Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0474_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0474) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0474.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0474, List.all_append, Bool.and_self,
      w150D6Samples0474Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0474_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0474) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0474.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0474, List.all_append, Bool.and_self,
      w150D6Samples0474Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
