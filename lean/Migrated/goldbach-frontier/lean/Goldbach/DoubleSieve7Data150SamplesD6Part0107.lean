import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0454Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5688, 5712, 6120, 7728, 8136, 9816], 12⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 90846244⟩, ⟨90889010, 0⟩, ⟨96458926, 0⟩⟩⟩]

theorem w150D6Samples0454Chunk01_first : w150D6Samples0454Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0454Chunk01_second : w150D6Samples0454Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0454Chunk01_third : w150D6Samples0454Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0454Chunk01_fourth : w150D6Samples0454Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0454Chunk01_fifth : w150D6Samples0454Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0454 : List (SampleRow 6) :=
  w150D6Samples0454Chunk01

theorem w150D6Samples0454_first {row : SampleRow 6} (h : row ∈ w150D6Samples0454) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0454.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0454, List.all_append, Bool.and_self,
      w150D6Samples0454Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0454_second {row : SampleRow 6} (h : row ∈ w150D6Samples0454) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0454.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0454, List.all_append, Bool.and_self,
      w150D6Samples0454Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0454_third {row : SampleRow 6} (h : row ∈ w150D6Samples0454) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0454.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0454, List.all_append, Bool.and_self,
      w150D6Samples0454Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0454_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0454) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0454.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0454, List.all_append, Bool.and_self,
      w150D6Samples0454Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0454_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0454) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0454.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0454, List.all_append, Bool.and_self,
      w150D6Samples0454Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0455Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4823, 4839, 4855, 6353, 6776, 8354], 10⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 87384706⟩, ⟨97333454, 0⟩, ⟨92997388, 0⟩⟩⟩]

theorem w150D6Samples0455Chunk01_first : w150D6Samples0455Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0455Chunk01_second : w150D6Samples0455Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0455Chunk01_third : w150D6Samples0455Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0455Chunk01_fourth : w150D6Samples0455Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0455Chunk01_fifth : w150D6Samples0455Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0455 : List (SampleRow 6) :=
  w150D6Samples0455Chunk01

theorem w150D6Samples0455_first {row : SampleRow 6} (h : row ∈ w150D6Samples0455) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0455.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0455, List.all_append, Bool.and_self,
      w150D6Samples0455Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0455_second {row : SampleRow 6} (h : row ∈ w150D6Samples0455) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0455.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0455, List.all_append, Bool.and_self,
      w150D6Samples0455Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0455_third {row : SampleRow 6} (h : row ∈ w150D6Samples0455) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0455.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0455, List.all_append, Bool.and_self,
      w150D6Samples0455Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0455_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0455) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0455.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0455, List.all_append, Bool.and_self,
      w150D6Samples0455Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0455_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0455) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0455.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0455, List.all_append, Bool.and_self,
      w150D6Samples0455Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0456Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10213, 10657, 10935, 11491, 15972, 19932], 22⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 42102642⟩, ⟨149333450, 0⟩, ⟨85987128, 0⟩⟩⟩]

theorem w150D6Samples0456Chunk01_first : w150D6Samples0456Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0456Chunk01_second : w150D6Samples0456Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0456Chunk01_third : w150D6Samples0456Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0456Chunk01_fourth : w150D6Samples0456Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0456Chunk01_fifth : w150D6Samples0456Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0456 : List (SampleRow 6) :=
  w150D6Samples0456Chunk01

theorem w150D6Samples0456_first {row : SampleRow 6} (h : row ∈ w150D6Samples0456) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0456.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0456, List.all_append, Bool.and_self,
      w150D6Samples0456Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0456_second {row : SampleRow 6} (h : row ∈ w150D6Samples0456) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0456.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0456, List.all_append, Bool.and_self,
      w150D6Samples0456Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0456_third {row : SampleRow 6} (h : row ∈ w150D6Samples0456) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0456.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0456, List.all_append, Bool.and_self,
      w150D6Samples0456Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0456_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0456) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0456.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0456, List.all_append, Bool.and_self,
      w150D6Samples0456Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0456_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0456) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0456.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0456, List.all_append, Bool.and_self,
      w150D6Samples0456Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0457Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9249, 9549, 9725, 10077, 14266, 19134], 20⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 42102642⟩, ⟨149333450, 0⟩, ⟨85987128, 0⟩⟩⟩]

theorem w150D6Samples0457Chunk01_first : w150D6Samples0457Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0457Chunk01_second : w150D6Samples0457Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0457Chunk01_third : w150D6Samples0457Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0457Chunk01_fourth : w150D6Samples0457Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0457Chunk01_fifth : w150D6Samples0457Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0457Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4147, 4233, 4276, 4362, 6170, 9212], 9⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 42102642⟩, ⟨149333450, 0⟩, ⟨85987128, 0⟩⟩⟩]

theorem w150D6Samples0457Chunk02_first : w150D6Samples0457Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0457Chunk02_second : w150D6Samples0457Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0457Chunk02_third : w150D6Samples0457Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0457Chunk02_fourth : w150D6Samples0457Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0457Chunk02_fifth : w150D6Samples0457Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0457 : List (SampleRow 6) :=
  w150D6Samples0457Chunk01 ++ w150D6Samples0457Chunk02

theorem w150D6Samples0457_first {row : SampleRow 6} (h : row ∈ w150D6Samples0457) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0457.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0457, List.all_append, Bool.and_self,
      w150D6Samples0457Chunk01_first, w150D6Samples0457Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0457_second {row : SampleRow 6} (h : row ∈ w150D6Samples0457) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0457.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0457, List.all_append, Bool.and_self,
      w150D6Samples0457Chunk01_second, w150D6Samples0457Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0457_third {row : SampleRow 6} (h : row ∈ w150D6Samples0457) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0457.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0457, List.all_append, Bool.and_self,
      w150D6Samples0457Chunk01_third, w150D6Samples0457Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0457_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0457) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0457.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0457, List.all_append, Bool.and_self,
      w150D6Samples0457Chunk01_fourth, w150D6Samples0457Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0457_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0457) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0457.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0457, List.all_append, Bool.and_self,
      w150D6Samples0457Chunk01_fifth, w150D6Samples0457Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
