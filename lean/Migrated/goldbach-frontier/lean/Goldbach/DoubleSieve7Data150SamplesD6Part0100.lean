import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0429Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2838, 2889, 2991, 3501, 4563, 4818], 6⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 121307782⟩, ⟨166000118, 0⟩, ⟨121307638, 0⟩⟩⟩]

theorem w150D6Samples0429Chunk01_first : w150D6Samples0429Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk01_second : w150D6Samples0429Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk01_third : w150D6Samples0429Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk01_fourth : w150D6Samples0429Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk01_fifth : w150D6Samples0429Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0429Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4291, 4495, 4750, 5005, 6547, 7312], 9⟩, ⟨⟨0, 165384714⟩, ⟨0, 240000000⟩, ⟨0, 104230860⟩, ⟨158889006, 0⟩, ⟨106090974, 0⟩⟩⟩]

theorem w150D6Samples0429Chunk02_first : w150D6Samples0429Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk02_second : w150D6Samples0429Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk02_third : w150D6Samples0429Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk02_fourth : w150D6Samples0429Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk02_fifth : w150D6Samples0429Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0429Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4342, 4444, 4699, 4954, 6649, 7312], 9⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 114384706⟩, ⟨178889006, 0⟩, ⟨114384562, 0⟩⟩⟩]

theorem w150D6Samples0429Chunk03_first : w150D6Samples0429Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk03_second : w150D6Samples0429Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk03_third : w150D6Samples0429Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk03_fourth : w150D6Samples0429Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0429Chunk03_fifth : w150D6Samples0429Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0429 : List (SampleRow 6) :=
  w150D6Samples0429Chunk01 ++ w150D6Samples0429Chunk02 ++ w150D6Samples0429Chunk03

theorem w150D6Samples0429_first {row : SampleRow 6} (h : row ∈ w150D6Samples0429) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0429.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0429, List.all_append, Bool.and_self,
      w150D6Samples0429Chunk01_first, w150D6Samples0429Chunk02_first, w150D6Samples0429Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0429_second {row : SampleRow 6} (h : row ∈ w150D6Samples0429) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0429.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0429, List.all_append, Bool.and_self,
      w150D6Samples0429Chunk01_second, w150D6Samples0429Chunk02_second, w150D6Samples0429Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0429_third {row : SampleRow 6} (h : row ∈ w150D6Samples0429) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0429.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0429, List.all_append, Bool.and_self,
      w150D6Samples0429Chunk01_third, w150D6Samples0429Chunk02_third, w150D6Samples0429Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0429_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0429) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0429.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0429, List.all_append, Bool.and_self,
      w150D6Samples0429Chunk01_fourth, w150D6Samples0429Chunk02_fourth, w150D6Samples0429Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0429_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0429) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0429.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0429, List.all_append, Bool.and_self,
      w150D6Samples0429Chunk01_fifth, w150D6Samples0429Chunk02_fifth, w150D6Samples0429Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0430Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2821, 2974, 3110, 3535, 4342, 4818], 6⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 97538552⟩, ⟨132444562, 0⟩, ⟨101258924, 0⟩⟩⟩]

theorem w150D6Samples0430Chunk01_first : w150D6Samples0430Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk01_second : w150D6Samples0430Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk01_third : w150D6Samples0430Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk01_fourth : w150D6Samples0430Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk01_fifth : w150D6Samples0430Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0430Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2821, 2872, 3008, 3637, 4444, 4818], 6⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 101000090⟩, ⟨126000118, 0⟩, ⟨104720462, 0⟩⟩⟩]

theorem w150D6Samples0430Chunk02_first : w150D6Samples0430Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk02_second : w150D6Samples0430Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk02_third : w150D6Samples0430Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk02_fourth : w150D6Samples0430Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk02_fifth : w150D6Samples0430Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0430Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4342, 4444, 4784, 5107, 6445, 7278], 9⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 94077014⟩, ⟨138889006, 0⟩, ⟨97797386, 0⟩⟩⟩]

theorem w150D6Samples0430Chunk03_first : w150D6Samples0430Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk03_second : w150D6Samples0430Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk03_third : w150D6Samples0430Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk03_fourth : w150D6Samples0430Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0430Chunk03_fifth : w150D6Samples0430Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0430 : List (SampleRow 6) :=
  w150D6Samples0430Chunk01 ++ w150D6Samples0430Chunk02 ++ w150D6Samples0430Chunk03

theorem w150D6Samples0430_first {row : SampleRow 6} (h : row ∈ w150D6Samples0430) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0430.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0430, List.all_append, Bool.and_self,
      w150D6Samples0430Chunk01_first, w150D6Samples0430Chunk02_first, w150D6Samples0430Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0430_second {row : SampleRow 6} (h : row ∈ w150D6Samples0430) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0430.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0430, List.all_append, Bool.and_self,
      w150D6Samples0430Chunk01_second, w150D6Samples0430Chunk02_second, w150D6Samples0430Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0430_third {row : SampleRow 6} (h : row ∈ w150D6Samples0430) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0430.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0430, List.all_append, Bool.and_self,
      w150D6Samples0430Chunk01_third, w150D6Samples0430Chunk02_third, w150D6Samples0430Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0430_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0430) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0430.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0430, List.all_append, Bool.and_self,
      w150D6Samples0430Chunk01_fourth, w150D6Samples0430Chunk02_fourth, w150D6Samples0430Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0430_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0430) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0430.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0430, List.all_append, Bool.and_self,
      w150D6Samples0430Chunk01_fifth, w150D6Samples0430Chunk02_fifth, w150D6Samples0430Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
