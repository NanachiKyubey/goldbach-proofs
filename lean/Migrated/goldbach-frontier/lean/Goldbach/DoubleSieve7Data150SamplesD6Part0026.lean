import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0122Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2762, 3127, 3205, 3817, 3895, 4794], 6⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 74615488⟩, ⟨108666782, 0⟩, ⟨87769590, 0⟩⟩⟩]

theorem w150D6Samples0122Chunk01_first : w150D6Samples0122Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0122Chunk01_second : w150D6Samples0122Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0122Chunk01_third : w150D6Samples0122Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0122Chunk01_fourth : w150D6Samples0122Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0122Chunk01_fifth : w150D6Samples0122Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0122 : List (SampleRow 6) :=
  w150D6Samples0122Chunk01

theorem w150D6Samples0122_first {row : SampleRow 6} (h : row ∈ w150D6Samples0122) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0122.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0122, List.all_append, Bool.and_self,
      w150D6Samples0122Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0122_second {row : SampleRow 6} (h : row ∈ w150D6Samples0122) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0122.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0122, List.all_append, Bool.and_self,
      w150D6Samples0122Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0122_third {row : SampleRow 6} (h : row ∈ w150D6Samples0122) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0122.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0122, List.all_append, Bool.and_self,
      w150D6Samples0122Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0122_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0122) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0122.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0122, List.all_append, Bool.and_self,
      w150D6Samples0122Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0122_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0122) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0122.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0122, List.all_append, Bool.and_self,
      w150D6Samples0122Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0123Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6533, 7126, 7831, 8707, 8953, 11250], 14⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 69692412⟩, ⟨111333448, 0⟩, ⟨81243094, 0⟩⟩⟩]

theorem w150D6Samples0123Chunk01_first : w150D6Samples0123Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0123Chunk01_second : w150D6Samples0123Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0123Chunk01_third : w150D6Samples0123Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0123Chunk01_fourth : w150D6Samples0123Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0123Chunk01_fifth : w150D6Samples0123Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0123 : List (SampleRow 6) :=
  w150D6Samples0123Chunk01

theorem w150D6Samples0123_first {row : SampleRow 6} (h : row ∈ w150D6Samples0123) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0123.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0123, List.all_append, Bool.and_self,
      w150D6Samples0123Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0123_second {row : SampleRow 6} (h : row ∈ w150D6Samples0123) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0123.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0123, List.all_append, Bool.and_self,
      w150D6Samples0123Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0123_third {row : SampleRow 6} (h : row ∈ w150D6Samples0123) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0123.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0123, List.all_append, Bool.and_self,
      w150D6Samples0123Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0123_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0123) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0123.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0123, List.all_append, Bool.and_self,
      w150D6Samples0123Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0123_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0123) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0123.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0123, List.all_append, Bool.and_self,
      w150D6Samples0123Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0124Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9856, 10899, 11163, 12821, 13115, 17746], 21⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 64769336⟩, ⟨114000114, 0⟩, ⟨74716598, 0⟩⟩⟩]

theorem w150D6Samples0124Chunk01_first : w150D6Samples0124Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0124Chunk01_second : w150D6Samples0124Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0124Chunk01_third : w150D6Samples0124Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0124Chunk01_fourth : w150D6Samples0124Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0124Chunk01_fifth : w150D6Samples0124Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0124 : List (SampleRow 6) :=
  w150D6Samples0124Chunk01

theorem w150D6Samples0124_first {row : SampleRow 6} (h : row ∈ w150D6Samples0124) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0124.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0124, List.all_append, Bool.and_self,
      w150D6Samples0124Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0124_second {row : SampleRow 6} (h : row ∈ w150D6Samples0124) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0124.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0124, List.all_append, Bool.and_self,
      w150D6Samples0124Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0124_third {row : SampleRow 6} (h : row ∈ w150D6Samples0124) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0124.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0124, List.all_append, Bool.and_self,
      w150D6Samples0124Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0124_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0124) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0124.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0124, List.all_append, Bool.and_self,
      w150D6Samples0124Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0124_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0124) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0124.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0124, List.all_append, Bool.and_self,
      w150D6Samples0124Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0125Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5712, 6279, 6963, 7224, 7524, 9498], 12⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 59538566⟩, ⟨94000114, 0⟩, ⟨71718736, 0⟩⟩⟩]

theorem w150D6Samples0125Chunk01_first : w150D6Samples0125Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0125Chunk01_second : w150D6Samples0125Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0125Chunk01_third : w150D6Samples0125Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0125Chunk01_fourth : w150D6Samples0125Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0125Chunk01_fifth : w150D6Samples0125Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0125 : List (SampleRow 6) :=
  w150D6Samples0125Chunk01

theorem w150D6Samples0125_first {row : SampleRow 6} (h : row ∈ w150D6Samples0125) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0125.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0125, List.all_append, Bool.and_self,
      w150D6Samples0125Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0125_second {row : SampleRow 6} (h : row ∈ w150D6Samples0125) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0125.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0125, List.all_append, Bool.and_self,
      w150D6Samples0125Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0125_third {row : SampleRow 6} (h : row ∈ w150D6Samples0125) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0125.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0125, List.all_append, Bool.and_self,
      w150D6Samples0125Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0125_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0125) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0125.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0125, List.all_append, Bool.and_self,
      w150D6Samples0125Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0125_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0125) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0125.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0125, List.all_append, Bool.and_self,
      w150D6Samples0125Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0126Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10205, 11342, 11825, 12322, 12658, 17248], 21⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 54615490⟩, ⟨96666780, 0⟩, ⟨65192240, 0⟩⟩⟩]

theorem w150D6Samples0126Chunk01_first : w150D6Samples0126Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0126Chunk01_second : w150D6Samples0126Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0126Chunk01_third : w150D6Samples0126Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0126Chunk01_fourth : w150D6Samples0126Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0126Chunk01_fifth : w150D6Samples0126Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0126 : List (SampleRow 6) :=
  w150D6Samples0126Chunk01

theorem w150D6Samples0126_first {row : SampleRow 6} (h : row ∈ w150D6Samples0126) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0126.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0126, List.all_append, Bool.and_self,
      w150D6Samples0126Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0126_second {row : SampleRow 6} (h : row ∈ w150D6Samples0126) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0126.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0126, List.all_append, Bool.and_self,
      w150D6Samples0126Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0126_third {row : SampleRow 6} (h : row ∈ w150D6Samples0126) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0126.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0126, List.all_append, Bool.and_self,
      w150D6Samples0126Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0126_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0126) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0126.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0126, List.all_append, Bool.and_self,
      w150D6Samples0126Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0126_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0126) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0126.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0126, List.all_append, Bool.and_self,
      w150D6Samples0126Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0127Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4626, 5373, 5841, 5928, 6318, 7914], 10⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 66461642⟩, ⟨80000116, 0⟩, ⟨76526428, 0⟩⟩⟩]

theorem w150D6Samples0127Chunk01_first : w150D6Samples0127Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0127Chunk01_second : w150D6Samples0127Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0127Chunk01_third : w150D6Samples0127Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0127Chunk01_fourth : w150D6Samples0127Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0127Chunk01_fifth : w150D6Samples0127Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0127 : List (SampleRow 6) :=
  w150D6Samples0127Chunk01

theorem w150D6Samples0127_first {row : SampleRow 6} (h : row ∈ w150D6Samples0127) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0127.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0127, List.all_append, Bool.and_self,
      w150D6Samples0127Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0127_second {row : SampleRow 6} (h : row ∈ w150D6Samples0127) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0127.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0127, List.all_append, Bool.and_self,
      w150D6Samples0127Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0127_third {row : SampleRow 6} (h : row ∈ w150D6Samples0127) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0127.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0127, List.all_append, Bool.and_self,
      w150D6Samples0127Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0127_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0127) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0127.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0127, List.all_append, Bool.and_self,
      w150D6Samples0127Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0127_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0127) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0127.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0127, List.all_append, Bool.and_self,
      w150D6Samples0127Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
