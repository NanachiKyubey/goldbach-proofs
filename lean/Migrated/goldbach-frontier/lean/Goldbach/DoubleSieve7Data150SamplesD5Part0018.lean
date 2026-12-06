import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0082Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5688, 6012, 6660, 10872, 13968], 12⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![3732, 3858, 4110, 7248, 9852], 8⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨22000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![3127, 3229, 3348, 5897, 5999], 6⟩, ⟨⟨23384590, 0⟩, ⟨0, 0⟩, ⟨0, 9384642⟩, ⟨16666700, 0⟩, ⟨32769216, 0⟩⟩⟩]

theorem w150D5Samples0082Chunk01_first : w150D5Samples0082Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0082Chunk01_second : w150D5Samples0082Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0082Chunk01_third : w150D5Samples0082Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0082Chunk01_fourth : w150D5Samples0082Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0082Chunk01_fifth : w150D5Samples0082Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0082Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2552, 2654, 2875, 4883, 5036], 5⟩, ⟨⟨18769206, 0⟩, ⟨0, 0⟩, ⟨153820, 0⟩, ⟨16666700, 0⟩, ⟨23217934, 0⟩⟩⟩]

theorem w150D5Samples0082Chunk02_first : w150D5Samples0082Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0082Chunk02_second : w150D5Samples0082Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0082Chunk02_third : w150D5Samples0082Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0082Chunk02_fourth : w150D5Samples0082Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0082Chunk02_fifth : w150D5Samples0082Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0082 : List (SampleRow 5) :=
  w150D5Samples0082Chunk01 ++ w150D5Samples0082Chunk02

theorem w150D5Samples0082_first {row : SampleRow 5} (h : row ∈ w150D5Samples0082) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0082.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0082, List.all_append, Bool.and_self,
      w150D5Samples0082Chunk01_first, w150D5Samples0082Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0082_second {row : SampleRow 5} (h : row ∈ w150D5Samples0082) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0082.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0082, List.all_append, Bool.and_self,
      w150D5Samples0082Chunk01_second, w150D5Samples0082Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0082_third {row : SampleRow 5} (h : row ∈ w150D5Samples0082) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0082.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0082, List.all_append, Bool.and_self,
      w150D5Samples0082Chunk01_third, w150D5Samples0082Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0082_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0082) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0082.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0082, List.all_append, Bool.and_self,
      w150D5Samples0082Chunk01_fourth, w150D5Samples0082Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0082_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0082) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0082.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0082, List.all_append, Bool.and_self,
      w150D5Samples0082Chunk01_fifth, w150D5Samples0082Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0083Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2450, 2552, 2977, 4985, 5036], 5⟩, ⟨⟨14153822, 0⟩, ⟨0, 0⟩, ⟨9692282, 0⟩, ⟨16666700, 0⟩, ⟨13666652, 0⟩⟩⟩,
  ⟨⟨![2552, 2858, 2926, 4781, 4883], 5⟩, ⟨⟨20769206, 0⟩, ⟨0, 0⟩, ⟨0, 11692334⟩, ⟨12000034, 0⟩, ⟨34371780, 0⟩⟩⟩,
  ⟨⟨![2957, 3365, 3637, 5693, 5948], 6⟩, ⟨⟨16153822, 0⟩, ⟨0, 0⟩, ⟨0, 2153872⟩, ⟨12000034, 0⟩, ⟨24820498, 0⟩⟩⟩]

theorem w150D5Samples0083Chunk01_first : w150D5Samples0083Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0083Chunk01_second : w150D5Samples0083Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0083Chunk01_third : w150D5Samples0083Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0083Chunk01_fourth : w150D5Samples0083Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0083Chunk01_fifth : w150D5Samples0083Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0083Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2855, 3263, 3739, 5795, 5948], 6⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![2382, 2943, 3045, 4662, 4968], 5⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![2654, 2858, 3028, 4679, 4781], 5⟩, ⟨⟨18153822, 0⟩, ⟨0, 0⟩, ⟨0, 14000026⟩, ⟨7333368, 0⟩, ⟨35974344, 0⟩⟩⟩]

theorem w150D5Samples0083Chunk02_first : w150D5Samples0083Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0083Chunk02_second : w150D5Samples0083Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0083Chunk02_third : w150D5Samples0083Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0083Chunk02_fourth : w150D5Samples0083Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0083Chunk02_fifth : w150D5Samples0083Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0083 : List (SampleRow 5) :=
  w150D5Samples0083Chunk01 ++ w150D5Samples0083Chunk02

theorem w150D5Samples0083_first {row : SampleRow 5} (h : row ∈ w150D5Samples0083) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0083.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0083, List.all_append, Bool.and_self,
      w150D5Samples0083Chunk01_first, w150D5Samples0083Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0083_second {row : SampleRow 5} (h : row ∈ w150D5Samples0083) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0083.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0083, List.all_append, Bool.and_self,
      w150D5Samples0083Chunk01_second, w150D5Samples0083Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0083_third {row : SampleRow 5} (h : row ∈ w150D5Samples0083) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0083.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0083, List.all_append, Bool.and_self,
      w150D5Samples0083Chunk01_third, w150D5Samples0083Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0083_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0083) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0083.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0083, List.all_append, Bool.and_self,
      w150D5Samples0083Chunk01_fourth, w150D5Samples0083Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0083_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0083) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0083.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0083, List.all_append, Bool.and_self,
      w150D5Samples0083Chunk01_fifth, w150D5Samples0083Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
