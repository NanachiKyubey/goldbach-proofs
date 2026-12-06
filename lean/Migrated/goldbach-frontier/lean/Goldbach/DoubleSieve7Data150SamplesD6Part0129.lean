import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0556Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5508, 5556, 7956, 8004, 8076, 8100], 12⟩, ⟨⟨0, 195384692⟩, ⟨8000000, 0⟩, ⟨376307590, 0⟩, ⟨44000012, 0⟩, ⟨747469168, 0⟩⟩⟩]

theorem w150D6Samples0556Chunk01_first : w150D6Samples0556Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0556Chunk01_second : w150D6Samples0556Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0556Chunk01_third : w150D6Samples0556Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0556Chunk01_fourth : w150D6Samples0556Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0556Chunk01_fifth : w150D6Samples0556Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0556 : List (SampleRow 6) :=
  w150D6Samples0556Chunk01

theorem w150D6Samples0556_first {row : SampleRow 6} (h : row ∈ w150D6Samples0556) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0556.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0556, List.all_append, Bool.and_self,
      w150D6Samples0556Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0556_second {row : SampleRow 6} (h : row ∈ w150D6Samples0556) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0556.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0556, List.all_append, Bool.and_self,
      w150D6Samples0556Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0556_third {row : SampleRow 6} (h : row ∈ w150D6Samples0556) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0556.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0556, List.all_append, Bool.and_self,
      w150D6Samples0556Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0556_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0556) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0556.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0556, List.all_append, Bool.and_self,
      w150D6Samples0556Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0556_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0556) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0556.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0556, List.all_append, Bool.and_self,
      w150D6Samples0556Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0557Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6424, 6456, 9272, 9368, 9432, 9448], 14⟩, ⟨⟨0, 195384692⟩, ⟨8000000, 0⟩, ⟨376307590, 0⟩, ⟨44000012, 0⟩, ⟨747469168, 0⟩⟩⟩]

theorem w150D6Samples0557Chunk01_first : w150D6Samples0557Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0557Chunk01_second : w150D6Samples0557Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0557Chunk01_third : w150D6Samples0557Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0557Chunk01_fourth : w150D6Samples0557Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0557Chunk01_fifth : w150D6Samples0557Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0557 : List (SampleRow 6) :=
  w150D6Samples0557Chunk01

theorem w150D6Samples0557_first {row : SampleRow 6} (h : row ∈ w150D6Samples0557) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0557.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0557, List.all_append, Bool.and_self,
      w150D6Samples0557Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0557_second {row : SampleRow 6} (h : row ∈ w150D6Samples0557) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0557.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0557, List.all_append, Bool.and_self,
      w150D6Samples0557Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0557_third {row : SampleRow 6} (h : row ∈ w150D6Samples0557) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0557.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0557, List.all_append, Bool.and_self,
      w150D6Samples0557Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0557_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0557) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0557.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0557, List.all_append, Bool.and_self,
      w150D6Samples0557Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0557_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0557) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0557.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0557, List.all_append, Bool.and_self,
      w150D6Samples0557Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0558Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4606, 4614, 6646, 6654, 6728, 6752], 10⟩, ⟨⟨0, 195384692⟩, ⟨8000000, 0⟩, ⟨376307590, 0⟩, ⟨44000012, 0⟩, ⟨747469168, 0⟩⟩⟩]

theorem w150D6Samples0558Chunk01_first : w150D6Samples0558Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0558Chunk01_second : w150D6Samples0558Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0558Chunk01_third : w150D6Samples0558Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0558Chunk01_fourth : w150D6Samples0558Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0558Chunk01_fifth : w150D6Samples0558Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0558Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4576, 4660, 6616, 6632, 6740, 6776], 10⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 265615478⟩, ⟨441777808, 0⟩, ⟨746949966, 0⟩⟩⟩]

theorem w150D6Samples0558Chunk02_first : w150D6Samples0558Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0558Chunk02_second : w150D6Samples0558Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0558Chunk02_third : w150D6Samples0558Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0558Chunk02_fourth : w150D6Samples0558Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0558Chunk02_fifth : w150D6Samples0558Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0558 : List (SampleRow 6) :=
  w150D6Samples0558Chunk01 ++ w150D6Samples0558Chunk02

theorem w150D6Samples0558_first {row : SampleRow 6} (h : row ∈ w150D6Samples0558) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0558.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0558, List.all_append, Bool.and_self,
      w150D6Samples0558Chunk01_first, w150D6Samples0558Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0558_second {row : SampleRow 6} (h : row ∈ w150D6Samples0558) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0558.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0558, List.all_append, Bool.and_self,
      w150D6Samples0558Chunk01_second, w150D6Samples0558Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0558_third {row : SampleRow 6} (h : row ∈ w150D6Samples0558) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0558.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0558, List.all_append, Bool.and_self,
      w150D6Samples0558Chunk01_third, w150D6Samples0558Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0558_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0558) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0558.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0558, List.all_append, Bool.and_self,
      w150D6Samples0558Chunk01_fourth, w150D6Samples0558Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0558_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0558) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0558.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0558, List.all_append, Bool.and_self,
      w150D6Samples0558Chunk01_fifth, w150D6Samples0558Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0559Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5952, 6008, 8604, 8660, 8756, 8820], 13⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 126846248⟩, ⟨439111142, 0⟩, ⟨747988428, 0⟩⟩⟩]

theorem w150D6Samples0559Chunk01_first : w150D6Samples0559Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0559Chunk01_second : w150D6Samples0559Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0559Chunk01_third : w150D6Samples0559Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0559Chunk01_fourth : w150D6Samples0559Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0559Chunk01_fifth : w150D6Samples0559Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0559 : List (SampleRow 6) :=
  w150D6Samples0559Chunk01

theorem w150D6Samples0559_first {row : SampleRow 6} (h : row ∈ w150D6Samples0559) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0559.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0559, List.all_append, Bool.and_self,
      w150D6Samples0559Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0559_second {row : SampleRow 6} (h : row ∈ w150D6Samples0559) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0559.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0559, List.all_append, Bool.and_self,
      w150D6Samples0559Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0559_third {row : SampleRow 6} (h : row ∈ w150D6Samples0559) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0559.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0559, List.all_append, Bool.and_self,
      w150D6Samples0559Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0559_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0559) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0559.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0559, List.all_append, Bool.and_self,
      w150D6Samples0559Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0559_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0559) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0559.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0559, List.all_append, Bool.and_self,
      w150D6Samples0559Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0560Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5950, 5970, 8600, 8704, 8768, 8808], 13⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 265615478⟩, ⟨441777808, 0⟩, ⟨746949966, 0⟩⟩⟩]

theorem w150D6Samples0560Chunk01_first : w150D6Samples0560Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0560Chunk01_second : w150D6Samples0560Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0560Chunk01_third : w150D6Samples0560Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0560Chunk01_fourth : w150D6Samples0560Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0560Chunk01_fifth : w150D6Samples0560Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0560 : List (SampleRow 6) :=
  w150D6Samples0560Chunk01

theorem w150D6Samples0560_first {row : SampleRow 6} (h : row ∈ w150D6Samples0560) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0560.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0560, List.all_append, Bool.and_self,
      w150D6Samples0560Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0560_second {row : SampleRow 6} (h : row ∈ w150D6Samples0560) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0560.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0560, List.all_append, Bool.and_self,
      w150D6Samples0560Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0560_third {row : SampleRow 6} (h : row ∈ w150D6Samples0560) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0560.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0560, List.all_append, Bool.and_self,
      w150D6Samples0560Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0560_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0560) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0560.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0560, List.all_append, Bool.and_self,
      w150D6Samples0560Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0560_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0560) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0560.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0560, List.all_append, Bool.and_self,
      w150D6Samples0560Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
