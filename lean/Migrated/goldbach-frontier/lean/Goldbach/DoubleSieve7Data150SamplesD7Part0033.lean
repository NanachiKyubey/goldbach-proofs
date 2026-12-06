import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0080Chunk01 : List (SampleRow 7) := [
  ⟨⟨![3699, 3733, 3784, 3886, 4396, 4600, 4702], 8⟩, ⟨⟨0, 293923392⟩, ⟨0, 336000000⟩, ⟨0, 120102812⟩, ⟨666666990, 0⟩, ⟨205112604, 0⟩⟩⟩]

theorem w150D7Samples0080Chunk01_first : w150D7Samples0080Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0080Chunk01_second : w150D7Samples0080Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0080Chunk01_third : w150D7Samples0080Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0080Chunk01_fourth : w150D7Samples0080Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0080Chunk01_fifth : w150D7Samples0080Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0080Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7112, 7146, 7214, 7656, 7758, 7962, 9152], 15⟩, ⟨⟨0, 318769546⟩, ⟨0, 384000000⟩, ⟨0, 147077172⟩, ⟨680000324, 0⟩, ⟨227906192, 0⟩⟩⟩]

theorem w150D7Samples0080Chunk02_first : w150D7Samples0080Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0080Chunk02_second : w150D7Samples0080Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0080Chunk02_third : w150D7Samples0080Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0080Chunk02_fourth : w150D7Samples0080Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0080Chunk02_fifth : w150D7Samples0080Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0080 : List (SampleRow 7) :=
  w150D7Samples0080Chunk01 ++ w150D7Samples0080Chunk02

theorem w150D7Samples0080_first {row : SampleRow 7} (h : row ∈ w150D7Samples0080) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0080.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0080, List.all_append, Bool.and_self,
      w150D7Samples0080Chunk01_first, w150D7Samples0080Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0080_second {row : SampleRow 7} (h : row ∈ w150D7Samples0080) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0080.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0080, List.all_append, Bool.and_self,
      w150D7Samples0080Chunk01_second, w150D7Samples0080Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0080_third {row : SampleRow 7} (h : row ∈ w150D7Samples0080) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0080.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0080, List.all_append, Bool.and_self,
      w150D7Samples0080Chunk01_third, w150D7Samples0080Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0080_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0080) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0080.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0080, List.all_append, Bool.and_self,
      w150D7Samples0080Chunk01_fourth, w150D7Samples0080Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0080_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0080) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0080.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0080, List.all_append, Bool.and_self,
      w150D7Samples0080Chunk01_fifth, w150D7Samples0080Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0081Chunk01 : List (SampleRow 7) := [
  ⟨⟨![4172, 4206, 4274, 4614, 4716, 4920, 5498], 9⟩, ⟨⟨0, 293923392⟩, ⟨0, 336000000⟩, ⟨0, 120102812⟩, ⟨666666990, 0⟩, ⟨205112604, 0⟩⟩⟩]

theorem w150D7Samples0081Chunk01_first : w150D7Samples0081Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0081Chunk01_second : w150D7Samples0081Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0081Chunk01_third : w150D7Samples0081Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0081Chunk01_fourth : w150D7Samples0081Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0081Chunk01_fifth : w150D7Samples0081Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0081Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6132, 6217, 6285, 6591, 6693, 6897, 7985], 13⟩, ⟨⟨0, 293923392⟩, ⟨0, 336000000⟩, ⟨0, 120102812⟩, ⟨666666990, 0⟩, ⟨205112604, 0⟩⟩⟩]

theorem w150D7Samples0081Chunk02_first : w150D7Samples0081Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0081Chunk02_second : w150D7Samples0081Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0081Chunk02_third : w150D7Samples0081Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0081Chunk02_fourth : w150D7Samples0081Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0081Chunk02_fifth : w150D7Samples0081Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0081 : List (SampleRow 7) :=
  w150D7Samples0081Chunk01 ++ w150D7Samples0081Chunk02

theorem w150D7Samples0081_first {row : SampleRow 7} (h : row ∈ w150D7Samples0081) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0081.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0081, List.all_append, Bool.and_self,
      w150D7Samples0081Chunk01_first, w150D7Samples0081Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0081_second {row : SampleRow 7} (h : row ∈ w150D7Samples0081) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0081.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0081, List.all_append, Bool.and_self,
      w150D7Samples0081Chunk01_second, w150D7Samples0081Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0081_third {row : SampleRow 7} (h : row ∈ w150D7Samples0081) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0081.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0081, List.all_append, Bool.and_self,
      w150D7Samples0081Chunk01_third, w150D7Samples0081Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0081_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0081) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0081.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0081, List.all_append, Bool.and_self,
      w150D7Samples0081Chunk01_fourth, w150D7Samples0081Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0081_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0081) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0081.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0081, List.all_append, Bool.and_self,
      w150D7Samples0081Chunk01_fifth, w150D7Samples0081Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
