import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0197Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4815, 4866, 4934, 5036, 5240, 11109], 10⟩, ⟨⟨19769114, 0⟩, ⟨48000000, 0⟩, ⟨52717862, 0⟩, ⟨240000110, 0⟩, ⟨22294800, 0⟩⟩⟩]

theorem w150D6Samples0197Chunk01_first : w150D6Samples0197Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk01_second : w150D6Samples0197Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk01_third : w150D6Samples0197Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk01_fourth : w150D6Samples0197Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk01_fifth : w150D6Samples0197Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0197Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3277, 3311, 3362, 3464, 4586, 7200], 7⟩, ⟨⟨0, 87923174⟩, ⟨0, 144000000⟩, ⟨0, 19487270⟩, ⟨144000114, 0⟩, ⟨75661468, 0⟩⟩⟩]

theorem w150D6Samples0197Chunk02_first : w150D6Samples0197Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk02_second : w150D6Samples0197Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk02_third : w150D6Samples0197Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk02_fourth : w150D6Samples0197Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk02_fifth : w150D6Samples0197Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0197Chunk03 : List (SampleRow 6) := [
  ⟨⟨![8604, 8703, 8835, 9033, 9429, 20196], 18⟩, ⟨⟨17230650, 0⟩, ⟨48000000, 0⟩, ⟨50179400, 0⟩, ⟨240000110, 0⟩, ⟨22294800, 0⟩⟩⟩]

theorem w150D6Samples0197Chunk03_first : w150D6Samples0197Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk03_second : w150D6Samples0197Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk03_third : w150D6Samples0197Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk03_fourth : w150D6Samples0197Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0197Chunk03_fifth : w150D6Samples0197Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0197 : List (SampleRow 6) :=
  w150D6Samples0197Chunk01 ++ w150D6Samples0197Chunk02 ++ w150D6Samples0197Chunk03

theorem w150D6Samples0197_first {row : SampleRow 6} (h : row ∈ w150D6Samples0197) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0197.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0197, List.all_append, Bool.and_self,
      w150D6Samples0197Chunk01_first, w150D6Samples0197Chunk02_first, w150D6Samples0197Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0197_second {row : SampleRow 6} (h : row ∈ w150D6Samples0197) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0197.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0197, List.all_append, Bool.and_self,
      w150D6Samples0197Chunk01_second, w150D6Samples0197Chunk02_second, w150D6Samples0197Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0197_third {row : SampleRow 6} (h : row ∈ w150D6Samples0197) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0197.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0197, List.all_append, Bool.and_self,
      w150D6Samples0197Chunk01_third, w150D6Samples0197Chunk02_third, w150D6Samples0197Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0197_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0197) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0197.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0197, List.all_append, Bool.and_self,
      w150D6Samples0197Chunk01_fourth, w150D6Samples0197Chunk02_fourth, w150D6Samples0197Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0197_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0197) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0197.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0197, List.all_append, Bool.and_self,
      w150D6Samples0197Chunk01_fifth, w150D6Samples0197Chunk02_fifth, w150D6Samples0197Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0198Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6600, 6678, 6782, 6938, 7250, 16152], 14⟩, ⟨⟨12846038, 0⟩, ⟨48000000, 0⟩, ⟨45794786, 0⟩, ⟨240000110, 0⟩, ⟨22294800, 0⟩⟩⟩]

theorem w150D6Samples0198Chunk01_first : w150D6Samples0198Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0198Chunk01_second : w150D6Samples0198Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0198Chunk01_third : w150D6Samples0198Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0198Chunk01_fourth : w150D6Samples0198Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0198Chunk01_fifth : w150D6Samples0198Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0198Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2760, 2790, 2830, 2890, 3010, 7320], 6⟩, ⟨⟨12846038, 0⟩, ⟨48000000, 0⟩, ⟨45794786, 0⟩, ⟨228000110, 0⟩, ⟨22294800, 0⟩⟩⟩]

theorem w150D6Samples0198Chunk02_first : w150D6Samples0198Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0198Chunk02_second : w150D6Samples0198Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0198Chunk02_third : w150D6Samples0198Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0198Chunk02_fourth : w150D6Samples0198Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0198Chunk02_fifth : w150D6Samples0198Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0198 : List (SampleRow 6) :=
  w150D6Samples0198Chunk01 ++ w150D6Samples0198Chunk02

theorem w150D6Samples0198_first {row : SampleRow 6} (h : row ∈ w150D6Samples0198) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0198.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0198, List.all_append, Bool.and_self,
      w150D6Samples0198Chunk01_first, w150D6Samples0198Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0198_second {row : SampleRow 6} (h : row ∈ w150D6Samples0198) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0198.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0198, List.all_append, Bool.and_self,
      w150D6Samples0198Chunk01_second, w150D6Samples0198Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0198_third {row : SampleRow 6} (h : row ∈ w150D6Samples0198) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0198.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0198, List.all_append, Bool.and_self,
      w150D6Samples0198Chunk01_third, w150D6Samples0198Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0198_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0198) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0198.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0198, List.all_append, Bool.and_self,
      w150D6Samples0198Chunk01_fourth, w150D6Samples0198Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0198_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0198) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0198.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0198, List.all_append, Bool.and_self,
      w150D6Samples0198Chunk01_fifth, w150D6Samples0198Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0199Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6948, 8406, 9162, 9540, 9936, 10008], 15⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 96307792⟩, ⟨80000048, 0⟩, ⟨106649526, 0⟩⟩⟩]

theorem w150D6Samples0199Chunk01_first : w150D6Samples0199Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0199Chunk01_second : w150D6Samples0199Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0199Chunk01_third : w150D6Samples0199Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0199Chunk01_fourth : w150D6Samples0199Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0199Chunk01_fifth : w150D6Samples0199Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0199 : List (SampleRow 6) :=
  w150D6Samples0199Chunk01

theorem w150D6Samples0199_first {row : SampleRow 6} (h : row ∈ w150D6Samples0199) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0199.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0199, List.all_append, Bool.and_self,
      w150D6Samples0199Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0199_second {row : SampleRow 6} (h : row ∈ w150D6Samples0199) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0199.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0199, List.all_append, Bool.and_self,
      w150D6Samples0199Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0199_third {row : SampleRow 6} (h : row ∈ w150D6Samples0199) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0199.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0199, List.all_append, Bool.and_self,
      w150D6Samples0199Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0199_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0199) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0199.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0199, List.all_append, Bool.and_self,
      w150D6Samples0199Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0199_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0199) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0199.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0199, List.all_append, Bool.and_self,
      w150D6Samples0199Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
