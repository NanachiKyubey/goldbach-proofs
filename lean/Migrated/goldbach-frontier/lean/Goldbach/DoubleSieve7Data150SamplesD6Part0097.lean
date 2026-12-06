import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0423Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5070, 5134, 6106, 6122, 6776, 6792], 10⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨58666802, 0⟩, ⟨91650380, 0⟩⟩⟩]

theorem w150D6Samples0423Chunk01_first : w150D6Samples0423Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0423Chunk01_second : w150D6Samples0423Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0423Chunk01_third : w150D6Samples0423Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0423Chunk01_fourth : w150D6Samples0423Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0423Chunk01_fifth : w150D6Samples0423Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0423Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5086, 5118, 6090, 6122, 6776, 6808], 10⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨58666802, 0⟩, ⟨91650380, 0⟩⟩⟩]

theorem w150D6Samples0423Chunk02_first : w150D6Samples0423Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0423Chunk02_second : w150D6Samples0423Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0423Chunk02_third : w150D6Samples0423Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0423Chunk02_fourth : w150D6Samples0423Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0423Chunk02_fifth : w150D6Samples0423Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0423 : List (SampleRow 6) :=
  w150D6Samples0423Chunk01 ++ w150D6Samples0423Chunk02

theorem w150D6Samples0423_first {row : SampleRow 6} (h : row ∈ w150D6Samples0423) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0423.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0423, List.all_append, Bool.and_self,
      w150D6Samples0423Chunk01_first, w150D6Samples0423Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0423_second {row : SampleRow 6} (h : row ∈ w150D6Samples0423) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0423.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0423, List.all_append, Bool.and_self,
      w150D6Samples0423Chunk01_second, w150D6Samples0423Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0423_third {row : SampleRow 6} (h : row ∈ w150D6Samples0423) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0423.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0423, List.all_append, Bool.and_self,
      w150D6Samples0423Chunk01_third, w150D6Samples0423Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0423_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0423) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0423.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0423, List.all_append, Bool.and_self,
      w150D6Samples0423Chunk01_fourth, w150D6Samples0423Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0423_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0423) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0423.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0423, List.all_append, Bool.and_self,
      w150D6Samples0423Chunk01_fifth, w150D6Samples0423Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0424Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5106, 5122, 6070, 6134, 6776, 6792], 10⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨58666802, 0⟩, ⟨91650380, 0⟩⟩⟩]

theorem w150D6Samples0424Chunk01_first : w150D6Samples0424Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0424Chunk01_second : w150D6Samples0424Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0424Chunk01_third : w150D6Samples0424Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0424Chunk01_fourth : w150D6Samples0424Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0424Chunk01_fifth : w150D6Samples0424Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0424 : List (SampleRow 6) :=
  w150D6Samples0424Chunk01

theorem w150D6Samples0424_first {row : SampleRow 6} (h : row ∈ w150D6Samples0424) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0424.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0424, List.all_append, Bool.and_self,
      w150D6Samples0424Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0424_second {row : SampleRow 6} (h : row ∈ w150D6Samples0424) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0424.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0424, List.all_append, Bool.and_self,
      w150D6Samples0424Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0424_third {row : SampleRow 6} (h : row ∈ w150D6Samples0424) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0424.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0424, List.all_append, Bool.and_self,
      w150D6Samples0424Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0424_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0424) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0424.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0424, List.all_append, Bool.and_self,
      w150D6Samples0424Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0424_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0424) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0424.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0424, List.all_append, Bool.and_self,
      w150D6Samples0424Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0425Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5636, 5652, 6660, 6676, 7452, 7524], 11⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨58666802, 0⟩, ⟨91650380, 0⟩⟩⟩]

theorem w150D6Samples0425Chunk01_first : w150D6Samples0425Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0425Chunk01_second : w150D6Samples0425Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0425Chunk01_third : w150D6Samples0425Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0425Chunk01_fourth : w150D6Samples0425Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0425Chunk01_fifth : w150D6Samples0425Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0425Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3340, 3348, 3360, 3368, 4064, 4120], 6⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨58666802, 0⟩, ⟨91650380, 0⟩⟩⟩]

theorem w150D6Samples0425Chunk02_first : w150D6Samples0425Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0425Chunk02_second : w150D6Samples0425Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0425Chunk02_third : w150D6Samples0425Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0425Chunk02_fourth : w150D6Samples0425Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0425Chunk02_fifth : w150D6Samples0425Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0425 : List (SampleRow 6) :=
  w150D6Samples0425Chunk01 ++ w150D6Samples0425Chunk02

theorem w150D6Samples0425_first {row : SampleRow 6} (h : row ∈ w150D6Samples0425) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0425.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0425, List.all_append, Bool.and_self,
      w150D6Samples0425Chunk01_first, w150D6Samples0425Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0425_second {row : SampleRow 6} (h : row ∈ w150D6Samples0425) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0425.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0425, List.all_append, Bool.and_self,
      w150D6Samples0425Chunk01_second, w150D6Samples0425Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0425_third {row : SampleRow 6} (h : row ∈ w150D6Samples0425) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0425.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0425, List.all_append, Bool.and_self,
      w150D6Samples0425Chunk01_third, w150D6Samples0425Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0425_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0425) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0425.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0425, List.all_append, Bool.and_self,
      w150D6Samples0425Chunk01_fourth, w150D6Samples0425Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0425_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0425) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0425.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0425, List.all_append, Bool.and_self,
      w150D6Samples0425Chunk01_fifth, w150D6Samples0425Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
