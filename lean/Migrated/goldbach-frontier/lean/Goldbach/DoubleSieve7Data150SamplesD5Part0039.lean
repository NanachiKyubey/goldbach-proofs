import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0197Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4992, 5304, 5328, 5352, 7824], 8⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615354, 0⟩, ⟨0, 136000022⟩, ⟨7626928, 0⟩⟩⟩,
  ⟨⟨![4296, 5304, 5328, 5352, 8520], 8⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615354, 0⟩, ⟨0, 136000022⟩, ⟨7626928, 0⟩⟩⟩,
  ⟨⟨![3840, 5304, 5328, 5352, 8976], 8⟩, ⟨⟨0, 1576946⟩, ⟨0, 0⟩, ⟨133653812, 0⟩, ⟨0, 136000022⟩, ⟨7626928, 0⟩⟩⟩]

theorem w150D5Samples0197Chunk01_first : w150D5Samples0197Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0197Chunk01_second : w150D5Samples0197Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0197Chunk01_third : w150D5Samples0197Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0197Chunk01_fourth : w150D5Samples0197Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0197Chunk01_fifth : w150D5Samples0197Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0197Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2376, 3312, 3324, 3336, 5652], 5⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨137999970, 0⟩, ⟨0, 136000022⟩, ⟨7626928, 0⟩⟩⟩,
  ⟨⟨![2352, 3312, 3324, 3348, 5664], 5⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨131538430, 0⟩, ⟨0, 136000022⟩, ⟨18968808, 0⟩⟩⟩]

theorem w150D5Samples0197Chunk02_first : w150D5Samples0197Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0197Chunk02_second : w150D5Samples0197Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0197Chunk02_third : w150D5Samples0197Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0197Chunk02_fourth : w150D5Samples0197Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0197Chunk02_fifth : w150D5Samples0197Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0197 : List (SampleRow 5) :=
  w150D5Samples0197Chunk01 ++ w150D5Samples0197Chunk02

theorem w150D5Samples0197_first {row : SampleRow 5} (h : row ∈ w150D5Samples0197) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0197.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0197, List.all_append, Bool.and_self,
      w150D5Samples0197Chunk01_first, w150D5Samples0197Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0197_second {row : SampleRow 5} (h : row ∈ w150D5Samples0197) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0197.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0197, List.all_append, Bool.and_self,
      w150D5Samples0197Chunk01_second, w150D5Samples0197Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0197_third {row : SampleRow 5} (h : row ∈ w150D5Samples0197) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0197.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0197, List.all_append, Bool.and_self,
      w150D5Samples0197Chunk01_third, w150D5Samples0197Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0197_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0197) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0197.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0197, List.all_append, Bool.and_self,
      w150D5Samples0197Chunk01_fourth, w150D5Samples0197Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0197_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0197) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0197.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0197, List.all_append, Bool.and_self,
      w150D5Samples0197Chunk01_fifth, w150D5Samples0197Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0198Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2328, 3312, 3336, 3348, 5676], 5⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨125076890, 0⟩, ⟨0, 136000022⟩, ⟨30310688, 0⟩⟩⟩,
  ⟨⟨![2772, 3972, 3984, 4008, 6864], 6⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨118615350, 0⟩, ⟨0, 136000022⟩, ⟨41652568, 0⟩⟩⟩,
  ⟨⟨![7440, 7968, 8016, 8088, 11688], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615354, 0⟩, ⟨0, 136000008⟩, ⟨5661526, 0⟩⟩⟩]

theorem w150D5Samples0198Chunk01_first : w150D5Samples0198Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0198Chunk01_second : w150D5Samples0198Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0198Chunk01_third : w150D5Samples0198Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0198Chunk01_fourth : w150D5Samples0198Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0198Chunk01_fifth : w150D5Samples0198Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0198 : List (SampleRow 5) :=
  w150D5Samples0198Chunk01

theorem w150D5Samples0198_first {row : SampleRow 5} (h : row ∈ w150D5Samples0198) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0198.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0198, List.all_append, Bool.and_self,
      w150D5Samples0198Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0198_second {row : SampleRow 5} (h : row ∈ w150D5Samples0198) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0198.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0198, List.all_append, Bool.and_self,
      w150D5Samples0198Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0198_third {row : SampleRow 5} (h : row ∈ w150D5Samples0198) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0198.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0198, List.all_append, Bool.and_self,
      w150D5Samples0198Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0198_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0198) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0198.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0198, List.all_append, Bool.and_self,
      w150D5Samples0198Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0198_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0198) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0198.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0198, List.all_append, Bool.and_self,
      w150D5Samples0198Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0199Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6348, 7968, 8016, 8088, 12780], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615354, 0⟩, ⟨0, 136000008⟩, ⟨5661526, 0⟩⟩⟩,
  ⟨⟨![5676, 7968, 8016, 8088, 13452], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨135230736, 0⟩, ⟨0, 136000008⟩, ⟨5661528, 0⟩⟩⟩]

theorem w150D5Samples0199Chunk01_first : w150D5Samples0199Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0199Chunk01_second : w150D5Samples0199Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0199Chunk01_third : w150D5Samples0199Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0199Chunk01_fourth : w150D5Samples0199Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0199Chunk01_fifth : w150D5Samples0199Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0199 : List (SampleRow 5) :=
  w150D5Samples0199Chunk01

theorem w150D5Samples0199_first {row : SampleRow 5} (h : row ∈ w150D5Samples0199) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0199.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0199, List.all_append, Bool.and_self,
      w150D5Samples0199Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0199_second {row : SampleRow 5} (h : row ∈ w150D5Samples0199) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0199.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0199, List.all_append, Bool.and_self,
      w150D5Samples0199Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0199_third {row : SampleRow 5} (h : row ∈ w150D5Samples0199) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0199.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0199, List.all_append, Bool.and_self,
      w150D5Samples0199Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0199_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0199) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0199.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0199, List.all_append, Bool.and_self,
      w150D5Samples0199Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0199_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0199) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0199.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0199, List.all_append, Bool.and_self,
      w150D5Samples0199Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0200Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4660, 6642, 6682, 6748, 11268], 10⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨128769198, 0⟩, ⟨0, 136000008⟩, ⟨17003406, 0⟩⟩⟩,
  ⟨⟨![4644, 6638, 6666, 6744, 11308], 10⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨131538430, 0⟩, ⟨0, 136000008⟩, ⟨17003406, 0⟩⟩⟩,
  ⟨⟨![4600, 6628, 6688, 6744, 11340], 10⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨125076890, 0⟩, ⟨0, 8⟩, ⟨183174560, 0⟩⟩⟩]

theorem w150D5Samples0200Chunk01_first : w150D5Samples0200Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0200Chunk01_second : w150D5Samples0200Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0200Chunk01_third : w150D5Samples0200Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0200Chunk01_fourth : w150D5Samples0200Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0200Chunk01_fifth : w150D5Samples0200Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0200 : List (SampleRow 5) :=
  w150D5Samples0200Chunk01

theorem w150D5Samples0200_first {row : SampleRow 5} (h : row ∈ w150D5Samples0200) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0200.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0200, List.all_append, Bool.and_self,
      w150D5Samples0200Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0200_second {row : SampleRow 5} (h : row ∈ w150D5Samples0200) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0200.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0200, List.all_append, Bool.and_self,
      w150D5Samples0200Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0200_third {row : SampleRow 5} (h : row ∈ w150D5Samples0200) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0200.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0200, List.all_append, Bool.and_self,
      w150D5Samples0200Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0200_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0200) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0200.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0200, List.all_append, Bool.and_self,
      w150D5Samples0200Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0200_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0200) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0200.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0200, List.all_append, Bool.and_self,
      w150D5Samples0200Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
