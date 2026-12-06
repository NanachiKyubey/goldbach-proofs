import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0281Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13071, 13701, 14244, 16116, 17964, 22104], 27⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 78461640⟩, ⟨111333406, 0⟩, ⟨80721742, 0⟩⟩⟩]

theorem w150D6Samples0281Chunk01_first : w150D6Samples0281Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0281Chunk01_second : w150D6Samples0281Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0281Chunk01_third : w150D6Samples0281Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0281Chunk01_fourth : w150D6Samples0281Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0281Chunk01_fifth : w150D6Samples0281Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0281 : List (SampleRow 6) :=
  w150D6Samples0281Chunk01

theorem w150D6Samples0281_first {row : SampleRow 6} (h : row ∈ w150D6Samples0281) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0281.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0281, List.all_append, Bool.and_self,
      w150D6Samples0281Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0281_second {row : SampleRow 6} (h : row ∈ w150D6Samples0281) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0281.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0281, List.all_append, Bool.and_self,
      w150D6Samples0281Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0281_third {row : SampleRow 6} (h : row ∈ w150D6Samples0281) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0281.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0281, List.all_append, Bool.and_self,
      w150D6Samples0281Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0281_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0281) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0281.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0281, List.all_append, Bool.and_self,
      w150D6Samples0281Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0281_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0281) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0281.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0281, List.all_append, Bool.and_self,
      w150D6Samples0281Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0282Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7731, 8385, 9072, 9144, 10656, 12612], 16⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 72615486⟩, ⟨94000072, 0⟩, ⟨78640972, 0⟩⟩⟩]

theorem w150D6Samples0282Chunk01_first : w150D6Samples0282Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0282Chunk01_second : w150D6Samples0282Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0282Chunk01_third : w150D6Samples0282Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0282Chunk01_fourth : w150D6Samples0282Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0282Chunk01_fifth : w150D6Samples0282Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0282 : List (SampleRow 6) :=
  w150D6Samples0282Chunk01

theorem w150D6Samples0282_first {row : SampleRow 6} (h : row ∈ w150D6Samples0282) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0282.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0282, List.all_append, Bool.and_self,
      w150D6Samples0282Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0282_second {row : SampleRow 6} (h : row ∈ w150D6Samples0282) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0282.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0282, List.all_append, Bool.and_self,
      w150D6Samples0282Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0282_third {row : SampleRow 6} (h : row ∈ w150D6Samples0282) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0282.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0282, List.all_append, Bool.and_self,
      w150D6Samples0282Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0282_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0282) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0282.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0282, List.all_append, Bool.and_self,
      w150D6Samples0282Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0282_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0282) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0282.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0282, List.all_append, Bool.and_self,
      w150D6Samples0282Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0283Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11745, 12699, 13392, 13608, 15984, 18972], 24⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 68307794⟩, ⟨94000072, 0⟩, ⟨71698024, 0⟩⟩⟩]

theorem w150D6Samples0283Chunk01_first : w150D6Samples0283Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0283Chunk01_second : w150D6Samples0283Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0283Chunk01_third : w150D6Samples0283Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0283Chunk01_fourth : w150D6Samples0283Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0283Chunk01_fifth : w150D6Samples0283Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0283 : List (SampleRow 6) :=
  w150D6Samples0283Chunk01

theorem w150D6Samples0283_first {row : SampleRow 6} (h : row ∈ w150D6Samples0283) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0283.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0283, List.all_append, Bool.and_self,
      w150D6Samples0283Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0283_second {row : SampleRow 6} (h : row ∈ w150D6Samples0283) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0283.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0283, List.all_append, Bool.and_self,
      w150D6Samples0283Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0283_third {row : SampleRow 6} (h : row ∈ w150D6Samples0283) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0283.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0283, List.all_append, Bool.and_self,
      w150D6Samples0283Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0283_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0283) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0283.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0283, List.all_append, Bool.and_self,
      w150D6Samples0283Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0283_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0283) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0283.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0283, List.all_append, Bool.and_self,
      w150D6Samples0283Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0284Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4644, 5076, 5244, 6348, 6660, 8028], 10⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 92000100⟩, ⟨94666740, 0⟩, ⟨98400586, 0⟩⟩⟩]

theorem w150D6Samples0284Chunk01_first : w150D6Samples0284Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0284Chunk01_second : w150D6Samples0284Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0284Chunk01_third : w150D6Samples0284Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0284Chunk01_fourth : w150D6Samples0284Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0284Chunk01_fifth : w150D6Samples0284Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0284 : List (SampleRow 6) :=
  w150D6Samples0284Chunk01

theorem w150D6Samples0284_first {row : SampleRow 6} (h : row ∈ w150D6Samples0284) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0284.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0284, List.all_append, Bool.and_self,
      w150D6Samples0284Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0284_second {row : SampleRow 6} (h : row ∈ w150D6Samples0284) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0284.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0284, List.all_append, Bool.and_self,
      w150D6Samples0284Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0284_third {row : SampleRow 6} (h : row ∈ w150D6Samples0284) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0284.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0284, List.all_append, Bool.and_self,
      w150D6Samples0284Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0284_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0284) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0284.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0284, List.all_append, Bool.and_self,
      w150D6Samples0284Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0284_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0284) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0284.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0284, List.all_append, Bool.and_self,
      w150D6Samples0284Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0285Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9342, 10140, 10764, 12324, 13320, 16110], 20⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 87692408⟩, ⟨94666740, 0⟩, ⟨91457638, 0⟩⟩⟩]

theorem w150D6Samples0285Chunk01_first : w150D6Samples0285Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0285Chunk01_second : w150D6Samples0285Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0285Chunk01_third : w150D6Samples0285Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0285Chunk01_fourth : w150D6Samples0285Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0285Chunk01_fifth : w150D6Samples0285Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0285 : List (SampleRow 6) :=
  w150D6Samples0285Chunk01

theorem w150D6Samples0285_first {row : SampleRow 6} (h : row ∈ w150D6Samples0285) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0285.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0285, List.all_append, Bool.and_self,
      w150D6Samples0285Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0285_second {row : SampleRow 6} (h : row ∈ w150D6Samples0285) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0285.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0285, List.all_append, Bool.and_self,
      w150D6Samples0285Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0285_third {row : SampleRow 6} (h : row ∈ w150D6Samples0285) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0285.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0285, List.all_append, Bool.and_self,
      w150D6Samples0285Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0285_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0285) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0285.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0285, List.all_append, Bool.and_self,
      w150D6Samples0285Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0285_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0285) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0285.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0285, List.all_append, Bool.and_self,
      w150D6Samples0285Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0286Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11820, 12732, 12888, 15282, 16632, 20646], 25⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 83384716⟩, ⟨94666740, 0⟩, ⟨84514690, 0⟩⟩⟩]

theorem w150D6Samples0286Chunk01_first : w150D6Samples0286Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0286Chunk01_second : w150D6Samples0286Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0286Chunk01_third : w150D6Samples0286Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0286Chunk01_fourth : w150D6Samples0286Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0286Chunk01_fifth : w150D6Samples0286Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0286 : List (SampleRow 6) :=
  w150D6Samples0286Chunk01

theorem w150D6Samples0286_first {row : SampleRow 6} (h : row ∈ w150D6Samples0286) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0286.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0286, List.all_append, Bool.and_self,
      w150D6Samples0286Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0286_second {row : SampleRow 6} (h : row ∈ w150D6Samples0286) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0286.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0286, List.all_append, Bool.and_self,
      w150D6Samples0286Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0286_third {row : SampleRow 6} (h : row ∈ w150D6Samples0286) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0286.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0286, List.all_append, Bool.and_self,
      w150D6Samples0286Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0286_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0286) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0286.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0286, List.all_append, Bool.and_self,
      w150D6Samples0286Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0286_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0286) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0286.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0286, List.all_append, Bool.and_self,
      w150D6Samples0286Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
