import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0148Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3012, 3036, 3408, 3696, 3720, 4728], 6⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 73384718⟩, ⟨66000118, 0⟩, ⟨81334120, 0⟩⟩⟩]

theorem w150D6Samples0148Chunk01_first : w150D6Samples0148Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0148Chunk01_second : w150D6Samples0148Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0148Chunk01_third : w150D6Samples0148Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0148Chunk01_fourth : w150D6Samples0148Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0148Chunk01_fifth : w150D6Samples0148Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0148 : List (SampleRow 6) :=
  w150D6Samples0148Chunk01

theorem w150D6Samples0148_first {row : SampleRow 6} (h : row ∈ w150D6Samples0148) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0148.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0148, List.all_append, Bool.and_self,
      w150D6Samples0148Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0148_second {row : SampleRow 6} (h : row ∈ w150D6Samples0148) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0148.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0148, List.all_append, Bool.and_self,
      w150D6Samples0148Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0148_third {row : SampleRow 6} (h : row ∈ w150D6Samples0148) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0148.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0148, List.all_append, Bool.and_self,
      w150D6Samples0148Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0148_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0148) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0148.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0148, List.all_append, Bool.and_self,
      w150D6Samples0148Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0148_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0148) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0148.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0148, List.all_append, Bool.and_self,
      w150D6Samples0148Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0149Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7821, 7956, 8289, 8972, 9078, 11884], 15⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 68461642⟩, ⟨68666784, 0⟩, ⟨74807624, 0⟩⟩⟩]

theorem w150D6Samples0149Chunk01_first : w150D6Samples0149Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0149Chunk01_second : w150D6Samples0149Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0149Chunk01_third : w150D6Samples0149Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0149Chunk01_fourth : w150D6Samples0149Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0149Chunk01_fifth : w150D6Samples0149Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0149 : List (SampleRow 6) :=
  w150D6Samples0149Chunk01

theorem w150D6Samples0149_first {row : SampleRow 6} (h : row ∈ w150D6Samples0149) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0149.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0149, List.all_append, Bool.and_self,
      w150D6Samples0149Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0149_second {row : SampleRow 6} (h : row ∈ w150D6Samples0149) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0149.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0149, List.all_append, Bool.and_self,
      w150D6Samples0149Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0149_third {row : SampleRow 6} (h : row ∈ w150D6Samples0149) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0149.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0149, List.all_append, Bool.and_self,
      w150D6Samples0149Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0149_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0149) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0149.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0149, List.all_append, Bool.and_self,
      w150D6Samples0149Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0149_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0149) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0149.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0149, List.all_append, Bool.and_self,
      w150D6Samples0149Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0150Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3292, 3332, 3380, 3416, 3440, 4740], 6⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 75384718⟩, ⟨54666786, 0⟩, ⟨79615316, 0⟩⟩⟩]

theorem w150D6Samples0150Chunk01_first : w150D6Samples0150Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk01_second : w150D6Samples0150Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk01_third : w150D6Samples0150Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk01_fourth : w150D6Samples0150Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk01_fifth : w150D6Samples0150Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0150Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3316, 3332, 3388, 3400, 3424, 4740], 6⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 82307794⟩, ⟨40666788, 0⟩, ⟨84423008, 0⟩⟩⟩]

theorem w150D6Samples0150Chunk02_first : w150D6Samples0150Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk02_second : w150D6Samples0150Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk02_third : w150D6Samples0150Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk02_fourth : w150D6Samples0150Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk02_fifth : w150D6Samples0150Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0150Chunk03 : List (SampleRow 6) := [
  ⟨⟨![5596, 5612, 5620, 5632, 5656, 7884], 10⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 89230870⟩, ⟨26666790, 0⟩, ⟨89230700, 0⟩⟩⟩]

theorem w150D6Samples0150Chunk03_first : w150D6Samples0150Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk03_second : w150D6Samples0150Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk03_third : w150D6Samples0150Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk03_fourth : w150D6Samples0150Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0150Chunk03_fifth : w150D6Samples0150Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0150 : List (SampleRow 6) :=
  w150D6Samples0150Chunk01 ++ w150D6Samples0150Chunk02 ++ w150D6Samples0150Chunk03

theorem w150D6Samples0150_first {row : SampleRow 6} (h : row ∈ w150D6Samples0150) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0150.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0150, List.all_append, Bool.and_self,
      w150D6Samples0150Chunk01_first, w150D6Samples0150Chunk02_first, w150D6Samples0150Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0150_second {row : SampleRow 6} (h : row ∈ w150D6Samples0150) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0150.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0150, List.all_append, Bool.and_self,
      w150D6Samples0150Chunk01_second, w150D6Samples0150Chunk02_second, w150D6Samples0150Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0150_third {row : SampleRow 6} (h : row ∈ w150D6Samples0150) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0150.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0150, List.all_append, Bool.and_self,
      w150D6Samples0150Chunk01_third, w150D6Samples0150Chunk02_third, w150D6Samples0150Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0150_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0150) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0150.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0150, List.all_append, Bool.and_self,
      w150D6Samples0150Chunk01_fourth, w150D6Samples0150Chunk02_fourth, w150D6Samples0150Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0150_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0150) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0150.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0150, List.all_append, Bool.and_self,
      w150D6Samples0150Chunk01_fifth, w150D6Samples0150Chunk02_fifth, w150D6Samples0150Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
