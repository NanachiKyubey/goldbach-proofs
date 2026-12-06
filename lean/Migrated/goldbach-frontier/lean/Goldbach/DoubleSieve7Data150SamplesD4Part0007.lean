import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0022Chunk01 : List (SampleRow 4) := [
  ⟨⟨![6040, 6740, 7236, 15984], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨6563670, 0⟩⟩⟩,
  ⟨⟨![4760, 6068, 6630, 14942], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨6563670, 0⟩⟩⟩,
  ⟨⟨![3966, 5392, 5726, 13716], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨10, 0⟩, ⟨6563670, 0⟩⟩⟩,
  ⟨⟨![3786, 5392, 5546, 14076], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨10, 0⟩, ⟨6563670, 0⟩⟩⟩,
  ⟨⟨![2772, 4044, 4092, 10692], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨10, 0⟩, ⟨6563670, 0⟩⟩⟩]

theorem w150D4Samples0022Chunk01_first : w150D4Samples0022Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0022Chunk01_second : w150D4Samples0022Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0022Chunk01_third : w150D4Samples0022Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0022Chunk01_fourth : w150D4Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0022Chunk01_fifth : w150D4Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0022Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2636, 2700, 3596, 5468], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨8000006, 0⟩, ⟨3525634, 0⟩⟩⟩,
  ⟨⟨![3344, 4048, 5392, 8816], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨8000006, 0⟩, ⟨3525634, 0⟩⟩⟩]

theorem w150D4Samples0022Chunk02_first : w150D4Samples0022Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0022Chunk02_second : w150D4Samples0022Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0022Chunk02_third : w150D4Samples0022Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0022Chunk02_fourth : w150D4Samples0022Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0022Chunk02_fifth : w150D4Samples0022Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0022 : List (SampleRow 4) :=
  w150D4Samples0022Chunk01 ++ w150D4Samples0022Chunk02

theorem w150D4Samples0022_first {row : SampleRow 4} (h : row ∈ w150D4Samples0022) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0022.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0022, List.all_append, Bool.and_self,
      w150D4Samples0022Chunk01_first, w150D4Samples0022Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0022_second {row : SampleRow 4} (h : row ∈ w150D4Samples0022) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0022.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0022, List.all_append, Bool.and_self,
      w150D4Samples0022Chunk01_second, w150D4Samples0022Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0022_third {row : SampleRow 4} (h : row ∈ w150D4Samples0022) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0022.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0022, List.all_append, Bool.and_self,
      w150D4Samples0022Chunk01_third, w150D4Samples0022Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0022_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0022) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0022.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0022, List.all_append, Bool.and_self,
      w150D4Samples0022Chunk01_fourth, w150D4Samples0022Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0022_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0022) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0022.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0022, List.all_append, Bool.and_self,
      w150D4Samples0022Chunk01_fifth, w150D4Samples0022Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0023Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4688, 5392, 6736, 11984], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨8000006, 0⟩, ⟨9378200, 0⟩⟩⟩,
  ⟨⟨![3982, 5392, 6622, 12804], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2846, 4044, 4826, 9884], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4588, 4720, 6348, 9544], 7⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩,
  ⟨⟨![4432, 5392, 7248, 11728], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩]

theorem w150D4Samples0023Chunk01_first : w150D4Samples0023Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0023Chunk01_second : w150D4Samples0023Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0023Chunk01_third : w150D4Samples0023Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0023Chunk01_fourth : w150D4Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0023Chunk01_fifth : w150D4Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0023Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3764, 4044, 5888, 7904], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![4816, 5392, 7704, 10888], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩]

theorem w150D4Samples0023Chunk02_first : w150D4Samples0023Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0023Chunk02_second : w150D4Samples0023Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0023Chunk02_third : w150D4Samples0023Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0023Chunk02_fourth : w150D4Samples0023Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0023Chunk02_fifth : w150D4Samples0023Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0023 : List (SampleRow 4) :=
  w150D4Samples0023Chunk01 ++ w150D4Samples0023Chunk02

theorem w150D4Samples0023_first {row : SampleRow 4} (h : row ∈ w150D4Samples0023) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0023.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0023, List.all_append, Bool.and_self,
      w150D4Samples0023Chunk01_first, w150D4Samples0023Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0023_second {row : SampleRow 4} (h : row ∈ w150D4Samples0023) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0023.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0023, List.all_append, Bool.and_self,
      w150D4Samples0023Chunk01_second, w150D4Samples0023Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0023_third {row : SampleRow 4} (h : row ∈ w150D4Samples0023) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0023.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0023, List.all_append, Bool.and_self,
      w150D4Samples0023Chunk01_third, w150D4Samples0023Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0023_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0023) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0023.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0023, List.all_append, Bool.and_self,
      w150D4Samples0023Chunk01_fourth, w150D4Samples0023Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0023_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0023) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0023.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0023, List.all_append, Bool.and_self,
      w150D4Samples0023Chunk01_fifth, w150D4Samples0023Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0024Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4880, 5392, 7712, 10816], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨6, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![4204, 5392, 7704, 11500], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩,
  ⟨⟨![3860, 4044, 6596, 7100], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![5904, 6740, 10652, 12704], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![4028, 5392, 8492, 10888], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩]

theorem w150D4Samples0024Chunk01_first : w150D4Samples0024Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0024Chunk01_second : w150D4Samples0024Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0024Chunk01_third : w150D4Samples0024Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0024Chunk01_fourth : w150D4Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0024Chunk01_fifth : w150D4Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0024Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4072, 5392, 8520, 10816], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨6, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![2912, 4044, 6260, 8384], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨3525634, 0⟩⟩⟩]

theorem w150D4Samples0024Chunk02_first : w150D4Samples0024Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0024Chunk02_second : w150D4Samples0024Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0024Chunk02_third : w150D4Samples0024Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0024Chunk02_fourth : w150D4Samples0024Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0024Chunk02_fifth : w150D4Samples0024Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0024 : List (SampleRow 4) :=
  w150D4Samples0024Chunk01 ++ w150D4Samples0024Chunk02

theorem w150D4Samples0024_first {row : SampleRow 4} (h : row ∈ w150D4Samples0024) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0024.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0024, List.all_append, Bool.and_self,
      w150D4Samples0024Chunk01_first, w150D4Samples0024Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0024_second {row : SampleRow 4} (h : row ∈ w150D4Samples0024) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0024.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0024, List.all_append, Bool.and_self,
      w150D4Samples0024Chunk01_second, w150D4Samples0024Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0024_third {row : SampleRow 4} (h : row ∈ w150D4Samples0024) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0024.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0024, List.all_append, Bool.and_self,
      w150D4Samples0024Chunk01_third, w150D4Samples0024Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0024_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0024) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0024.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0024, List.all_append, Bool.and_self,
      w150D4Samples0024Chunk01_fourth, w150D4Samples0024Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0024_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0024) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0024.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0024, List.all_append, Bool.and_self,
      w150D4Samples0024Chunk01_fifth, w150D4Samples0024Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0025Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3776, 4048, 6760, 7016], 6⟩, ⟨⟨8692302, 0⟩, ⟨16000000, 0⟩, ⟨8692302, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5060, 5392, 8968, 9380], 8⟩, ⟨⟨12692302, 0⟩, ⟨16000000, 0⟩, ⟨12692300, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3164, 4048, 6760, 7628], 6⟩, ⟨⟨8692302, 0⟩, ⟨16000000, 0⟩, ⟨8692302, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5164, 6740, 11208, 12888], 10⟩, ⟨⟨12692302, 0⟩, ⟨16000000, 0⟩, ⟨12692300, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2744, 4044, 6704, 8108], 6⟩, ⟨⟨3153840, 0⟩, ⟨0, 0⟩, ⟨3153842, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D4Samples0025Chunk01_first : w150D4Samples0025Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0025Chunk01_second : w150D4Samples0025Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0025Chunk01_third : w150D4Samples0025Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0025Chunk01_fourth : w150D4Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0025Chunk01_fifth : w150D4Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0025Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4888, 5392, 9178, 9342], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4072, 5392, 9312, 10024], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D4Samples0025Chunk02_first : w150D4Samples0025Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0025Chunk02_second : w150D4Samples0025Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0025Chunk02_third : w150D4Samples0025Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0025Chunk02_fourth : w150D4Samples0025Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0025Chunk02_fifth : w150D4Samples0025Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0025 : List (SampleRow 4) :=
  w150D4Samples0025Chunk01 ++ w150D4Samples0025Chunk02

theorem w150D4Samples0025_first {row : SampleRow 4} (h : row ∈ w150D4Samples0025) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0025.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0025, List.all_append, Bool.and_self,
      w150D4Samples0025Chunk01_first, w150D4Samples0025Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0025_second {row : SampleRow 4} (h : row ∈ w150D4Samples0025) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0025.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0025, List.all_append, Bool.and_self,
      w150D4Samples0025Chunk01_second, w150D4Samples0025Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0025_third {row : SampleRow 4} (h : row ∈ w150D4Samples0025) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0025.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0025, List.all_append, Bool.and_self,
      w150D4Samples0025Chunk01_third, w150D4Samples0025Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0025_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0025) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0025.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0025, List.all_append, Bool.and_self,
      w150D4Samples0025Chunk01_fourth, w150D4Samples0025Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0025_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0025) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0025.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0025, List.all_append, Bool.and_self,
      w150D4Samples0025Chunk01_fifth, w150D4Samples0025Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
