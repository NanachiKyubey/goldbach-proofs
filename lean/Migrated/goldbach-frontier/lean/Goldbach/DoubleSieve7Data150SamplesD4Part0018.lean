import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0060Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2772, 3414, 3482, 4732], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨16000006, 0⟩, ⟨4230768, 0⟩⟩⟩,
  ⟨⟨![5734, 6630, 7048, 9388], 8⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨8000006, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![5916, 6740, 6900, 9244], 8⟩, ⟨⟨19076916, 0⟩, ⟨32000000, 0⟩, ⟨19076914, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5588, 6449, 6629, 10134], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨20000006, 0⟩, ⟨4230768, 0⟩⟩⟩,
  ⟨⟨![5734, 6410, 6934, 9722], 8⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨8000006, 0⟩, ⟨2115384, 0⟩⟩⟩]

theorem w150D4Samples0060Chunk01_first : w150D4Samples0060Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0060Chunk01_second : w150D4Samples0060Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0060Chunk01_third : w150D4Samples0060Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0060Chunk01_fourth : w150D4Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0060Chunk01_fifth : w150D4Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0060Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3102, 3207, 3249, 4842], 4⟩, ⟨⟨19076916, 0⟩, ⟨32000000, 0⟩, ⟨19076914, 0⟩, ⟨0, 3999994⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2706, 3145, 3147, 5402], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨16000006, 0⟩, ⟨4230768, 0⟩⟩⟩,
  ⟨⟨![3132, 3588, 3636, 4044], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5742, 7172, 7268, 8618], 8⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0060Chunk02_first : w150D4Samples0060Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0060Chunk02_second : w150D4Samples0060Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0060Chunk02_third : w150D4Samples0060Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0060Chunk02_fourth : w150D4Samples0060Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0060Chunk02_fifth : w150D4Samples0060Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0060 : List (SampleRow 4) :=
  w150D4Samples0060Chunk01 ++ w150D4Samples0060Chunk02

theorem w150D4Samples0060_first {row : SampleRow 4} (h : row ∈ w150D4Samples0060) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0060.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0060, List.all_append, Bool.and_self,
      w150D4Samples0060Chunk01_first, w150D4Samples0060Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0060_second {row : SampleRow 4} (h : row ∈ w150D4Samples0060) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0060.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0060, List.all_append, Bool.and_self,
      w150D4Samples0060Chunk01_second, w150D4Samples0060Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0060_third {row : SampleRow 4} (h : row ∈ w150D4Samples0060) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0060.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0060, List.all_append, Bool.and_self,
      w150D4Samples0060Chunk01_third, w150D4Samples0060Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0060_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0060) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0060.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0060, List.all_append, Bool.and_self,
      w150D4Samples0060Chunk01_fourth, w150D4Samples0060Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0060_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0060) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0060.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0060, List.all_append, Bool.and_self,
      w150D4Samples0060Chunk01_fifth, w150D4Samples0060Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0061Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4512, 5160, 5436, 6492], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2712, 3568, 3640, 4480], 4⟩, ⟨⟨14153840, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![5734, 6810, 7264, 8992], 8⟩, ⟨⟨10153840, 0⟩, ⟨16000000, 0⟩, ⟨10153844, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![4072, 5380, 5436, 6712], 6⟩, ⟨⟨12461532, 0⟩, ⟨16000000, 0⟩, ⟨12461536, 0⟩, ⟨6, 0⟩, ⟨846154, 0⟩⟩⟩,
  ⟨⟨![5754, 6850, 7228, 8968], 8⟩, ⟨⟨8461532, 0⟩, ⟨16000000, 0⟩, ⟨8461536, 0⟩, ⟨6, 0⟩, ⟨846154, 0⟩⟩⟩]

theorem w150D4Samples0061Chunk01_first : w150D4Samples0061Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0061Chunk01_second : w150D4Samples0061Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0061Chunk01_third : w150D4Samples0061Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0061Chunk01_fourth : w150D4Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0061Chunk01_fifth : w150D4Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0061Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5680, 6560, 7248, 9312], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![4120, 4780, 5436, 7264], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![5946, 7070, 7743, 8041], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0061Chunk02_first : w150D4Samples0061Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0061Chunk02_second : w150D4Samples0061Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0061Chunk02_third : w150D4Samples0061Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0061Chunk02_fourth : w150D4Samples0061Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0061Chunk02_fifth : w150D4Samples0061Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0061 : List (SampleRow 4) :=
  w150D4Samples0061Chunk01 ++ w150D4Samples0061Chunk02

theorem w150D4Samples0061_first {row : SampleRow 4} (h : row ∈ w150D4Samples0061) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0061.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0061, List.all_append, Bool.and_self,
      w150D4Samples0061Chunk01_first, w150D4Samples0061Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0061_second {row : SampleRow 4} (h : row ∈ w150D4Samples0061) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0061.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0061, List.all_append, Bool.and_self,
      w150D4Samples0061Chunk01_second, w150D4Samples0061Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0061_third {row : SampleRow 4} (h : row ∈ w150D4Samples0061) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0061.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0061, List.all_append, Bool.and_self,
      w150D4Samples0061Chunk01_third, w150D4Samples0061Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0061_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0061) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0061.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0061, List.all_append, Bool.and_self,
      w150D4Samples0061Chunk01_fourth, w150D4Samples0061Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0061_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0061) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0061.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0061, List.all_append, Bool.and_self,
      w150D4Samples0061Chunk01_fifth, w150D4Samples0061Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0062Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4182, 5046, 5880, 6492], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![2940, 3246, 3852, 4362], 4⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![5734, 7054, 7598, 8414], 8⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3042, 3348, 3750, 4260], 4⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4072, 5038, 5778, 6712], 6⟩, ⟨⟨14153840, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩]

theorem w150D4Samples0062Chunk01_first : w150D4Samples0062Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0062Chunk01_second : w150D4Samples0062Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0062Chunk01_third : w150D4Samples0062Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0062Chunk01_fourth : w150D4Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0062Chunk01_fifth : w150D4Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0062Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5632, 6590, 7598, 8980], 8⟩, ⟨⟨10153840, 0⟩, ⟨16000000, 0⟩, ⟨10153844, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![4180, 4840, 5596, 6984], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![2730, 3170, 3674, 4826], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![4174, 4834, 6147, 6445], 6⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![2712, 3152, 4064, 4472], 4⟩, ⟨⟨16461532, 0⟩, ⟨16000000, 0⟩, ⟨16461536, 0⟩, ⟨6, 0⟩, ⟨2115384, 0⟩⟩⟩]

theorem w150D4Samples0062Chunk02_first : w150D4Samples0062Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0062Chunk02_second : w150D4Samples0062Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0062Chunk02_third : w150D4Samples0062Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0062Chunk02_fourth : w150D4Samples0062Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0062Chunk02_fifth : w150D4Samples0062Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0062 : List (SampleRow 4) :=
  w150D4Samples0062Chunk01 ++ w150D4Samples0062Chunk02

theorem w150D4Samples0062_first {row : SampleRow 4} (h : row ∈ w150D4Samples0062) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0062.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0062, List.all_append, Bool.and_self,
      w150D4Samples0062Chunk01_first, w150D4Samples0062Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0062_second {row : SampleRow 4} (h : row ∈ w150D4Samples0062) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0062.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0062, List.all_append, Bool.and_self,
      w150D4Samples0062Chunk01_second, w150D4Samples0062Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0062_third {row : SampleRow 4} (h : row ∈ w150D4Samples0062) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0062.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0062, List.all_append, Bool.and_self,
      w150D4Samples0062Chunk01_third, w150D4Samples0062Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0062_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0062) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0062.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0062, List.all_append, Bool.and_self,
      w150D4Samples0062Chunk01_fourth, w150D4Samples0062Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0062_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0062) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0062.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0062, List.all_append, Bool.and_self,
      w150D4Samples0062Chunk01_fifth, w150D4Samples0062Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
