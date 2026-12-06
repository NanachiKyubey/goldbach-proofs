import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0030Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3046, 4060, 6390, 8104], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1910, 2790, 4142, 5558], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![3690, 4446, 6720, 6744], 6⟩, ⟨⟨7846146, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![7208, 8596, 13468, 13928], 12⟩, ⟨⟨8692302, 0⟩, ⟨16000000, 0⟩, ⟨8692304, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3788, 4072, 6712, 7028], 6⟩, ⟨⟨12692302, 0⟩, ⟨16000000, 0⟩, ⟨12692302, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D4Samples0030Chunk01_first : w150D4Samples0030Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0030Chunk01_second : w150D4Samples0030Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0030Chunk01_third : w150D4Samples0030Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0030Chunk01_fourth : w150D4Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0030Chunk01_fifth : w150D4Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0030Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5060, 7216, 11224, 12500], 10⟩, ⟨⟨8692302, 0⟩, ⟨16000000, 0⟩, ⟨8692304, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4090, 5426, 8946, 10338], 8⟩, ⟨⟨12692302, 0⟩, ⟨16000000, 0⟩, ⟨12692302, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D4Samples0030Chunk02_first : w150D4Samples0030Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0030Chunk02_second : w150D4Samples0030Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0030Chunk02_third : w150D4Samples0030Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0030Chunk02_fourth : w150D4Samples0030Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0030Chunk02_fifth : w150D4Samples0030Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0030 : List (SampleRow 4) :=
  w150D4Samples0030Chunk01 ++ w150D4Samples0030Chunk02

theorem w150D4Samples0030_first {row : SampleRow 4} (h : row ∈ w150D4Samples0030) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0030.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0030, List.all_append, Bool.and_self,
      w150D4Samples0030Chunk01_first, w150D4Samples0030Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0030_second {row : SampleRow 4} (h : row ∈ w150D4Samples0030) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0030.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0030, List.all_append, Bool.and_self,
      w150D4Samples0030Chunk01_second, w150D4Samples0030Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0030_third {row : SampleRow 4} (h : row ∈ w150D4Samples0030) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0030.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0030, List.all_append, Bool.and_self,
      w150D4Samples0030Chunk01_third, w150D4Samples0030Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0030_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0030) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0030.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0030, List.all_append, Bool.and_self,
      w150D4Samples0030Chunk01_fourth, w150D4Samples0030Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0030_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0030) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0030.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0030, List.all_append, Bool.and_self,
      w150D4Samples0030Chunk01_fifth, w150D4Samples0030Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0031Chunk01 : List (SampleRow 4) := [
  ⟨⟨![1826, 2706, 4466, 5402], 4⟩, ⟨⟨3153840, 0⟩, ⟨0, 0⟩, ⟨3153844, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![5512, 7276, 11509, 11703], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3886, 5806, 9270, 9838], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1892, 2772, 4834, 4902], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2580, 3510, 3570, 4740], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨16000006, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D4Samples0031Chunk01_first : w150D4Samples0031Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0031Chunk01_second : w150D4Samples0031Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0031Chunk01_third : w150D4Samples0031Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0031Chunk01_fourth : w150D4Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0031Chunk01_fifth : w150D4Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0031Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5832, 8454, 8766, 12948], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨20000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4914, 7494, 7770, 12222], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨16000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3030, 4908, 5160, 8502], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨16000006, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D4Samples0031Chunk02_first : w150D4Samples0031Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0031Chunk02_second : w150D4Samples0031Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0031Chunk02_third : w150D4Samples0031Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0031Chunk02_fourth : w150D4Samples0031Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0031Chunk02_fifth : w150D4Samples0031Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0031 : List (SampleRow 4) :=
  w150D4Samples0031Chunk01 ++ w150D4Samples0031Chunk02

theorem w150D4Samples0031_first {row : SampleRow 4} (h : row ∈ w150D4Samples0031) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0031.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0031, List.all_append, Bool.and_self,
      w150D4Samples0031Chunk01_first, w150D4Samples0031Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0031_second {row : SampleRow 4} (h : row ∈ w150D4Samples0031) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0031.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0031, List.all_append, Bool.and_self,
      w150D4Samples0031Chunk01_second, w150D4Samples0031Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0031_third {row : SampleRow 4} (h : row ∈ w150D4Samples0031) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0031.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0031, List.all_append, Bool.and_self,
      w150D4Samples0031Chunk01_third, w150D4Samples0031Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0031_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0031) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0031.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0031, List.all_append, Bool.and_self,
      w150D4Samples0031Chunk01_fourth, w150D4Samples0031Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0031_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0031) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0031.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0031, List.all_append, Bool.and_self,
      w150D4Samples0031Chunk01_fifth, w150D4Samples0031Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0032Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3768, 5376, 5448, 7008], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3840, 5244, 5436, 7080], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3156, 5376, 5448, 7620], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![6780, 10164, 10872, 15384], 12⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨12000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4020, 6660, 7248, 10872], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D4Samples0032Chunk01_first : w150D4Samples0032Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0032Chunk01_second : w150D4Samples0032Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0032Chunk01_third : w150D4Samples0032Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0032Chunk01_fourth : w150D4Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0032Chunk01_fifth : w150D4Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0032Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2904, 4884, 5436, 8376], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2550, 3510, 3966, 4374], 4⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3768, 5208, 5892, 6732], 6⟩, ⟨⟨10999994, 0⟩, ⟨16000000, 0⟩, ⟨10999996, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0032Chunk02_first : w150D4Samples0032Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0032Chunk02_second : w150D4Samples0032Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0032Chunk02_third : w150D4Samples0032Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0032Chunk02_fourth : w150D4Samples0032Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0032Chunk02_fifth : w150D4Samples0032Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0032 : List (SampleRow 4) :=
  w150D4Samples0032Chunk01 ++ w150D4Samples0032Chunk02

theorem w150D4Samples0032_first {row : SampleRow 4} (h : row ∈ w150D4Samples0032) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0032.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0032, List.all_append, Bool.and_self,
      w150D4Samples0032Chunk01_first, w150D4Samples0032Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0032_second {row : SampleRow 4} (h : row ∈ w150D4Samples0032) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0032.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0032, List.all_append, Bool.and_self,
      w150D4Samples0032Chunk01_second, w150D4Samples0032Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0032_third {row : SampleRow 4} (h : row ∈ w150D4Samples0032) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0032.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0032, List.all_append, Bool.and_self,
      w150D4Samples0032Chunk01_third, w150D4Samples0032Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0032_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0032) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0032.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0032, List.all_append, Bool.and_self,
      w150D4Samples0032Chunk01_fourth, w150D4Samples0032Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0032_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0032) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0032.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0032, List.all_append, Bool.and_self,
      w150D4Samples0032Chunk01_fifth, w150D4Samples0032Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0033Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4710, 7032, 7662, 9396], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2520, 3432, 3708, 4740], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4956, 6714, 7866, 9264], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3840, 4902, 5778, 7080], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![5214, 8604, 9690, 12492], 10⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12000006, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0033Chunk01_first : w150D4Samples0033Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0033Chunk01_second : w150D4Samples0033Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0033Chunk01_third : w150D4Samples0033Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0033Chunk01_fourth : w150D4Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0033Chunk01_fifth : w150D4Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0033Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5454, 8244, 9480, 12822], 10⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨12000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2316, 3228, 4014, 4842], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0033Chunk02_first : w150D4Samples0033Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0033Chunk02_second : w150D4Samples0033Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0033Chunk02_third : w150D4Samples0033Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0033Chunk02_fourth : w150D4Samples0033Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0033Chunk02_fifth : w150D4Samples0033Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0033 : List (SampleRow 4) :=
  w150D4Samples0033Chunk01 ++ w150D4Samples0033Chunk02

theorem w150D4Samples0033_first {row : SampleRow 4} (h : row ∈ w150D4Samples0033) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0033.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0033, List.all_append, Bool.and_self,
      w150D4Samples0033Chunk01_first, w150D4Samples0033Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0033_second {row : SampleRow 4} (h : row ∈ w150D4Samples0033) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0033.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0033, List.all_append, Bool.and_self,
      w150D4Samples0033Chunk01_second, w150D4Samples0033Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0033_third {row : SampleRow 4} (h : row ∈ w150D4Samples0033) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0033.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0033, List.all_append, Bool.and_self,
      w150D4Samples0033Chunk01_third, w150D4Samples0033Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0033_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0033) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0033.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0033, List.all_append, Bool.and_self,
      w150D4Samples0033Chunk01_fourth, w150D4Samples0033Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0033_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0033) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0033.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0033, List.all_append, Bool.and_self,
      w150D4Samples0033Chunk01_fifth, w150D4Samples0033Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
