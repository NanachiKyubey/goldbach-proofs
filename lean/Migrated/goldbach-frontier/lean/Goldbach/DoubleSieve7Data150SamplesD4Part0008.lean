import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0026Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2876, 4044, 7270, 7410], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3662, 4284, 4520, 9134], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨5333344, 0⟩, ⟨10442308, 0⟩⟩⟩,
  ⟨⟨![5498, 7094, 7387, 16021], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨346154, 0⟩⟩⟩,
  ⟨⟨![4426, 6353, 6736, 14885], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨346154, 0⟩⟩⟩,
  ⟨⟨![3347, 4834, 4989, 12030], 7⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨10, 0⟩, ⟨346154, 0⟩⟩⟩]

theorem w150D4Samples0026Chunk01_first : w150D4Samples0026Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0026Chunk01_second : w150D4Samples0026Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0026Chunk01_third : w150D4Samples0026Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0026Chunk01_fourth : w150D4Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0026Chunk01_fifth : w150D4Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0026Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3257, 4789, 4854, 12300], 7⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨10, 0⟩, ⟨346154, 0⟩⟩⟩,
  ⟨⟨![1840, 2712, 2728, 7120], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨10, 0⟩, ⟨346154, 0⟩⟩⟩,
  ⟨⟨![2544, 3048, 3504, 5304], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨14666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![5066, 5862, 6986, 10886], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666676, 0⟩, ⟨2487178, 0⟩⟩⟩]

theorem w150D4Samples0026Chunk02_first : w150D4Samples0026Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0026Chunk02_second : w150D4Samples0026Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0026Chunk02_third : w150D4Samples0026Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0026Chunk02_fourth : w150D4Samples0026Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0026Chunk02_fifth : w150D4Samples0026Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0026 : List (SampleRow 4) :=
  w150D4Samples0026Chunk01 ++ w150D4Samples0026Chunk02

theorem w150D4Samples0026_first {row : SampleRow 4} (h : row ∈ w150D4Samples0026) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0026.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0026, List.all_append, Bool.and_self,
      w150D4Samples0026Chunk01_first, w150D4Samples0026Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0026_second {row : SampleRow 4} (h : row ∈ w150D4Samples0026) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0026.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0026, List.all_append, Bool.and_self,
      w150D4Samples0026Chunk01_second, w150D4Samples0026Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0026_third {row : SampleRow 4} (h : row ∈ w150D4Samples0026) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0026.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0026, List.all_append, Bool.and_self,
      w150D4Samples0026Chunk01_third, w150D4Samples0026Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0026_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0026) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0026.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0026, List.all_append, Bool.and_self,
      w150D4Samples0026Chunk01_fourth, w150D4Samples0026Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0026_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0026) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0026.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0026, List.all_append, Bool.and_self,
      w150D4Samples0026Chunk01_fifth, w150D4Samples0026Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0027Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4346, 5848, 6964, 11642], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![3458, 4276, 4936, 8930], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666676, 0⟩, ⟨9378204, 0⟩⟩⟩,
  ⟨⟨![2899, 4219, 4879, 9603], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨1057692, 0⟩⟩⟩,
  ⟨⟨![1877, 2757, 3197, 6569], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨1057692, 0⟩⟩⟩,
  ⟨⟨![3756, 4512, 5436, 7896], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6666676, 0⟩, ⟨2487178, 0⟩⟩⟩]

theorem w150D4Samples0027Chunk01_first : w150D4Samples0027Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0027Chunk01_second : w150D4Samples0027Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0027Chunk01_third : w150D4Samples0027Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0027Chunk01_fourth : w150D4Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0027Chunk01_fifth : w150D4Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0027Chunk02 : List (SampleRow 4) := [
  ⟨⟨![6136, 7216, 9060, 13588], 10⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![4204, 5848, 7248, 11500], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![2580, 3084, 3996, 4740], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D4Samples0027Chunk02_first : w150D4Samples0027Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0027Chunk02_second : w150D4Samples0027Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0027Chunk02_third : w150D4Samples0027Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0027Chunk02_fourth : w150D4Samples0027Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0027Chunk02_fifth : w150D4Samples0027Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0027 : List (SampleRow 4) :=
  w150D4Samples0027Chunk01 ++ w150D4Samples0027Chunk02

theorem w150D4Samples0027_first {row : SampleRow 4} (h : row ∈ w150D4Samples0027) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0027.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0027, List.all_append, Bool.and_self,
      w150D4Samples0027Chunk01_first, w150D4Samples0027Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0027_second {row : SampleRow 4} (h : row ∈ w150D4Samples0027) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0027.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0027, List.all_append, Bool.and_self,
      w150D4Samples0027Chunk01_second, w150D4Samples0027Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0027_third {row : SampleRow 4} (h : row ∈ w150D4Samples0027) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0027.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0027, List.all_append, Bool.and_self,
      w150D4Samples0027Chunk01_third, w150D4Samples0027Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0027_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0027) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0027.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0027, List.all_append, Bool.and_self,
      w150D4Samples0027Chunk01_fourth, w150D4Samples0027Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0027_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0027) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0027.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0027, List.all_append, Bool.and_self,
      w150D4Samples0027Chunk01_fifth, w150D4Samples0027Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0028Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4356, 6066, 7800, 10578], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![6236, 7254, 9776, 12734], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![6532, 8746, 11628, 16294], 12⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![3656, 4060, 5780, 8104], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4000, 5824, 7680, 11296], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩]

theorem w150D4Samples0028Chunk01_first : w150D4Samples0028Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0028Chunk01_second : w150D4Samples0028Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0028Chunk01_third : w150D4Samples0028Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0028Chunk01_fourth : w150D4Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0028Chunk01_fifth : w150D4Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0028Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2562, 3066, 4347, 4425], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3792, 4548, 6528, 6732], 6⟩, ⟨⟨8692302, 0⟩, ⟨16000000, 0⟩, ⟨8692306, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0028Chunk02_first : w150D4Samples0028Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0028Chunk02_second : w150D4Samples0028Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0028Chunk02_third : w150D4Samples0028Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0028Chunk02_fourth : w150D4Samples0028Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0028Chunk02_fifth : w150D4Samples0028Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0028 : List (SampleRow 4) :=
  w150D4Samples0028Chunk01 ++ w150D4Samples0028Chunk02

theorem w150D4Samples0028_first {row : SampleRow 4} (h : row ∈ w150D4Samples0028) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0028.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0028, List.all_append, Bool.and_self,
      w150D4Samples0028Chunk01_first, w150D4Samples0028Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0028_second {row : SampleRow 4} (h : row ∈ w150D4Samples0028) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0028.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0028, List.all_append, Bool.and_self,
      w150D4Samples0028Chunk01_second, w150D4Samples0028Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0028_third {row : SampleRow 4} (h : row ∈ w150D4Samples0028) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0028.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0028, List.all_append, Bool.and_self,
      w150D4Samples0028Chunk01_third, w150D4Samples0028Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0028_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0028) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0028.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0028, List.all_append, Bool.and_self,
      w150D4Samples0028Chunk01_fourth, w150D4Samples0028Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0028_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0028) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0028.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0028, List.all_append, Bool.and_self,
      w150D4Samples0028Chunk01_fifth, w150D4Samples0028Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0029Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4908, 5994, 8634, 9264], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538458, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5108, 5694, 8570, 9428], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1926, 3042, 4260, 5172], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨6666676, 0⟩, ⟨2487180, 0⟩⟩⟩,
  ⟨⟨![2940, 4392, 6288, 7980], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6666676, 0⟩, ⟨2487178, 0⟩⟩⟩,
  ⟨⟨![3168, 4512, 6492, 7428], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538458, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0029Chunk01_first : w150D4Samples0029Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0029Chunk01_second : w150D4Samples0029Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0029Chunk01_third : w150D4Samples0029Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0029Chunk01_fourth : w150D4Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0029Chunk01_fifth : w150D4Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0029Chunk02 : List (SampleRow 4) := [
  ⟨⟨![6834, 8402, 12728, 15236], 12⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3938, 5602, 8402, 10858], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666676, 0⟩, ⟨2487178, 0⟩⟩⟩]

theorem w150D4Samples0029Chunk02_first : w150D4Samples0029Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0029Chunk02_second : w150D4Samples0029Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0029Chunk02_third : w150D4Samples0029Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0029Chunk02_fourth : w150D4Samples0029Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0029Chunk02_fifth : w150D4Samples0029Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0029 : List (SampleRow 4) :=
  w150D4Samples0029Chunk01 ++ w150D4Samples0029Chunk02

theorem w150D4Samples0029_first {row : SampleRow 4} (h : row ∈ w150D4Samples0029) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0029.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0029, List.all_append, Bool.and_self,
      w150D4Samples0029Chunk01_first, w150D4Samples0029Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0029_second {row : SampleRow 4} (h : row ∈ w150D4Samples0029) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0029.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0029, List.all_append, Bool.and_self,
      w150D4Samples0029Chunk01_second, w150D4Samples0029Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0029_third {row : SampleRow 4} (h : row ∈ w150D4Samples0029) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0029.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0029, List.all_append, Bool.and_self,
      w150D4Samples0029Chunk01_third, w150D4Samples0029Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0029_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0029) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0029.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0029, List.all_append, Bool.and_self,
      w150D4Samples0029Chunk01_fourth, w150D4Samples0029Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0029_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0029) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0029.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0029, List.all_append, Bool.and_self,
      w150D4Samples0029Chunk01_fifth, w150D4Samples0029Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
