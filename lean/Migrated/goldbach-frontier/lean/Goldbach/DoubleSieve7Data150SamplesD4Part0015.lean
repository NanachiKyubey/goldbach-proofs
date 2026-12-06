import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0051Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5398, 5742, 7190, 10470], 8⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨8000006, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![6064, 6528, 7640, 12168], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666672, 0⟩, ⟨9781620, 0⟩⟩⟩,
  ⟨⟨![5392, 5820, 6700, 10888], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666672, 0⟩, ⟨15422646, 0⟩⟩⟩,
  ⟨⟨![4046, 4060, 5390, 8104], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨8000006, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![4044, 4248, 4908, 8400], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666672, 0⟩, ⟨15422646, 0⟩⟩⟩]

theorem w150D4Samples0051Chunk01_first : w150D4Samples0051Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0051Chunk01_second : w150D4Samples0051Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0051Chunk01_third : w150D4Samples0051Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0051Chunk01_fourth : w150D4Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0051Chunk01_fifth : w150D4Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0051Chunk02 : List (SampleRow 4) := [
  ⟨⟨![6738, 7202, 9050, 13010], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![2690, 2706, 3602, 5402], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![2700, 3140, 4052, 4508], 4⟩, ⟨⟨7846148, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩]

theorem w150D4Samples0051Chunk02_first : w150D4Samples0051Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0051Chunk02_second : w150D4Samples0051Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0051Chunk02_third : w150D4Samples0051Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0051Chunk02_fourth : w150D4Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0051Chunk02_fifth : w150D4Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0051 : List (SampleRow 4) :=
  w150D4Samples0051Chunk01 ++ w150D4Samples0051Chunk02

theorem w150D4Samples0051_first {row : SampleRow 4} (h : row ∈ w150D4Samples0051) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0051.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0051, List.all_append, Bool.and_self,
      w150D4Samples0051Chunk01_first, w150D4Samples0051Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0051_second {row : SampleRow 4} (h : row ∈ w150D4Samples0051) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0051.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0051, List.all_append, Bool.and_self,
      w150D4Samples0051Chunk01_second, w150D4Samples0051Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0051_third {row : SampleRow 4} (h : row ∈ w150D4Samples0051) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0051.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0051, List.all_append, Bool.and_self,
      w150D4Samples0051Chunk01_third, w150D4Samples0051Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0051_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0051) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0051.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0051, List.all_append, Bool.and_self,
      w150D4Samples0051Chunk01_fourth, w150D4Samples0051Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0051_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0051) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0051.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0051, List.all_append, Bool.and_self,
      w150D4Samples0051Chunk01_fifth, w150D4Samples0051Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0052Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4720, 5350, 6946, 8184], 7⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![6740, 7272, 9584, 12404], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![4044, 4532, 6420, 6604], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![5392, 5900, 8540, 8968], 8⟩, ⟨⟨11846148, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨6, 0⟩, ⟨6217518, 0⟩⟩⟩,
  ⟨⟨![4048, 4402, 6390, 6760], 6⟩, ⟨⟨7846148, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩]

theorem w150D4Samples0052Chunk01_first : w150D4Samples0052Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0052Chunk01_second : w150D4Samples0052Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0052Chunk01_third : w150D4Samples0052Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0052Chunk01_fourth : w150D4Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0052Chunk01_fifth : w150D4Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0052Chunk02 : List (SampleRow 4) := [
  ⟨⟨![6740, 7060, 10620, 11580], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩,
  ⟨⟨![4044, 4128, 6156, 7272], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨6, 0⟩, ⟨6217516, 0⟩⟩⟩]

theorem w150D4Samples0052Chunk02_first : w150D4Samples0052Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0052Chunk02_second : w150D4Samples0052Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0052Chunk02_third : w150D4Samples0052Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0052Chunk02_fourth : w150D4Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0052Chunk02_fifth : w150D4Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0052 : List (SampleRow 4) :=
  w150D4Samples0052Chunk01 ++ w150D4Samples0052Chunk02

theorem w150D4Samples0052_first {row : SampleRow 4} (h : row ∈ w150D4Samples0052) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0052.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0052, List.all_append, Bool.and_self,
      w150D4Samples0052Chunk01_first, w150D4Samples0052Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0052_second {row : SampleRow 4} (h : row ∈ w150D4Samples0052) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0052.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0052, List.all_append, Bool.and_self,
      w150D4Samples0052Chunk01_second, w150D4Samples0052Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0052_third {row : SampleRow 4} (h : row ∈ w150D4Samples0052) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0052.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0052, List.all_append, Bool.and_self,
      w150D4Samples0052Chunk01_third, w150D4Samples0052Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0052_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0052) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0052.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0052, List.all_append, Bool.and_self,
      w150D4Samples0052Chunk01_fourth, w150D4Samples0052Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0052_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0052) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0052.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0052, List.all_append, Bool.and_self,
      w150D4Samples0052Chunk01_fifth, w150D4Samples0052Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0053Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4716, 4784, 7838, 7862], 7⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨6, 0⟩, ⟨6217520, 0⟩⟩⟩,
  ⟨⟨![4048, 4076, 6716, 6760], 6⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨6, 0⟩, ⟨6217518, 0⟩⟩⟩,
  ⟨⟨![4044, 4068, 6708, 6780], 6⟩, ⟨⟨15846148, 0⟩, ⟨16000000, 0⟩, ⟨15846148, 0⟩, ⟨6, 0⟩, ⟨6217518, 0⟩⟩⟩,
  ⟨⟨![2700, 3594, 3598, 4508], 4⟩, ⟨⟨22615374, 0⟩, ⟨32000000, 0⟩, ⟨22615380, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4044, 5178, 5318, 7060], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨16000000, 0⟩, ⟨2153842, 0⟩⟩⟩]

theorem w150D4Samples0053Chunk01_first : w150D4Samples0053Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0053Chunk01_second : w150D4Samples0053Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0053Chunk01_third : w150D4Samples0053Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0053Chunk01_fourth : w150D4Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0053Chunk01_fifth : w150D4Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0053Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4048, 5172, 5392, 6988], 6⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538452, 0⟩, ⟨8000000, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![2700, 3590, 3594, 4516], 4⟩, ⟨⟨19076916, 0⟩, ⟨32000000, 0⟩, ⟨19076914, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![6740, 8102, 8474, 12684], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨20000000, 0⟩, ⟨2153842, 0⟩⟩⟩,
  ⟨⟨![4048, 4838, 5392, 7322], 6⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538452, 0⟩, ⟨8000000, 0⟩, ⟨1076918, 0⟩⟩⟩]

theorem w150D4Samples0053Chunk02_first : w150D4Samples0053Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0053Chunk02_second : w150D4Samples0053Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0053Chunk02_third : w150D4Samples0053Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0053Chunk02_fourth : w150D4Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0053Chunk02_fifth : w150D4Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0053 : List (SampleRow 4) :=
  w150D4Samples0053Chunk01 ++ w150D4Samples0053Chunk02

theorem w150D4Samples0053_first {row : SampleRow 4} (h : row ∈ w150D4Samples0053) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0053.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0053, List.all_append, Bool.and_self,
      w150D4Samples0053Chunk01_first, w150D4Samples0053Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0053_second {row : SampleRow 4} (h : row ∈ w150D4Samples0053) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0053.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0053, List.all_append, Bool.and_self,
      w150D4Samples0053Chunk01_second, w150D4Samples0053Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0053_third {row : SampleRow 4} (h : row ∈ w150D4Samples0053) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0053.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0053, List.all_append, Bool.and_self,
      w150D4Samples0053Chunk01_third, w150D4Samples0053Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0053_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0053) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0053.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0053, List.all_append, Bool.and_self,
      w150D4Samples0053Chunk01_fourth, w150D4Samples0053Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0053_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0053) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0053.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0053, List.all_append, Bool.and_self,
      w150D4Samples0053Chunk01_fifth, w150D4Samples0053Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
