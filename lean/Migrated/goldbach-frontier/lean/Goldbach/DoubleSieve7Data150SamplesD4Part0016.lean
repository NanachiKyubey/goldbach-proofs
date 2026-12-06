import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0054Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4044, 4720, 4728, 8108], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨16000000, 0⟩, ⟨2153842, 0⟩⟩⟩,
  ⟨⟨![2700, 3596, 3644, 4460], 4⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4044, 5368, 5452, 6736], 6⟩, ⟨⟨14153840, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨0, 0⟩, ⟨1076920, 0⟩⟩⟩,
  ⟨⟨![4048, 5352, 5440, 6760], 6⟩, ⟨⟨10153840, 0⟩, ⟨16000000, 0⟩, ⟨10153842, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![4048, 5392, 5436, 6724], 6⟩, ⟨⟨12461532, 0⟩, ⟨16000000, 0⟩, ⟨12461536, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩⟩⟩]

theorem w150D4Samples0054Chunk01_first : w150D4Samples0054Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0054Chunk01_second : w150D4Samples0054Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0054Chunk01_third : w150D4Samples0054Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0054Chunk01_fourth : w150D4Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0054Chunk01_fifth : w150D4Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0054Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2700, 3592, 3604, 4504], 4⟩, ⟨⟨8461532, 0⟩, ⟨16000000, 0⟩, ⟨8461536, 0⟩, ⟨0, 0⟩, ⟨846148, 0⟩⟩⟩,
  ⟨⟨![5392, 6848, 7248, 9312], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![5392, 6424, 7248, 9736], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![2700, 3596, 4050, 4054], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D4Samples0054Chunk02_first : w150D4Samples0054Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0054Chunk02_second : w150D4Samples0054Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0054Chunk02_third : w150D4Samples0054Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0054Chunk02_fourth : w150D4Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0054Chunk02_fifth : w150D4Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0054 : List (SampleRow 4) :=
  w150D4Samples0054Chunk01 ++ w150D4Samples0054Chunk02

theorem w150D4Samples0054_first {row : SampleRow 4} (h : row ∈ w150D4Samples0054) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0054.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0054, List.all_append, Bool.and_self,
      w150D4Samples0054Chunk01_first, w150D4Samples0054Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0054_second {row : SampleRow 4} (h : row ∈ w150D4Samples0054) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0054.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0054, List.all_append, Bool.and_self,
      w150D4Samples0054Chunk01_second, w150D4Samples0054Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0054_third {row : SampleRow 4} (h : row ∈ w150D4Samples0054) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0054.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0054, List.all_append, Bool.and_self,
      w150D4Samples0054Chunk01_third, w150D4Samples0054Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0054_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0054) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0054.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0054, List.all_append, Bool.and_self,
      w150D4Samples0054Chunk01_fourth, w150D4Samples0054Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0054_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0054) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0054.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0054, List.all_append, Bool.and_self,
      w150D4Samples0054Chunk01_fifth, w150D4Samples0054Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0055Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4044, 5184, 5880, 6492], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846150, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![4048, 5392, 5774, 6386], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5392, 6736, 7704, 8968], 8⟩, ⟨⟨14153840, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨0, 0⟩, ⟨1076920, 0⟩⟩⟩,
  ⟨⟨![4048, 5018, 5774, 6760], 6⟩, ⟨⟨10153840, 0⟩, ⟨16000000, 0⟩, ⟨10153842, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![5392, 6544, 7552, 9312], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩]

theorem w150D4Samples0055Chunk01_first : w150D4Samples0055Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0055Chunk01_second : w150D4Samples0055Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0055Chunk01_third : w150D4Samples0055Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0055Chunk01_fourth : w150D4Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0055Chunk01_fifth : w150D4Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0055Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4044, 4772, 5528, 7256], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![5392, 6532, 8244, 8632], 8⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨0, 0⟩, ⟨1076918, 0⟩⟩⟩,
  ⟨⟨![4044, 4736, 6104, 6716], 6⟩, ⟨⟨16461532, 0⟩, ⟨16000000, 0⟩, ⟨16461534, 0⟩, ⟨0, 0⟩, ⟨1076920, 0⟩⟩⟩]

theorem w150D4Samples0055Chunk02_first : w150D4Samples0055Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0055Chunk02_second : w150D4Samples0055Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0055Chunk02_third : w150D4Samples0055Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0055Chunk02_fourth : w150D4Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0055Chunk02_fifth : w150D4Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0055 : List (SampleRow 4) :=
  w150D4Samples0055Chunk01 ++ w150D4Samples0055Chunk02

theorem w150D4Samples0055_first {row : SampleRow 4} (h : row ∈ w150D4Samples0055) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0055.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0055, List.all_append, Bool.and_self,
      w150D4Samples0055Chunk01_first, w150D4Samples0055Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0055_second {row : SampleRow 4} (h : row ∈ w150D4Samples0055) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0055.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0055, List.all_append, Bool.and_self,
      w150D4Samples0055Chunk01_second, w150D4Samples0055Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0055_third {row : SampleRow 4} (h : row ∈ w150D4Samples0055) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0055.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0055, List.all_append, Bool.and_self,
      w150D4Samples0055Chunk01_third, w150D4Samples0055Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0055_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0055) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0055.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0055, List.all_append, Bool.and_self,
      w150D4Samples0055Chunk01_fourth, w150D4Samples0055Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0055_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0055) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0055.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0055, List.all_append, Bool.and_self,
      w150D4Samples0055Chunk01_fifth, w150D4Samples0055Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0056Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4720, 6334, 6366, 7780], 7⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4044, 5410, 5430, 6716], 6⟩, ⟨⟨615382, 0⟩, ⟨0, 0⟩, ⟨615384, 0⟩, ⟨0, 0⟩, ⟨1692304, 0⟩⟩⟩,
  ⟨⟨![4720, 6348, 7050, 7082], 7⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5392, 7248, 7672, 8488], 8⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![6744, 9460, 9826, 9970], 10⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D4Samples0056Chunk01_first : w150D4Samples0056Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0056Chunk01_second : w150D4Samples0056Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0056Chunk01_third : w150D4Samples0056Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0056Chunk01_fourth : w150D4Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0056Chunk01_fifth : w150D4Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0056Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4044, 5560, 5736, 6260], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2946, 3054, 3108, 5292], 4⟩, ⟨⟨0, 9538470⟩, ⟨0, 16000000⟩, ⟨0, 9538466⟩, ⟨16000010, 0⟩, ⟨9538464, 0⟩⟩⟩,
  ⟨⟨![5655, 6069, 6202, 10874], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨8000010, 0⟩, ⟨9538464, 0⟩⟩⟩]

theorem w150D4Samples0056Chunk02_first : w150D4Samples0056Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0056Chunk02_second : w150D4Samples0056Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0056Chunk02_third : w150D4Samples0056Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0056Chunk02_fourth : w150D4Samples0056Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0056Chunk02_fifth : w150D4Samples0056Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0056 : List (SampleRow 4) :=
  w150D4Samples0056Chunk01 ++ w150D4Samples0056Chunk02

theorem w150D4Samples0056_first {row : SampleRow 4} (h : row ∈ w150D4Samples0056) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0056.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0056, List.all_append, Bool.and_self,
      w150D4Samples0056Chunk01_first, w150D4Samples0056Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0056_second {row : SampleRow 4} (h : row ∈ w150D4Samples0056) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0056.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0056, List.all_append, Bool.and_self,
      w150D4Samples0056Chunk01_second, w150D4Samples0056Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0056_third {row : SampleRow 4} (h : row ∈ w150D4Samples0056) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0056.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0056, List.all_append, Bool.and_self,
      w150D4Samples0056Chunk01_third, w150D4Samples0056Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0056_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0056) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0056.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0056, List.all_append, Bool.and_self,
      w150D4Samples0056Chunk01_fourth, w150D4Samples0056Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0056_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0056) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0056.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0056, List.all_append, Bool.and_self,
      w150D4Samples0056Chunk01_fifth, w150D4Samples0056Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
