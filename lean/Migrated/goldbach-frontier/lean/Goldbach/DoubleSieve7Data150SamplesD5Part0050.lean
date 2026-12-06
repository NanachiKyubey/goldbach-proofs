import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0251Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3840, 5392, 5600, 6480, 7488], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨10666692, 0⟩, ⟨13634176, 0⟩⟩⟩,
  ⟨⟨![4784, 6744, 8008, 8120, 8344], 10⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨48000014, 0⟩, ⟨0, 14⟩⟩⟩,
  ⟨⟨![6302, 6979, 7404, 7600, 7715], 10⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615404⟩, ⟨32000042, 0⟩, ⟨48326928, 0⟩⟩⟩]

theorem w150D5Samples0251Chunk01_first : w150D5Samples0251Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0251Chunk01_second : w150D5Samples0251Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0251Chunk01_third : w150D5Samples0251Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0251Chunk01_fourth : w150D5Samples0251Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0251Chunk01_fifth : w150D5Samples0251Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0251Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4982, 5576, 5781, 5977, 6484], 8⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨48000038, 0⟩, ⟨45134616, 0⟩⟩⟩]

theorem w150D5Samples0251Chunk02_first : w150D5Samples0251Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0251Chunk02_second : w150D5Samples0251Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0251Chunk02_third : w150D5Samples0251Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0251Chunk02_fourth : w150D5Samples0251Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0251Chunk02_fifth : w150D5Samples0251Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0251 : List (SampleRow 5) :=
  w150D5Samples0251Chunk01 ++ w150D5Samples0251Chunk02

theorem w150D5Samples0251_first {row : SampleRow 5} (h : row ∈ w150D5Samples0251) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0251.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0251, List.all_append, Bool.and_self,
      w150D5Samples0251Chunk01_first, w150D5Samples0251Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0251_second {row : SampleRow 5} (h : row ∈ w150D5Samples0251) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0251.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0251, List.all_append, Bool.and_self,
      w150D5Samples0251Chunk01_second, w150D5Samples0251Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0251_third {row : SampleRow 5} (h : row ∈ w150D5Samples0251) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0251.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0251, List.all_append, Bool.and_self,
      w150D5Samples0251Chunk01_third, w150D5Samples0251Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0251_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0251) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0251.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0251, List.all_append, Bool.and_self,
      w150D5Samples0251Chunk01_fourth, w150D5Samples0251Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0251_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0251) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0251.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0251, List.all_append, Bool.and_self,
      w150D5Samples0251Chunk01_fifth, w150D5Samples0251Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0252Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5548, 6210, 6352, 6784, 7506], 9⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076946⟩, ⟨42666704, 0⟩, ⟨32923078, 0⟩⟩⟩,
  ⟨⟨![4684, 5526, 5770, 5896, 6924], 8⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538486⟩, ⟨37333370, 0⟩, ⟨20711540, 0⟩⟩⟩,
  ⟨⟨![7824, 9711, 10049, 10358, 12458], 14⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨32000036, 0⟩, ⟨8500002, 0⟩⟩⟩]

theorem w150D5Samples0252Chunk01_first : w150D5Samples0252Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0252Chunk01_second : w150D5Samples0252Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0252Chunk01_third : w150D5Samples0252Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0252Chunk01_fourth : w150D5Samples0252Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0252Chunk01_fifth : w150D5Samples0252Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0252 : List (SampleRow 5) :=
  w150D5Samples0252Chunk01

theorem w150D5Samples0252_first {row : SampleRow 5} (h : row ∈ w150D5Samples0252) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0252.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0252, List.all_append, Bool.and_self,
      w150D5Samples0252Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0252_second {row : SampleRow 5} (h : row ∈ w150D5Samples0252) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0252.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0252, List.all_append, Bool.and_self,
      w150D5Samples0252Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0252_third {row : SampleRow 5} (h : row ∈ w150D5Samples0252) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0252.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0252, List.all_append, Bool.and_self,
      w150D5Samples0252Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0252_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0252) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0252.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0252, List.all_append, Bool.and_self,
      w150D5Samples0252Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0252_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0252) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0252.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0252, List.all_append, Bool.and_self,
      w150D5Samples0252Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0253Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7400, 9708, 10124, 10496, 12672], 14⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨8000036, 0⟩, ⟨8500002, 0⟩⟩⟩,
  ⟨⟨![5416, 7585, 7832, 8233, 10534], 11⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨8000036, 0⟩, ⟨8500002, 0⟩⟩⟩,
  ⟨⟨![2382, 3414, 3465, 3567, 5172], 5⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨8000036, 0⟩, ⟨8500002, 0⟩⟩⟩]

theorem w150D5Samples0253Chunk01_first : w150D5Samples0253Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0253Chunk01_second : w150D5Samples0253Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0253Chunk01_third : w150D5Samples0253Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0253Chunk01_fourth : w150D5Samples0253Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0253Chunk01_fifth : w150D5Samples0253Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0253 : List (SampleRow 5) :=
  w150D5Samples0253Chunk01

theorem w150D5Samples0253_first {row : SampleRow 5} (h : row ∈ w150D5Samples0253) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0253.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0253, List.all_append, Bool.and_self,
      w150D5Samples0253Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0253_second {row : SampleRow 5} (h : row ∈ w150D5Samples0253) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0253.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0253, List.all_append, Bool.and_self,
      w150D5Samples0253Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0253_third {row : SampleRow 5} (h : row ∈ w150D5Samples0253) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0253.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0253, List.all_append, Bool.and_self,
      w150D5Samples0253Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0253_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0253) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0253.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0253, List.all_append, Bool.and_self,
      w150D5Samples0253Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0253_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0253) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0253.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0253, List.all_append, Bool.and_self,
      w150D5Samples0253Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
