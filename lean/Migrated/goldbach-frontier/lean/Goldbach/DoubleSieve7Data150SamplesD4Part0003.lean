import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0008Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3054, 3658, 4072, 10816], 6⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨9153840, 0⟩, ⟨6444456, 0⟩, ⟨9680338, 0⟩⟩⟩,
  ⟨⟨![4893, 5359, 7310, 18438], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨6846148, 0⟩, ⟨6444456, 0⟩, ⟨10567090, 0⟩⟩⟩,
  ⟨⟨![4809, 5107, 7298, 18786], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨6846148, 0⟩, ⟨6444456, 0⟩, ⟨10567090, 0⟩⟩⟩,
  ⟨⟨![3282, 3421, 4871, 13626], 7⟩, ⟨⟨0, 5230780⟩, ⟨0, 0⟩, ⟨3923072, 0⟩, ⟨6444456, 0⟩, ⟨10567090, 0⟩⟩⟩,
  ⟨⟨![2321, 2362, 3421, 9896], 5⟩, ⟨⟨0, 7846164⟩, ⟨0, 24000000⟩, ⟨1307688, 0⟩, ⟨30444456, 0⟩, ⟨10567090, 0⟩⟩⟩]

theorem w150D4Samples0008Chunk01_first : w150D4Samples0008Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0008Chunk01_second : w150D4Samples0008Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0008Chunk01_third : w150D4Samples0008Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0008Chunk01_fourth : w150D4Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0008Chunk01_fifth : w150D4Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0008Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3555, 3825, 5058, 9162], 6⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨8000010, 0⟩, ⟨9551278, 0⟩⟩⟩,
  ⟨⟨![3555, 4122, 6210, 11313], 7⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![5973, 6786, 9240, 17601], 11⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0008Chunk02_first : w150D4Samples0008Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0008Chunk02_second : w150D4Samples0008Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0008Chunk02_third : w150D4Samples0008Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0008Chunk02_fourth : w150D4Samples0008Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0008Chunk02_fifth : w150D4Samples0008Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0008 : List (SampleRow 4) :=
  w150D4Samples0008Chunk01 ++ w150D4Samples0008Chunk02

theorem w150D4Samples0008_first {row : SampleRow 4} (h : row ∈ w150D4Samples0008) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0008.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0008, List.all_append, Bool.and_self,
      w150D4Samples0008Chunk01_first, w150D4Samples0008Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0008_second {row : SampleRow 4} (h : row ∈ w150D4Samples0008) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0008.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0008, List.all_append, Bool.and_self,
      w150D4Samples0008Chunk01_second, w150D4Samples0008Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0008_third {row : SampleRow 4} (h : row ∈ w150D4Samples0008) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0008.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0008, List.all_append, Bool.and_self,
      w150D4Samples0008Chunk01_third, w150D4Samples0008Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0008_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0008) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0008.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0008, List.all_append, Bool.and_self,
      w150D4Samples0008Chunk01_fourth, w150D4Samples0008Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0008_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0008) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0008.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0008, List.all_append, Bool.and_self,
      w150D4Samples0008Chunk01_fifth, w150D4Samples0008Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0009Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4518, 5187, 7806, 14889], 9⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4770, 5505, 7236, 14889], 9⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![5931, 6645, 10026, 20598], 12⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![3060, 3660, 4740, 10140], 6⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4833, 5175, 8430, 17562], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0009Chunk01_first : w150D4Samples0009Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0009Chunk01_second : w150D4Samples0009Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0009Chunk01_third : w150D4Samples0009Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0009Chunk01_fourth : w150D4Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0009Chunk01_fifth : w150D4Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0009Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3768, 4008, 6732, 14292], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![2826, 3006, 4896, 10872], 6⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨5692298, 0⟩, ⟨10, 0⟩, ⟨13141876, 0⟩⟩⟩]

theorem w150D4Samples0009Chunk02_first : w150D4Samples0009Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0009Chunk02_second : w150D4Samples0009Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0009Chunk02_third : w150D4Samples0009Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0009Chunk02_fourth : w150D4Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0009Chunk02_fifth : w150D4Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0009 : List (SampleRow 4) :=
  w150D4Samples0009Chunk01 ++ w150D4Samples0009Chunk02

theorem w150D4Samples0009_first {row : SampleRow 4} (h : row ∈ w150D4Samples0009) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0009.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0009, List.all_append, Bool.and_self,
      w150D4Samples0009Chunk01_first, w150D4Samples0009Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0009_second {row : SampleRow 4} (h : row ∈ w150D4Samples0009) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0009.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0009, List.all_append, Bool.and_self,
      w150D4Samples0009Chunk01_second, w150D4Samples0009Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0009_third {row : SampleRow 4} (h : row ∈ w150D4Samples0009) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0009.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0009, List.all_append, Bool.and_self,
      w150D4Samples0009Chunk01_third, w150D4Samples0009Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0009_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0009) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0009.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0009, List.all_append, Bool.and_self,
      w150D4Samples0009Chunk01_fourth, w150D4Samples0009Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0009_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0009) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0009.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0009, List.all_append, Bool.and_self,
      w150D4Samples0009Chunk01_fifth, w150D4Samples0009Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0010Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3276, 3399, 5625, 12900], 7⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨5692298, 0⟩, ⟨10, 0⟩, ⟨13141876, 0⟩⟩⟩,
  ⟨⟨![2325, 2370, 3975, 9330], 5⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨5692298, 0⟩, ⟨10, 0⟩, ⟨13141876, 0⟩⟩⟩,
  ⟨⟨![3366, 3762, 5436, 9036], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨9551278, 0⟩⟩⟩,
  ⟨⟨![5070, 5784, 9060, 16086], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![3060, 3660, 5424, 9456], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0010Chunk01_first : w150D4Samples0010Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0010Chunk01_second : w150D4Samples0010Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0010Chunk01_third : w150D4Samples0010Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0010Chunk01_fourth : w150D4Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0010Chunk01_fifth : w150D4Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0010Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4962, 5460, 9060, 16518], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4734, 5004, 9060, 17202], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨2307684, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4188, 4278, 8148, 15786], 9⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨2307684, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0010Chunk02_first : w150D4Samples0010Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0010Chunk02_second : w150D4Samples0010Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0010Chunk02_third : w150D4Samples0010Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0010Chunk02_fourth : w150D4Samples0010Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0010Chunk02_fifth : w150D4Samples0010Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0010 : List (SampleRow 4) :=
  w150D4Samples0010Chunk01 ++ w150D4Samples0010Chunk02

theorem w150D4Samples0010_first {row : SampleRow 4} (h : row ∈ w150D4Samples0010) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0010.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0010, List.all_append, Bool.and_self,
      w150D4Samples0010Chunk01_first, w150D4Samples0010Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0010_second {row : SampleRow 4} (h : row ∈ w150D4Samples0010) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0010.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0010, List.all_append, Bool.and_self,
      w150D4Samples0010Chunk01_second, w150D4Samples0010Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0010_third {row : SampleRow 4} (h : row ∈ w150D4Samples0010) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0010.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0010, List.all_append, Bool.and_self,
      w150D4Samples0010Chunk01_third, w150D4Samples0010Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0010_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0010) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0010.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0010, List.all_append, Bool.and_self,
      w150D4Samples0010Chunk01_fourth, w150D4Samples0010Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0010_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0010) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0010.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0010, List.all_append, Bool.and_self,
      w150D4Samples0010Chunk01_fifth, w150D4Samples0010Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
