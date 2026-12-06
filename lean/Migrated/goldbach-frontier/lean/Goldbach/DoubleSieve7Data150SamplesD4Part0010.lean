import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0034Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3738, 4800, 5778, 7284], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2910, 4890, 5646, 8154], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1902, 3222, 3726, 5550], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨8000006, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4920, 6768, 8409, 8703], 8⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5844, 8352, 10584, 11220], 10⟩, ⟨⟨13307686, 0⟩, ⟨16000000, 0⟩, ⟨13307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0034Chunk01_first : w150D4Samples0034Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0034Chunk01_second : w150D4Samples0034Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0034Chunk01_third : w150D4Samples0034Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0034Chunk01_fourth : w150D4Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0034Chunk01_fifth : w150D4Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0034Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2970, 5256, 6318, 7056], 6⟩, ⟨⟨2307688, 0⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨8000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5676, 8184, 10560, 11580], 10⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846148, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0034Chunk02_first : w150D4Samples0034Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0034Chunk02_second : w150D4Samples0034Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0034Chunk02_third : w150D4Samples0034Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0034Chunk02_fourth : w150D4Samples0034Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0034Chunk02_fifth : w150D4Samples0034Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0034 : List (SampleRow 4) :=
  w150D4Samples0034Chunk01 ++ w150D4Samples0034Chunk02

theorem w150D4Samples0034_first {row : SampleRow 4} (h : row ∈ w150D4Samples0034) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0034.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0034, List.all_append, Bool.and_self,
      w150D4Samples0034Chunk01_first, w150D4Samples0034Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0034_second {row : SampleRow 4} (h : row ∈ w150D4Samples0034) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0034.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0034, List.all_append, Bool.and_self,
      w150D4Samples0034Chunk01_second, w150D4Samples0034Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0034_third {row : SampleRow 4} (h : row ∈ w150D4Samples0034) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0034.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0034, List.all_append, Bool.and_self,
      w150D4Samples0034Chunk01_third, w150D4Samples0034Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0034_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0034) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0034.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0034, List.all_append, Bool.and_self,
      w150D4Samples0034Chunk01_fourth, w150D4Samples0034Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0034_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0034) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0034.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0034, List.all_append, Bool.and_self,
      w150D4Samples0034Chunk01_fifth, w150D4Samples0034Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0035Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3882, 6714, 8346, 9858], 8⟩, ⟨⟨2307688, 0⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨12000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3126, 4800, 6390, 7284], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846148, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3546, 5946, 7842, 7866], 7⟩, ⟨⟨12461530, 0⟩, ⟨16000000, 0⟩, ⟨12461534, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3936, 6576, 8976, 9312], 8⟩, ⟨⟨10999994, 0⟩, ⟨16000000, 0⟩, ⟨10999994, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2808, 4788, 6732, 7272], 6⟩, ⟨⟨10999994, 0⟩, ⟨16000000, 0⟩, ⟨10999994, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0035Chunk01_first : w150D4Samples0035Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0035Chunk01_second : w150D4Samples0035Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0035Chunk01_third : w150D4Samples0035Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0035Chunk01_fourth : w150D4Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0035Chunk01_fifth : w150D4Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0035Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2868, 4848, 6849, 7035], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1854, 3174, 4542, 4830], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2628, 3630, 3642, 4500], 4⟩, ⟨⟨846152, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4392, 6330, 6354, 8124], 7⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0035Chunk02_first : w150D4Samples0035Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0035Chunk02_second : w150D4Samples0035Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0035Chunk02_third : w150D4Samples0035Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0035Chunk02_fourth : w150D4Samples0035Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0035Chunk02_fifth : w150D4Samples0035Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0035 : List (SampleRow 4) :=
  w150D4Samples0035Chunk01 ++ w150D4Samples0035Chunk02

theorem w150D4Samples0035_first {row : SampleRow 4} (h : row ∈ w150D4Samples0035) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0035.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0035, List.all_append, Bool.and_self,
      w150D4Samples0035Chunk01_first, w150D4Samples0035Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0035_second {row : SampleRow 4} (h : row ∈ w150D4Samples0035) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0035.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0035, List.all_append, Bool.and_self,
      w150D4Samples0035Chunk01_second, w150D4Samples0035Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0035_third {row : SampleRow 4} (h : row ∈ w150D4Samples0035) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0035.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0035, List.all_append, Bool.and_self,
      w150D4Samples0035Chunk01_third, w150D4Samples0035Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0035_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0035) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0035.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0035, List.all_append, Bool.and_self,
      w150D4Samples0035Chunk01_fourth, w150D4Samples0035Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0035_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0035) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0035.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0035, List.all_append, Bool.and_self,
      w150D4Samples0035Chunk01_fifth, w150D4Samples0035Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0036Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3132, 5424, 5448, 7596], 6⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨4000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3768, 5436, 5892, 6504], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3630, 5448, 5778, 6744], 6⟩, ⟨⟨846152, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3666, 5424, 5790, 6720], 6⟩, ⟨⟨0, 846156⟩, ⟨0, 0⟩, ⟨0, 846156⟩, ⟨6, 0⟩, ⟨846154, 0⟩⟩⟩,
  ⟨⟨![4536, 7248, 7704, 9312], 8⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0036Chunk01_first : w150D4Samples0036Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0036Chunk01_second : w150D4Samples0036Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0036Chunk01_third : w150D4Samples0036Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0036Chunk01_fourth : w150D4Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0036Chunk01_fifth : w150D4Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0036Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3948, 7248, 7704, 9900], 8⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨4000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4032, 6336, 7308, 7524], 7⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3030, 5448, 6378, 6744], 6⟩, ⟨⟨846152, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0036Chunk02_first : w150D4Samples0036Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0036Chunk02_second : w150D4Samples0036Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0036Chunk02_third : w150D4Samples0036Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0036Chunk02_fourth : w150D4Samples0036Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0036Chunk02_fifth : w150D4Samples0036Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0036 : List (SampleRow 4) :=
  w150D4Samples0036Chunk01 ++ w150D4Samples0036Chunk02

theorem w150D4Samples0036_first {row : SampleRow 4} (h : row ∈ w150D4Samples0036) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0036.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0036, List.all_append, Bool.and_self,
      w150D4Samples0036Chunk01_first, w150D4Samples0036Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0036_second {row : SampleRow 4} (h : row ∈ w150D4Samples0036) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0036.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0036, List.all_append, Bool.and_self,
      w150D4Samples0036Chunk01_second, w150D4Samples0036Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0036_third {row : SampleRow 4} (h : row ∈ w150D4Samples0036) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0036.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0036, List.all_append, Bool.and_self,
      w150D4Samples0036Chunk01_third, w150D4Samples0036Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0036_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0036) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0036.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0036, List.all_append, Bool.and_self,
      w150D4Samples0036Chunk01_fourth, w150D4Samples0036Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0036_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0036) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0036.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0036, List.all_append, Bool.and_self,
      w150D4Samples0036Chunk01_fifth, w150D4Samples0036Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
