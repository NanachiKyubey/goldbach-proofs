import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0011Chunk01 : List (SampleRow 4) := [
  ⟨⟨![1830, 1842, 3612, 7116], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨2307684, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![2514, 2598, 3972, 5316], 4⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3681, 3867, 5898, 8154], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![1926, 2436, 3954, 6084], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨4775636, 0⟩⟩⟩,
  ⟨⟨![2535, 2841, 4866, 7758], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨9551278, 0⟩⟩⟩]

theorem w150D4Samples0011Chunk01_first : w150D4Samples0011Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk01_second : w150D4Samples0011Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk01_third : w150D4Samples0011Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk01_fourth : w150D4Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk01_fifth : w150D4Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0011Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2688, 3198, 4866, 7248], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨4775636, 0⟩⟩⟩,
  ⟨⟨![2232, 2436, 3750, 5982], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨9551278, 0⟩⟩⟩,
  ⟨⟨![2385, 2487, 3954, 5574], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4905, 5403, 9630, 16062], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4797, 5079, 9618, 16506], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0011Chunk02_first : w150D4Samples0011Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk02_second : w150D4Samples0011Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk02_third : w150D4Samples0011Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk02_fourth : w150D4Samples0011Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk02_fifth : w150D4Samples0011Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0011Chunk03 : List (SampleRow 4) := [
  ⟨⟨![3270, 3393, 6507, 12030], 7⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨2307684, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0011Chunk03_first : w150D4Samples0011Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk03_second : w150D4Samples0011Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk03_third : w150D4Samples0011Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk03_fourth : w150D4Samples0011Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0011Chunk03_fifth : w150D4Samples0011Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0011 : List (SampleRow 4) :=
  w150D4Samples0011Chunk01 ++ w150D4Samples0011Chunk02 ++ w150D4Samples0011Chunk03

theorem w150D4Samples0011_first {row : SampleRow 4} (h : row ∈ w150D4Samples0011) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0011.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0011, List.all_append, Bool.and_self,
      w150D4Samples0011Chunk01_first, w150D4Samples0011Chunk02_first, w150D4Samples0011Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0011_second {row : SampleRow 4} (h : row ∈ w150D4Samples0011) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0011.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0011, List.all_append, Bool.and_self,
      w150D4Samples0011Chunk01_second, w150D4Samples0011Chunk02_second, w150D4Samples0011Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0011_third {row : SampleRow 4} (h : row ∈ w150D4Samples0011) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0011.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0011, List.all_append, Bool.and_self,
      w150D4Samples0011Chunk01_third, w150D4Samples0011Chunk02_third, w150D4Samples0011Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0011_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0011) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0011.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0011, List.all_append, Bool.and_self,
      w150D4Samples0011Chunk01_fourth, w150D4Samples0011Chunk02_fourth, w150D4Samples0011Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0011_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0011) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0011.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0011, List.all_append, Bool.and_self,
      w150D4Samples0011Chunk01_fifth, w150D4Samples0011Chunk02_fifth, w150D4Samples0011Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0012Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2313, 2346, 4593, 8748], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨2307684, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![2586, 2622, 4428, 4764], 4⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4821, 5127, 8586, 10266], 8⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4416, 4992, 8520, 10872], 8⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2382, 2892, 5274, 7452], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨4775636, 0⟩⟩⟩]

theorem w150D4Samples0012Chunk01_first : w150D4Samples0012Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk01_second : w150D4Samples0012Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk01_third : w150D4Samples0012Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk01_fourth : w150D4Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk01_fifth : w150D4Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0012Chunk02 : List (SampleRow 4) := [
  ⟨⟨![1977, 2079, 4158, 6186], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨9551278, 0⟩⟩⟩,
  ⟨⟨![2028, 2232, 4362, 5778], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2028, 2538, 4158, 5676], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10, 0⟩, ⟨4775636, 0⟩⟩⟩,
  ⟨⟨![2739, 3045, 5274, 6942], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3288, 3435, 7245, 11232], 7⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0012Chunk02_first : w150D4Samples0012Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk02_second : w150D4Samples0012Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk02_third : w150D4Samples0012Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk02_fourth : w150D4Samples0012Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk02_fifth : w150D4Samples0012Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0012Chunk03 : List (SampleRow 4) := [
  ⟨⟨![2325, 2370, 5115, 8190], 5⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨10, 0⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0012Chunk03_first : w150D4Samples0012Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk03_second : w150D4Samples0012Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk03_third : w150D4Samples0012Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk03_fourth : w150D4Samples0012Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0012Chunk03_fifth : w150D4Samples0012Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0012 : List (SampleRow 4) :=
  w150D4Samples0012Chunk01 ++ w150D4Samples0012Chunk02 ++ w150D4Samples0012Chunk03

theorem w150D4Samples0012_first {row : SampleRow 4} (h : row ∈ w150D4Samples0012) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0012.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0012, List.all_append, Bool.and_self,
      w150D4Samples0012Chunk01_first, w150D4Samples0012Chunk02_first, w150D4Samples0012Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0012_second {row : SampleRow 4} (h : row ∈ w150D4Samples0012) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0012.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0012, List.all_append, Bool.and_self,
      w150D4Samples0012Chunk01_second, w150D4Samples0012Chunk02_second, w150D4Samples0012Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0012_third {row : SampleRow 4} (h : row ∈ w150D4Samples0012) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0012.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0012, List.all_append, Bool.and_self,
      w150D4Samples0012Chunk01_third, w150D4Samples0012Chunk02_third, w150D4Samples0012Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0012_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0012) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0012.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0012, List.all_append, Bool.and_self,
      w150D4Samples0012Chunk01_fourth, w150D4Samples0012Chunk02_fourth, w150D4Samples0012Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0012_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0012) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0012.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0012, List.all_append, Bool.and_self,
      w150D4Samples0012Chunk01_fifth, w150D4Samples0012Chunk02_fifth, w150D4Samples0012Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0013Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3834, 3918, 6732, 7116], 6⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4578, 5046, 8976, 10200], 8⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3036, 3636, 6744, 8184], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4092, 4884, 8976, 10848], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2934, 3330, 6732, 8604], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D4Samples0013Chunk01_first : w150D4Samples0013Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0013Chunk01_second : w150D4Samples0013Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0013Chunk01_third : w150D4Samples0013Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0013Chunk01_fourth : w150D4Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0013Chunk01_fifth : w150D4Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0013Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2400, 2580, 4680, 4740], 4⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3768, 3876, 6864, 7092], 6⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![1884, 2520, 4740, 5256], 4⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3981, 4755, 9408, 10656], 8⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D4Samples0013Chunk02_first : w150D4Samples0013Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0013Chunk02_second : w150D4Samples0013Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0013Chunk02_third : w150D4Samples0013Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0013Chunk02_fourth : w150D4Samples0013Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0013Chunk02_fifth : w150D4Samples0013Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0013 : List (SampleRow 4) :=
  w150D4Samples0013Chunk01 ++ w150D4Samples0013Chunk02

theorem w150D4Samples0013_first {row : SampleRow 4} (h : row ∈ w150D4Samples0013) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0013.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0013, List.all_append, Bool.and_self,
      w150D4Samples0013Chunk01_first, w150D4Samples0013Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0013_second {row : SampleRow 4} (h : row ∈ w150D4Samples0013) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0013.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0013, List.all_append, Bool.and_self,
      w150D4Samples0013Chunk01_second, w150D4Samples0013Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0013_third {row : SampleRow 4} (h : row ∈ w150D4Samples0013) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0013.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0013, List.all_append, Bool.and_self,
      w150D4Samples0013Chunk01_third, w150D4Samples0013Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0013_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0013) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0013.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0013, List.all_append, Bool.and_self,
      w150D4Samples0013Chunk01_fourth, w150D4Samples0013Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0013_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0013) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0013.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0013, List.all_append, Bool.and_self,
      w150D4Samples0013Chunk01_fifth, w150D4Samples0013Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
