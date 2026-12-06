import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0072Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4239, 4563, 5667, 7260, 10671], 9⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨7846122, 0⟩, ⟨12000034, 0⟩, ⟨18859812, 0⟩⟩⟩,
  ⟨⟨![5571, 5811, 6825, 8874, 12519], 11⟩, ⟨⟨0, 2615414⟩, ⟨0, 0⟩, ⟨7692276, 0⟩, ⟨7333368, 0⟩, ⟨7320498, 0⟩⟩⟩,
  ⟨⟨![3813, 3957, 5187, 6432, 9411], 8⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨5538430, 0⟩, ⟨7333368, 0⟩, ⟨20462376, 0⟩⟩⟩]

theorem w150D5Samples0072Chunk01_first : w150D5Samples0072Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0072Chunk01_second : w150D5Samples0072Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0072Chunk01_third : w150D5Samples0072Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0072Chunk01_fourth : w150D5Samples0072Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0072Chunk01_fifth : w150D5Samples0072Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0072Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2782, 2806, 2818, 3942, 5652], 5⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨5384584, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩]

theorem w150D5Samples0072Chunk02_first : w150D5Samples0072Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0072Chunk02_second : w150D5Samples0072Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0072Chunk02_third : w150D5Samples0072Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0072Chunk02_fourth : w150D5Samples0072Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0072Chunk02_fifth : w150D5Samples0072Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0072 : List (SampleRow 5) :=
  w150D5Samples0072Chunk01 ++ w150D5Samples0072Chunk02

theorem w150D5Samples0072_first {row : SampleRow 5} (h : row ∈ w150D5Samples0072) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0072.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0072, List.all_append, Bool.and_self,
      w150D5Samples0072Chunk01_first, w150D5Samples0072Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0072_second {row : SampleRow 5} (h : row ∈ w150D5Samples0072) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0072.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0072, List.all_append, Bool.and_self,
      w150D5Samples0072Chunk01_second, w150D5Samples0072Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0072_third {row : SampleRow 5} (h : row ∈ w150D5Samples0072) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0072.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0072, List.all_append, Bool.and_self,
      w150D5Samples0072Chunk01_third, w150D5Samples0072Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0072_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0072) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0072.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0072, List.all_append, Bool.and_self,
      w150D5Samples0072Chunk01_fourth, w150D5Samples0072Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0072_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0072) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0072.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0072, List.all_append, Bool.and_self,
      w150D5Samples0072Chunk01_fifth, w150D5Samples0072Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0073Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5450, 5792, 6218, 8814, 13326], 11⟩, ⟨⟨2615354, 0⟩, ⟨0, 0⟩, ⟨12307660, 0⟩, ⟨8666700, 0⟩, ⟨4115370, 0⟩⟩⟩,
  ⟨⟨![6696, 7026, 7551, 11832, 17295], 14⟩, ⟨⟨0, 12000032⟩, ⟨0, 16000000⟩, ⟨2153814, 0⟩, ⟨30000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

theorem w150D5Samples0073Chunk01_first : w150D5Samples0073Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0073Chunk01_second : w150D5Samples0073Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0073Chunk01_third : w150D5Samples0073Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0073Chunk01_fourth : w150D5Samples0073Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0073Chunk01_fifth : w150D5Samples0073Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0073 : List (SampleRow 5) :=
  w150D5Samples0073Chunk01

theorem w150D5Samples0073_first {row : SampleRow 5} (h : row ∈ w150D5Samples0073) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0073.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0073, List.all_append, Bool.and_self,
      w150D5Samples0073Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0073_second {row : SampleRow 5} (h : row ∈ w150D5Samples0073) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0073.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0073, List.all_append, Bool.and_self,
      w150D5Samples0073Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0073_third {row : SampleRow 5} (h : row ∈ w150D5Samples0073) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0073.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0073, List.all_append, Bool.and_self,
      w150D5Samples0073Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0073_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0073) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0073.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0073, List.all_append, Bool.and_self,
      w150D5Samples0073Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0073_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0073) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0073.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0073, List.all_append, Bool.and_self,
      w150D5Samples0073Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0074Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4320, 4500, 5454, 7200, 10926], 9⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨10153814, 0⟩, ⟨8666700, 0⟩, ⟨17257248, 0⟩⟩⟩,
  ⟨⟨![4692, 4854, 5757, 8190, 12507], 10⟩, ⟨⟨0, 8000032⟩, ⟨0, 16000000⟩, ⟨0, 32⟩, ⟨30000034, 0⟩, ⟨17230324, 0⟩⟩⟩,
  ⟨⟨![2331, 2484, 2586, 4032, 6567], 5⟩, ⟨⟨0, 4000032⟩, ⟨0, 16000000⟩, ⟨0, 2153878⟩, ⟨30000034, 0⟩, ⟨30372202, 0⟩⟩⟩]

theorem w150D5Samples0074Chunk01_first : w150D5Samples0074Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0074Chunk01_second : w150D5Samples0074Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0074Chunk01_third : w150D5Samples0074Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0074Chunk01_fourth : w150D5Samples0074Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0074Chunk01_fifth : w150D5Samples0074Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0074Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3276, 3843, 4053, 5586, 8442], 7⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨9999968, 0⟩, ⟨4000034, 0⟩, ⟨5717934, 0⟩⟩⟩]

theorem w150D5Samples0074Chunk02_first : w150D5Samples0074Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0074Chunk02_second : w150D5Samples0074Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0074Chunk02_third : w150D5Samples0074Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0074Chunk02_fourth : w150D5Samples0074Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0074Chunk02_fifth : w150D5Samples0074Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0074 : List (SampleRow 5) :=
  w150D5Samples0074Chunk01 ++ w150D5Samples0074Chunk02

theorem w150D5Samples0074_first {row : SampleRow 5} (h : row ∈ w150D5Samples0074) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0074.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0074, List.all_append, Bool.and_self,
      w150D5Samples0074Chunk01_first, w150D5Samples0074Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0074_second {row : SampleRow 5} (h : row ∈ w150D5Samples0074) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0074.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0074, List.all_append, Bool.and_self,
      w150D5Samples0074Chunk01_second, w150D5Samples0074Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0074_third {row : SampleRow 5} (h : row ∈ w150D5Samples0074) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0074.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0074, List.all_append, Bool.and_self,
      w150D5Samples0074Chunk01_third, w150D5Samples0074Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0074_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0074) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0074.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0074, List.all_append, Bool.and_self,
      w150D5Samples0074Chunk01_fourth, w150D5Samples0074Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0074_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0074) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0074.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0074, List.all_append, Bool.and_self,
      w150D5Samples0074Chunk01_fifth, w150D5Samples0074Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
