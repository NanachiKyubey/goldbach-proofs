import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0008Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4030, 4216, 4588, 5094, 10872], 8⟩, ⟨⟨0, 6153886⟩, ⟨0, 48000000⟩, ⟨0, 8000028⟩, ⟨38666704, 0⟩, ⟨26076892, 0⟩⟩⟩,
  ⟨⟨![4437, 4770, 5328, 5661, 12204], 9⟩, ⟨⟨0, 11384654⟩, ⟨0, 48000000⟩, ⟨0, 12615412⟩, ⟨29333372, 0⟩, ⟨29282020, 0⟩⟩⟩,
  ⟨⟨![4074, 4110, 4872, 4908, 10836], 8⟩, ⟨⟨0, 16615422⟩, ⟨0, 48000000⟩, ⟨0, 17230796⟩, ⟨20000040, 0⟩, ⟨32487148, 0⟩⟩⟩]

theorem w150D5Samples0008Chunk01_first : w150D5Samples0008Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0008Chunk01_second : w150D5Samples0008Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0008Chunk01_third : w150D5Samples0008Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0008Chunk01_fourth : w150D5Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0008Chunk01_fifth : w150D5Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0008Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3348, 3366, 3375, 3393, 8118], 6⟩, ⟨⟨0, 21846190⟩, ⟨0, 48000000⟩, ⟨0, 21846180⟩, ⟨10666708, 0⟩, ⟨35692276, 0⟩⟩⟩,
  ⟨⟨![2569, 2671, 2722, 2790, 7248], 5⟩, ⟨⟨9538418, 0⟩, ⟨0, 48000000⟩, ⟨5846124, 0⟩, ⟨66666700, 0⟩, ⟨16461508, 0⟩⟩⟩]

theorem w150D5Samples0008Chunk02_first : w150D5Samples0008Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0008Chunk02_second : w150D5Samples0008Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0008Chunk02_third : w150D5Samples0008Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0008Chunk02_fourth : w150D5Samples0008Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0008Chunk02_fifth : w150D5Samples0008Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0008 : List (SampleRow 5) :=
  w150D5Samples0008Chunk01 ++ w150D5Samples0008Chunk02

theorem w150D5Samples0008_first {row : SampleRow 5} (h : row ∈ w150D5Samples0008) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0008.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0008, List.all_append, Bool.and_self,
      w150D5Samples0008Chunk01_first, w150D5Samples0008Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0008_second {row : SampleRow 5} (h : row ∈ w150D5Samples0008) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0008.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0008, List.all_append, Bool.and_self,
      w150D5Samples0008Chunk01_second, w150D5Samples0008Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0008_third {row : SampleRow 5} (h : row ∈ w150D5Samples0008) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0008.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0008, List.all_append, Bool.and_self,
      w150D5Samples0008Chunk01_third, w150D5Samples0008Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0008_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0008) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0008.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0008, List.all_append, Bool.and_self,
      w150D5Samples0008Chunk01_fourth, w150D5Samples0008Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0008_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0008) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0008.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0008, List.all_append, Bool.and_self,
      w150D5Samples0008Chunk01_fifth, w150D5Samples0008Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0009Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2467, 2569, 2620, 2892, 7452], 5⟩, ⟨⟨4461494, 0⟩, ⟨0, 48000000⟩, ⟨5230738, 0⟩, ⟨76000034, 0⟩, ⟨21210226, 0⟩⟩⟩,
  ⟨⟨![2399, 2501, 2654, 2858, 7588], 5⟩, ⟨⟨0, 615430⟩, ⟨0, 48000000⟩, ⟨4615352, 0⟩, ⟨85333368, 0⟩, ⟨25958944, 0⟩⟩⟩,
  ⟨⟨![2501, 2603, 2858, 2926, 7112], 5⟩, ⟨⟨4307650, 0⟩, ⟨0, 48000000⟩, ⟨1230740, 0⟩, ⟨57333368, 0⟩, ⟨19666636, 0⟩⟩⟩]

theorem w150D5Samples0009Chunk01_first : w150D5Samples0009Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk01_second : w150D5Samples0009Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk01_third : w150D5Samples0009Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk01_fourth : w150D5Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk01_fifth : w150D5Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0009Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2399, 2501, 2756, 3028, 7316], 5⟩, ⟨⟨0, 769274⟩, ⟨0, 48000000⟩, ⟨615354, 0⟩, ⟨66666702, 0⟩, ⟨24415354, 0⟩⟩⟩,
  ⟨⟨![2331, 2433, 2790, 2994, 7452], 5⟩, ⟨⟨0, 5846198⟩, ⟨0, 48000000⟩, ⟨0, 32⟩, ⟨76000036, 0⟩, ⟨29164072, 0⟩⟩⟩,
  ⟨⟨![2348, 2518, 2620, 2824, 7690], 5⟩, ⟨⟨0, 5692354⟩, ⟨0, 48000000⟩, ⟨3999966, 0⟩, ⟨94666702, 0⟩, ⟨30707662, 0⟩⟩⟩]

theorem w150D5Samples0009Chunk02_first : w150D5Samples0009Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk02_second : w150D5Samples0009Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk02_third : w150D5Samples0009Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk02_fourth : w150D5Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk02_fifth : w150D5Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0009Chunk03 : List (SampleRow 5) := [
  ⟨⟨![2450, 2654, 2858, 3028, 7010], 5⟩, ⟨⟨0, 923118⟩, ⟨0, 48000000⟩, ⟨0, 3384644⟩, ⟨48000036, 0⟩, ⟨22871764, 0⟩⟩⟩]

theorem w150D5Samples0009Chunk03_first : w150D5Samples0009Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk03_second : w150D5Samples0009Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk03_third : w150D5Samples0009Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk03_fourth : w150D5Samples0009Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0009Chunk03_fifth : w150D5Samples0009Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0009 : List (SampleRow 5) :=
  w150D5Samples0009Chunk01 ++ w150D5Samples0009Chunk02 ++ w150D5Samples0009Chunk03

theorem w150D5Samples0009_first {row : SampleRow 5} (h : row ∈ w150D5Samples0009) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0009.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0009, List.all_append, Bool.and_self,
      w150D5Samples0009Chunk01_first, w150D5Samples0009Chunk02_first, w150D5Samples0009Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0009_second {row : SampleRow 5} (h : row ∈ w150D5Samples0009) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0009.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0009, List.all_append, Bool.and_self,
      w150D5Samples0009Chunk01_second, w150D5Samples0009Chunk02_second, w150D5Samples0009Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0009_third {row : SampleRow 5} (h : row ∈ w150D5Samples0009) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0009.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0009, List.all_append, Bool.and_self,
      w150D5Samples0009Chunk01_third, w150D5Samples0009Chunk02_third, w150D5Samples0009Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0009_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0009) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0009.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0009, List.all_append, Bool.and_self,
      w150D5Samples0009Chunk01_fourth, w150D5Samples0009Chunk02_fourth, w150D5Samples0009Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0009_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0009) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0009.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0009, List.all_append, Bool.and_self,
      w150D5Samples0009Chunk01_fifth, w150D5Samples0009Chunk02_fifth, w150D5Samples0009Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
