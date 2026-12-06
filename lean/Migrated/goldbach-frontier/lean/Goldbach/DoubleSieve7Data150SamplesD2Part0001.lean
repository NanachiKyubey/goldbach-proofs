import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D2Samples0001Chunk01 : List (SampleRow 2) := [
  ⟨⟨![1116, 6084], 2⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1332, 5868], 2⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1348, 5852], 2⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1462, 5738], 2⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1686, 5514], 2⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1812, 5388], 2⟩, ⟨⟨7076924, 0⟩, ⟨8000000, 0⟩, ⟨7076922, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1926, 5274], 2⟩, ⟨⟨7076924, 0⟩, ⟨8000000, 0⟩, ⟨7076922, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2130, 5070], 2⟩, ⟨⟨7076924, 0⟩, ⟨8000000, 0⟩, ⟨7076922, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2244, 4956], 2⟩, ⟨⟨8769230, 0⟩, ⟨8000000, 0⟩, ⟨8769230, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2328, 4872], 2⟩, ⟨⟨11692308, 0⟩, ⟨8000000, 0⟩, ⟨11692306, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2550, 4650], 2⟩, ⟨⟨11692308, 0⟩, ⟨8000000, 0⟩, ⟨11692306, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2718, 4482], 2⟩, ⟨⟨21230770, 0⟩, ⟨24000000, 0⟩, ⟨21230768, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2940, 4260], 2⟩, ⟨⟨21230770, 0⟩, ⟨24000000, 0⟩, ⟨21230768, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3201, 3999], 2⟩, ⟨⟨11692308, 0⟩, ⟨0, 0⟩, ⟨11692308, 0⟩, ⟨24000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3315, 3885], 2⟩, ⟨⟨14307692, 0⟩, ⟨24000000, 0⟩, ⟨14307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3429, 3771], 2⟩, ⟨⟨19538462, 0⟩, ⟨24000000, 0⟩, ⟨19538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3519, 3681], 2⟩, ⟨⟨19538462, 0⟩, ⟨24000000, 0⟩, ⟨19538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3576, 3624], 2⟩, ⟨⟨19538462, 0⟩, ⟨24000000, 0⟩, ⟨19538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D2Samples0001Chunk01_first : w150D2Samples0001Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D2Samples0001Chunk01_second : w150D2Samples0001Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D2Samples0001Chunk01_third : w150D2Samples0001Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D2Samples0001Chunk01_fourth : w150D2Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D2Samples0001Chunk01_fifth : w150D2Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D2Samples0001 : List (SampleRow 2) :=
  w150D2Samples0001Chunk01

theorem w150D2Samples0001_first {row : SampleRow 2} (h : row ∈ w150D2Samples0001) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D2Samples0001.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D2Samples0001, List.all_append, Bool.and_self,
      w150D2Samples0001Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D2Samples0001_second {row : SampleRow 2} (h : row ∈ w150D2Samples0001) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D2Samples0001.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D2Samples0001, List.all_append, Bool.and_self,
      w150D2Samples0001Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D2Samples0001_third {row : SampleRow 2} (h : row ∈ w150D2Samples0001) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D2Samples0001.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D2Samples0001, List.all_append, Bool.and_self,
      w150D2Samples0001Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D2Samples0001_fourth {row : SampleRow 2} (h : row ∈ w150D2Samples0001) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D2Samples0001.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D2Samples0001, List.all_append, Bool.and_self,
      w150D2Samples0001Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D2Samples0001_fifth {row : SampleRow 2} (h : row ∈ w150D2Samples0001) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D2Samples0001.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D2Samples0001, List.all_append, Bool.and_self,
      w150D2Samples0001Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
