import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0193Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4798, 4849, 4951, 5376, 5580, 10446], 10⟩, ⟨⟨0, 38153956⟩, ⟨0, 96000000⟩, ⟨4102472, 0⟩, ⟨224000108, 0⟩, ⟨62183262, 0⟩⟩⟩]

theorem w150D6Samples0193Chunk01_first : w150D6Samples0193Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk01_second : w150D6Samples0193Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk01_third : w150D6Samples0193Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk01_fourth : w150D6Samples0193Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk01_fifth : w150D6Samples0193Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0193Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4798, 4866, 5002, 5308, 5512, 10514], 10⟩, ⟨⟨0, 39077036⟩, ⟨0, 96000000⟩, ⟨0, 16205220⟩, ⟨242666776, 0⟩, ⟨81231978, 0⟩⟩⟩]

theorem w150D6Samples0193Chunk02_first : w150D6Samples0193Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk02_second : w150D6Samples0193Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk02_third : w150D6Samples0193Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk02_fourth : w150D6Samples0193Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk02_fifth : w150D6Samples0193Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0193Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4849, 4917, 4951, 5257, 5461, 10565], 10⟩, ⟨⟨0, 39538576⟩, ⟨0, 96000000⟩, ⟨0, 26359066⟩, ⟨252000110, 0⟩, ⟨90756336, 0⟩⟩⟩]

theorem w150D6Samples0193Chunk03_first : w150D6Samples0193Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk03_second : w150D6Samples0193Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk03_third : w150D6Samples0193Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk03_fourth : w150D6Samples0193Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk03_fifth : w150D6Samples0193Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0193Chunk04 : List (SampleRow 6) := [
  ⟨⟨![2770, 2872, 2974, 3161, 3637, 6186], 6⟩, ⟨⟨0, 65307798⟩, ⟨0, 144000000⟩, ⟨0, 19025734⟩, ⟨204666776, 0⟩, ⟨80287108, 0⟩⟩⟩]

theorem w150D6Samples0193Chunk04_first : w150D6Samples0193Chunk04.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk04_second : w150D6Samples0193Chunk04.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk04_third : w150D6Samples0193Chunk04.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk04_fourth : w150D6Samples0193Chunk04.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0193Chunk04_fifth : w150D6Samples0193Chunk04.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0193 : List (SampleRow 6) :=
  w150D6Samples0193Chunk01 ++ w150D6Samples0193Chunk02 ++ w150D6Samples0193Chunk03 ++ w150D6Samples0193Chunk04

theorem w150D6Samples0193_first {row : SampleRow 6} (h : row ∈ w150D6Samples0193) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0193.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0193, List.all_append, Bool.and_self,
      w150D6Samples0193Chunk01_first, w150D6Samples0193Chunk02_first, w150D6Samples0193Chunk03_first, w150D6Samples0193Chunk04_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0193_second {row : SampleRow 6} (h : row ∈ w150D6Samples0193) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0193.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0193, List.all_append, Bool.and_self,
      w150D6Samples0193Chunk01_second, w150D6Samples0193Chunk02_second, w150D6Samples0193Chunk03_second, w150D6Samples0193Chunk04_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0193_third {row : SampleRow 6} (h : row ∈ w150D6Samples0193) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0193.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0193, List.all_append, Bool.and_self,
      w150D6Samples0193Chunk01_third, w150D6Samples0193Chunk02_third, w150D6Samples0193Chunk03_third, w150D6Samples0193Chunk04_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0193_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0193) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0193.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0193, List.all_append, Bool.and_self,
      w150D6Samples0193Chunk01_fourth, w150D6Samples0193Chunk02_fourth, w150D6Samples0193Chunk03_fourth, w150D6Samples0193Chunk04_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0193_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0193) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0193.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0193, List.all_append, Bool.and_self,
      w150D6Samples0193Chunk01_fifth, w150D6Samples0193Chunk02_fifth, w150D6Samples0193Chunk03_fifth, w150D6Samples0193Chunk04_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
