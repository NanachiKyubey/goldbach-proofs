import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0564Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4110, 4122, 5952, 6052, 6068, 6096], 9⟩, ⟨⟨0, 64923154⟩, ⟨8000000, 0⟩, ⟨0, 144538554⟩, ⟨595111170, 0⟩, ⟨1063582848, 0⟩⟩⟩]

theorem w150D6Samples0564Chunk01_first : w150D6Samples0564Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0564Chunk01_second : w150D6Samples0564Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0564Chunk01_third : w150D6Samples0564Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0564Chunk01_fourth : w150D6Samples0564Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0564Chunk01_fifth : w150D6Samples0564Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0564Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2738, 2742, 3964, 4036, 4058, 4062], 6⟩, ⟨⟨0, 64923154⟩, ⟨0, 116000000⟩, ⟨0, 544307776⟩, ⟨592888960, 0⟩, ⟨1054769200, 0⟩⟩⟩]

theorem w150D6Samples0564Chunk02_first : w150D6Samples0564Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0564Chunk02_second : w150D6Samples0564Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0564Chunk02_third : w150D6Samples0564Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0564Chunk02_fourth : w150D6Samples0564Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0564Chunk02_fifth : w150D6Samples0564Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0564 : List (SampleRow 6) :=
  w150D6Samples0564Chunk01 ++ w150D6Samples0564Chunk02

theorem w150D6Samples0564_first {row : SampleRow 6} (h : row ∈ w150D6Samples0564) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0564.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0564, List.all_append, Bool.and_self,
      w150D6Samples0564Chunk01_first, w150D6Samples0564Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0564_second {row : SampleRow 6} (h : row ∈ w150D6Samples0564) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0564.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0564, List.all_append, Bool.and_self,
      w150D6Samples0564Chunk01_second, w150D6Samples0564Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0564_third {row : SampleRow 6} (h : row ∈ w150D6Samples0564) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0564.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0564, List.all_append, Bool.and_self,
      w150D6Samples0564Chunk01_third, w150D6Samples0564Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0564_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0564) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0564.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0564, List.all_append, Bool.and_self,
      w150D6Samples0564Chunk01_fourth, w150D6Samples0564Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0564_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0564) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0564.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0564, List.all_append, Bool.and_self,
      w150D6Samples0564Chunk01_fifth, w150D6Samples0564Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
