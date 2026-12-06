import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0191Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2821, 2923, 3025, 3110, 3535, 6186], 6⟩, ⟨⟨0, 57461646⟩, ⟨0, 144000000⟩, ⟨0, 12102658⟩, ⟨218666774, 0⟩, ⟨75479416, 0⟩⟩⟩]

theorem w150D6Samples0191Chunk01_first : w150D6Samples0191Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk01_second : w150D6Samples0191Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk01_third : w150D6Samples0191Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk01_fourth : w150D6Samples0191Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk01_fifth : w150D6Samples0191Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0191Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5339, 5390, 5492, 5849, 6172, 11358], 11⟩, ⟨⟨0, 57923186⟩, ⟨0, 144000000⟩, ⟨0, 22256504⟩, ⟨228000108, 0⟩, ⟨85003774, 0⟩⟩⟩]

theorem w150D6Samples0191Chunk02_first : w150D6Samples0191Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk02_second : w150D6Samples0191Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk02_third : w150D6Samples0191Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk02_fourth : w150D6Samples0191Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk02_fifth : w150D6Samples0191Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0191Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4849, 4917, 5053, 5257, 5512, 10412], 10⟩, ⟨⟨0, 58846266⟩, ⟨0, 144000000⟩, ⟨0, 42564196⟩, ⟨246666776, 0⟩, ⟨104052490, 0⟩⟩⟩]

theorem w150D6Samples0191Chunk03_first : w150D6Samples0191Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk03_second : w150D6Samples0191Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk03_third : w150D6Samples0191Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk03_fourth : w150D6Samples0191Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0191Chunk03_fifth : w150D6Samples0191Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0191 : List (SampleRow 6) :=
  w150D6Samples0191Chunk01 ++ w150D6Samples0191Chunk02 ++ w150D6Samples0191Chunk03

theorem w150D6Samples0191_first {row : SampleRow 6} (h : row ∈ w150D6Samples0191) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0191.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0191, List.all_append, Bool.and_self,
      w150D6Samples0191Chunk01_first, w150D6Samples0191Chunk02_first, w150D6Samples0191Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0191_second {row : SampleRow 6} (h : row ∈ w150D6Samples0191) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0191.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0191, List.all_append, Bool.and_self,
      w150D6Samples0191Chunk01_second, w150D6Samples0191Chunk02_second, w150D6Samples0191Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0191_third {row : SampleRow 6} (h : row ∈ w150D6Samples0191) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0191.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0191, List.all_append, Bool.and_self,
      w150D6Samples0191Chunk01_third, w150D6Samples0191Chunk02_third, w150D6Samples0191Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0191_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0191) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0191.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0191, List.all_append, Bool.and_self,
      w150D6Samples0191Chunk01_fourth, w150D6Samples0191Chunk02_fourth, w150D6Samples0191Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0191_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0191) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0191.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0191, List.all_append, Bool.and_self,
      w150D6Samples0191Chunk01_fifth, w150D6Samples0191Chunk02_fifth, w150D6Samples0191Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
