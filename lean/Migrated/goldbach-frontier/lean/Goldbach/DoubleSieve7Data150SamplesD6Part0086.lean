import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0380Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2889, 3042, 3144, 3195, 4648, 4682], 6⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 124769312⟩, ⟨164000134, 0⟩, ⟨124769180, 0⟩⟩⟩]

theorem w150D6Samples0380Chunk01_first : w150D6Samples0380Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk01_second : w150D6Samples0380Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk01_third : w150D6Samples0380Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk01_fourth : w150D6Samples0380Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk01_fifth : w150D6Samples0380Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0380Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3801, 4107, 4209, 4481, 5982, 6220], 8⟩, ⟨⟨0, 165384714⟩, ⟨0, 240000000⟩, ⟨0, 114615466⟩, ⟨149333466, 0⟩, ⟨114699950, 0⟩⟩⟩]

theorem w150D6Samples0380Chunk02_first : w150D6Samples0380Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk02_second : w150D6Samples0380Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk02_third : w150D6Samples0380Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk02_fourth : w150D6Samples0380Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk02_fifth : w150D6Samples0380Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0380Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2940, 3025, 3127, 3229, 4597, 4682], 6⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 124769312⟩, ⟨164000134, 0⟩, ⟨124769180, 0⟩⟩⟩]

theorem w150D6Samples0380Chunk03_first : w150D6Samples0380Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk03_second : w150D6Samples0380Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk03_third : w150D6Samples0380Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk03_fourth : w150D6Samples0380Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0380Chunk03_fifth : w150D6Samples0380Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0380 : List (SampleRow 6) :=
  w150D6Samples0380Chunk01 ++ w150D6Samples0380Chunk02 ++ w150D6Samples0380Chunk03

theorem w150D6Samples0380_first {row : SampleRow 6} (h : row ∈ w150D6Samples0380) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0380.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0380, List.all_append, Bool.and_self,
      w150D6Samples0380Chunk01_first, w150D6Samples0380Chunk02_first, w150D6Samples0380Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0380_second {row : SampleRow 6} (h : row ∈ w150D6Samples0380) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0380.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0380, List.all_append, Bool.and_self,
      w150D6Samples0380Chunk01_second, w150D6Samples0380Chunk02_second, w150D6Samples0380Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0380_third {row : SampleRow 6} (h : row ∈ w150D6Samples0380) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0380.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0380, List.all_append, Bool.and_self,
      w150D6Samples0380Chunk01_third, w150D6Samples0380Chunk02_third, w150D6Samples0380Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0380_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0380) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0380.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0380, List.all_append, Bool.and_self,
      w150D6Samples0380Chunk01_fourth, w150D6Samples0380Chunk02_fourth, w150D6Samples0380Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0380_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0380) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0380.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0380, List.all_append, Bool.and_self,
      w150D6Samples0380Chunk01_fifth, w150D6Samples0380Chunk02_fifth, w150D6Samples0380Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0381Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3311, 3481, 3583, 4059, 5332, 5434], 7⟩, ⟨⟨0, 165384714⟩, ⟨0, 240000000⟩, ⟨0, 114615466⟩, ⟨149333466, 0⟩, ⟨114699950, 0⟩⟩⟩]

theorem w150D6Samples0381Chunk01_first : w150D6Samples0381Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk01_second : w150D6Samples0381Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk01_third : w150D6Samples0381Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk01_fourth : w150D6Samples0381Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk01_fifth : w150D6Samples0381Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0381Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2906, 2957, 3059, 3365, 4631, 4682], 6⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 124769312⟩, ⟨164000134, 0⟩, ⟨124769180, 0⟩⟩⟩]

theorem w150D6Samples0381Chunk02_first : w150D6Samples0381Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk02_second : w150D6Samples0381Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk02_third : w150D6Samples0381Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk02_fourth : w150D6Samples0381Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk02_fifth : w150D6Samples0381Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0381Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3447, 3583, 3736, 3787, 5179, 5468], 7⟩, ⟨⟨0, 165384714⟩, ⟨0, 240000000⟩, ⟨0, 114615466⟩, ⟨149333466, 0⟩, ⟨114699950, 0⟩⟩⟩]

theorem w150D6Samples0381Chunk03_first : w150D6Samples0381Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk03_second : w150D6Samples0381Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk03_third : w150D6Samples0381Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk03_fourth : w150D6Samples0381Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0381Chunk03_fifth : w150D6Samples0381Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0381 : List (SampleRow 6) :=
  w150D6Samples0381Chunk01 ++ w150D6Samples0381Chunk02 ++ w150D6Samples0381Chunk03

theorem w150D6Samples0381_first {row : SampleRow 6} (h : row ∈ w150D6Samples0381) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0381.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0381, List.all_append, Bool.and_self,
      w150D6Samples0381Chunk01_first, w150D6Samples0381Chunk02_first, w150D6Samples0381Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0381_second {row : SampleRow 6} (h : row ∈ w150D6Samples0381) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0381.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0381, List.all_append, Bool.and_self,
      w150D6Samples0381Chunk01_second, w150D6Samples0381Chunk02_second, w150D6Samples0381Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0381_third {row : SampleRow 6} (h : row ∈ w150D6Samples0381) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0381.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0381, List.all_append, Bool.and_self,
      w150D6Samples0381Chunk01_third, w150D6Samples0381Chunk02_third, w150D6Samples0381Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0381_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0381) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0381.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0381, List.all_append, Bool.and_self,
      w150D6Samples0381Chunk01_fourth, w150D6Samples0381Chunk02_fourth, w150D6Samples0381Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0381_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0381) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0381.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0381, List.all_append, Bool.and_self,
      w150D6Samples0381Chunk01_fifth, w150D6Samples0381Chunk02_fifth, w150D6Samples0381Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
