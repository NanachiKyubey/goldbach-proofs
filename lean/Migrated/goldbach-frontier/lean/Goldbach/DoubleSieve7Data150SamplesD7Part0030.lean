import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0073Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7449, 7653, 7823, 7976, 8537, 8741, 9421], 16⟩, ⟨⟨0, 330538780⟩, ⟨0, 432000000⟩, ⟨0, 162513072⟩, ⟨716666988, 0⟩, ⟨242686960, 0⟩⟩⟩]

theorem w150D7Samples0073Chunk01_first : w150D7Samples0073Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0073Chunk01_second : w150D7Samples0073Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0073Chunk01_third : w150D7Samples0073Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0073Chunk01_fourth : w150D7Samples0073Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0073Chunk01_fifth : w150D7Samples0073Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0073Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6942, 7146, 7367, 7469, 8030, 8234, 8812], 15⟩, ⟨⟨0, 305692626⟩, ⟨0, 384000000⟩, ⟨0, 135538712⟩, ⟨703333654, 0⟩, ⟨219893372, 0⟩⟩⟩]

theorem w150D7Samples0073Chunk02_first : w150D7Samples0073Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0073Chunk02_second : w150D7Samples0073Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0073Chunk02_third : w150D7Samples0073Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0073Chunk02_fourth : w150D7Samples0073Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0073Chunk02_fifth : w150D7Samples0073Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0073 : List (SampleRow 7) :=
  w150D7Samples0073Chunk01 ++ w150D7Samples0073Chunk02

theorem w150D7Samples0073_first {row : SampleRow 7} (h : row ∈ w150D7Samples0073) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0073.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0073, List.all_append, Bool.and_self,
      w150D7Samples0073Chunk01_first, w150D7Samples0073Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0073_second {row : SampleRow 7} (h : row ∈ w150D7Samples0073) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0073.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0073, List.all_append, Bool.and_self,
      w150D7Samples0073Chunk01_second, w150D7Samples0073Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0073_third {row : SampleRow 7} (h : row ∈ w150D7Samples0073) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0073.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0073, List.all_append, Bool.and_self,
      w150D7Samples0073Chunk01_third, w150D7Samples0073Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0073_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0073) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0073.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0073, List.all_append, Bool.and_self,
      w150D7Samples0073Chunk01_fourth, w150D7Samples0073Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0073_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0073) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0073.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0073, List.all_append, Bool.and_self,
      w150D7Samples0073Chunk01_fifth, w150D7Samples0073Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0074Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7956, 8194, 8245, 8347, 9180, 9384, 9894], 17⟩, ⟨⟨0, 305692626⟩, ⟨0, 384000000⟩, ⟨0, 135538712⟩, ⟨703333654, 0⟩, ⟨219893372, 0⟩⟩⟩]

theorem w150D7Samples0074Chunk01_first : w150D7Samples0074Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0074Chunk01_second : w150D7Samples0074Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0074Chunk01_third : w150D7Samples0074Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0074Chunk01_fourth : w150D7Samples0074Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0074Chunk01_fifth : w150D7Samples0074Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0074Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5557, 5795, 5863, 5948, 6339, 6543, 7155], 12⟩, ⟨⟨0, 330538780⟩, ⟨0, 432000000⟩, ⟨0, 162513072⟩, ⟨716666988, 0⟩, ⟨242686960, 0⟩⟩⟩]

theorem w150D7Samples0074Chunk02_first : w150D7Samples0074Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0074Chunk02_second : w150D7Samples0074Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0074Chunk02_third : w150D7Samples0074Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0074Chunk02_fourth : w150D7Samples0074Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0074Chunk02_fifth : w150D7Samples0074Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0074 : List (SampleRow 7) :=
  w150D7Samples0074Chunk01 ++ w150D7Samples0074Chunk02

theorem w150D7Samples0074_first {row : SampleRow 7} (h : row ∈ w150D7Samples0074) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0074.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0074, List.all_append, Bool.and_self,
      w150D7Samples0074Chunk01_first, w150D7Samples0074Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0074_second {row : SampleRow 7} (h : row ∈ w150D7Samples0074) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0074.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0074, List.all_append, Bool.and_self,
      w150D7Samples0074Chunk01_second, w150D7Samples0074Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0074_third {row : SampleRow 7} (h : row ∈ w150D7Samples0074) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0074.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0074, List.all_append, Bool.and_self,
      w150D7Samples0074Chunk01_third, w150D7Samples0074Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0074_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0074) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0074.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0074, List.all_append, Bool.and_self,
      w150D7Samples0074Chunk01_fourth, w150D7Samples0074Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0074_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0074) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0074.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0074, List.all_append, Bool.and_self,
      w150D7Samples0074Chunk01_fifth, w150D7Samples0074Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
