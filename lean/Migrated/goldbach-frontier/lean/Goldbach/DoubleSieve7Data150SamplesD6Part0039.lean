import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0175Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5628, 5662, 5679, 5730, 5781, 11120], 11⟩, ⟨⟨0, 79077036⟩, ⟨0, 192000000⟩, ⟨0, 79077018⟩, ⟨260000110, 0⟩, ⟨136397360, 0⟩⟩⟩]

theorem w150D6Samples0175Chunk01_first : w150D6Samples0175Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk01_second : w150D6Samples0175Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk01_third : w150D6Samples0175Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk01_fourth : w150D6Samples0175Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk01_fifth : w150D6Samples0175Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0175Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4951, 5121, 5325, 5376, 5716, 9511], 10⟩, ⟨⟨0, 75846256⟩, ⟨0, 192000000⟩, ⟨0, 8000096⟩, ⟨194666772, 0⟩, ⟨69726854, 0⟩⟩⟩]

theorem w150D6Samples0175Chunk02_first : w150D6Samples0175Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk02_second : w150D6Samples0175Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk02_third : w150D6Samples0175Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk02_fourth : w150D6Samples0175Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk02_fifth : w150D6Samples0175Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0175Chunk03 : List (SampleRow 6) := [
  ⟨⟨![8483, 8551, 8789, 9044, 9809, 16524], 17⟩, ⟨⟨0, 76307796⟩, ⟨0, 192000000⟩, ⟨0, 18153942⟩, ⟨204000106, 0⟩, ⟨79251212, 0⟩⟩⟩]

theorem w150D6Samples0175Chunk03_first : w150D6Samples0175Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk03_second : w150D6Samples0175Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk03_third : w150D6Samples0175Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk03_fourth : w150D6Samples0175Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0175Chunk03_fifth : w150D6Samples0175Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0175 : List (SampleRow 6) :=
  w150D6Samples0175Chunk01 ++ w150D6Samples0175Chunk02 ++ w150D6Samples0175Chunk03

theorem w150D6Samples0175_first {row : SampleRow 6} (h : row ∈ w150D6Samples0175) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0175.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0175, List.all_append, Bool.and_self,
      w150D6Samples0175Chunk01_first, w150D6Samples0175Chunk02_first, w150D6Samples0175Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0175_second {row : SampleRow 6} (h : row ∈ w150D6Samples0175) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0175.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0175, List.all_append, Bool.and_self,
      w150D6Samples0175Chunk01_second, w150D6Samples0175Chunk02_second, w150D6Samples0175Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0175_third {row : SampleRow 6} (h : row ∈ w150D6Samples0175) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0175.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0175, List.all_append, Bool.and_self,
      w150D6Samples0175Chunk01_third, w150D6Samples0175Chunk02_third, w150D6Samples0175Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0175_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0175) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0175.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0175, List.all_append, Bool.and_self,
      w150D6Samples0175Chunk01_fourth, w150D6Samples0175Chunk02_fourth, w150D6Samples0175Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0175_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0175) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0175.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0175, List.all_append, Bool.and_self,
      w150D6Samples0175Chunk01_fifth, w150D6Samples0175Chunk02_fifth, w150D6Samples0175Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
