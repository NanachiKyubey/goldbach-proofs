import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0460Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3231, 3257, 3296, 3374, 5580, 6462], 7⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 49025726⟩, ⟨132000100, 0⟩, ⟨91487124, 0⟩⟩⟩]

theorem w150D6Samples0460Chunk01_first : w150D6Samples0460Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0460Chunk01_second : w150D6Samples0460Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0460Chunk01_third : w150D6Samples0460Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0460Chunk01_fourth : w150D6Samples0460Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0460Chunk01_fifth : w150D6Samples0460Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0460Chunk02 : List (SampleRow 6) := [
  ⟨⟨![6024, 6312, 6888, 7956, 7992, 8028], 12⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨35999902, 0⟩, ⟨0, 53333330⟩, ⟨98846134, 0⟩⟩⟩]

theorem w150D6Samples0460Chunk02_first : w150D6Samples0460Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0460Chunk02_second : w150D6Samples0460Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0460Chunk02_third : w150D6Samples0460Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0460Chunk02_fourth : w150D6Samples0460Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0460Chunk02_fifth : w150D6Samples0460Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0460 : List (SampleRow 6) :=
  w150D6Samples0460Chunk01 ++ w150D6Samples0460Chunk02

theorem w150D6Samples0460_first {row : SampleRow 6} (h : row ∈ w150D6Samples0460) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0460.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0460, List.all_append, Bool.and_self,
      w150D6Samples0460Chunk01_first, w150D6Samples0460Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0460_second {row : SampleRow 6} (h : row ∈ w150D6Samples0460) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0460.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0460, List.all_append, Bool.and_self,
      w150D6Samples0460Chunk01_second, w150D6Samples0460Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0460_third {row : SampleRow 6} (h : row ∈ w150D6Samples0460) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0460.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0460, List.all_append, Bool.and_self,
      w150D6Samples0460Chunk01_third, w150D6Samples0460Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0460_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0460) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0460.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0460, List.all_append, Bool.and_self,
      w150D6Samples0460Chunk01_fourth, w150D6Samples0460Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0460_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0460) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0460.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0460, List.all_append, Bool.and_self,
      w150D6Samples0460Chunk01_fifth, w150D6Samples0460Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0461Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5544, 6372, 7356, 7944, 7968, 8016], 12⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨18922976, 0⟩, ⟨0, 79999998⟩, ⟨117641002, 0⟩⟩⟩]

theorem w150D6Samples0461Chunk01_first : w150D6Samples0461Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0461Chunk01_second : w150D6Samples0461Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0461Chunk01_third : w150D6Samples0461Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0461Chunk01_fourth : w150D6Samples0461Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0461Chunk01_fifth : w150D6Samples0461Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0461 : List (SampleRow 6) :=
  w150D6Samples0461Chunk01

theorem w150D6Samples0461_first {row : SampleRow 6} (h : row ∈ w150D6Samples0461) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0461.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0461, List.all_append, Bool.and_self,
      w150D6Samples0461Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0461_second {row : SampleRow 6} (h : row ∈ w150D6Samples0461) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0461.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0461, List.all_append, Bool.and_self,
      w150D6Samples0461Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0461_third {row : SampleRow 6} (h : row ∈ w150D6Samples0461) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0461.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0461, List.all_append, Bool.and_self,
      w150D6Samples0461Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0461_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0461) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0461.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0461, List.all_append, Bool.and_self,
      w150D6Samples0461Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0461_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0461) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0461.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0461, List.all_append, Bool.and_self,
      w150D6Samples0461Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0462Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4656, 5262, 6090, 6624, 6672, 6696], 10⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨23538362, 0⟩, ⟨0, 79999998⟩, ⟨112498054, 0⟩⟩⟩]

theorem w150D6Samples0462Chunk01_first : w150D6Samples0462Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0462Chunk01_second : w150D6Samples0462Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0462Chunk01_third : w150D6Samples0462Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0462Chunk01_fourth : w150D6Samples0462Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0462Chunk01_fifth : w150D6Samples0462Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0462Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4704, 5268, 6060, 6624, 6648, 6696], 10⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨28153748, 0⟩, ⟨0, 79999998⟩, ⟨107355106, 0⟩⟩⟩]

theorem w150D6Samples0462Chunk02_first : w150D6Samples0462Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0462Chunk02_second : w150D6Samples0462Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0462Chunk02_third : w150D6Samples0462Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0462Chunk02_fourth : w150D6Samples0462Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0462Chunk02_fifth : w150D6Samples0462Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0462 : List (SampleRow 6) :=
  w150D6Samples0462Chunk01 ++ w150D6Samples0462Chunk02

theorem w150D6Samples0462_first {row : SampleRow 6} (h : row ∈ w150D6Samples0462) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0462.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0462, List.all_append, Bool.and_self,
      w150D6Samples0462Chunk01_first, w150D6Samples0462Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0462_second {row : SampleRow 6} (h : row ∈ w150D6Samples0462) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0462.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0462, List.all_append, Bool.and_self,
      w150D6Samples0462Chunk01_second, w150D6Samples0462Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0462_third {row : SampleRow 6} (h : row ∈ w150D6Samples0462) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0462.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0462, List.all_append, Bool.and_self,
      w150D6Samples0462Chunk01_third, w150D6Samples0462Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0462_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0462) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0462.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0462, List.all_append, Bool.and_self,
      w150D6Samples0462Chunk01_fourth, w150D6Samples0462Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0462_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0462) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0462.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0462, List.all_append, Bool.and_self,
      w150D6Samples0462Chunk01_fifth, w150D6Samples0462Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0463Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7656, 8382, 9594, 10608, 10656, 10704], 16⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨32769134, 0⟩, ⟨0, 79999998⟩, ⟨102212158, 0⟩⟩⟩]

theorem w150D6Samples0463Chunk01_first : w150D6Samples0463Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0463Chunk01_second : w150D6Samples0463Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0463Chunk01_third : w150D6Samples0463Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0463Chunk01_fourth : w150D6Samples0463Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0463Chunk01_fifth : w150D6Samples0463Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0463 : List (SampleRow 6) :=
  w150D6Samples0463Chunk01

theorem w150D6Samples0463_first {row : SampleRow 6} (h : row ∈ w150D6Samples0463) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0463.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0463, List.all_append, Bool.and_self,
      w150D6Samples0463Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0463_second {row : SampleRow 6} (h : row ∈ w150D6Samples0463) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0463.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0463, List.all_append, Bool.and_self,
      w150D6Samples0463Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0463_third {row : SampleRow 6} (h : row ∈ w150D6Samples0463) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0463.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0463, List.all_append, Bool.and_self,
      w150D6Samples0463Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0463_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0463) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0463.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0463, List.all_append, Bool.and_self,
      w150D6Samples0463Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0463_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0463) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0463.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0463, List.all_append, Bool.and_self,
      w150D6Samples0463Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
