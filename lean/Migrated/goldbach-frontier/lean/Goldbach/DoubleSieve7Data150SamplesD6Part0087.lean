import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0382Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3498, 3532, 3685, 3736, 5281, 5468], 7⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 124769312⟩, ⟨164000134, 0⟩, ⟨124769180, 0⟩⟩⟩]

theorem w150D6Samples0382Chunk01_first : w150D6Samples0382Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk01_second : w150D6Samples0382Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk01_third : w150D6Samples0382Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk01_fourth : w150D6Samples0382Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk01_fifth : w150D6Samples0382Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0382Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2855, 3127, 3280, 3348, 4444, 4546], 6⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 104461620⟩, ⟨134666798, 0⟩, ⟨104630720, 0⟩⟩⟩]

theorem w150D6Samples0382Chunk02_first : w150D6Samples0382Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk02_second : w150D6Samples0382Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk02_third : w150D6Samples0382Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk02_fourth : w150D6Samples0382Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk02_fifth : w150D6Samples0382Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0382Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3852, 4073, 4260, 4549, 5897, 6169], 8⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 104461620⟩, ⟨134666798, 0⟩, ⟨104630720, 0⟩⟩⟩]

theorem w150D6Samples0382Chunk03_first : w150D6Samples0382Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk03_second : w150D6Samples0382Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk03_third : w150D6Samples0382Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk03_fourth : w150D6Samples0382Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0382Chunk03_fifth : w150D6Samples0382Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0382 : List (SampleRow 6) :=
  w150D6Samples0382Chunk01 ++ w150D6Samples0382Chunk02 ++ w150D6Samples0382Chunk03

theorem w150D6Samples0382_first {row : SampleRow 6} (h : row ∈ w150D6Samples0382) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0382.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0382, List.all_append, Bool.and_self,
      w150D6Samples0382Chunk01_first, w150D6Samples0382Chunk02_first, w150D6Samples0382Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0382_second {row : SampleRow 6} (h : row ∈ w150D6Samples0382) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0382.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0382, List.all_append, Bool.and_self,
      w150D6Samples0382Chunk01_second, w150D6Samples0382Chunk02_second, w150D6Samples0382Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0382_third {row : SampleRow 6} (h : row ∈ w150D6Samples0382) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0382.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0382, List.all_append, Bool.and_self,
      w150D6Samples0382Chunk01_third, w150D6Samples0382Chunk02_third, w150D6Samples0382Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0382_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0382) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0382.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0382, List.all_append, Bool.and_self,
      w150D6Samples0382Chunk01_fourth, w150D6Samples0382Chunk02_fourth, w150D6Samples0382Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0382_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0382) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0382.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0382, List.all_append, Bool.and_self,
      w150D6Samples0382Chunk01_fifth, w150D6Samples0382Chunk02_fifth, w150D6Samples0382Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0383Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3852, 3971, 4158, 4651, 5999, 6169], 8⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 104461620⟩, ⟨134666798, 0⟩, ⟨104630720, 0⟩⟩⟩]

theorem w150D6Samples0383Chunk01_first : w150D6Samples0383Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk01_second : w150D6Samples0383Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk01_third : w150D6Samples0383Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk01_fourth : w150D6Samples0383Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk01_fifth : w150D6Samples0383Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0383Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4461, 4563, 4852, 4971, 6564, 6989], 9⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 104461620⟩, ⟨134666798, 0⟩, ⟨104630720, 0⟩⟩⟩]

theorem w150D6Samples0383Chunk02_first : w150D6Samples0383Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk02_second : w150D6Samples0383Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk02_third : w150D6Samples0383Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk02_fourth : w150D6Samples0383Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk02_fifth : w150D6Samples0383Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0383Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3515, 3651, 3702, 3753, 5111, 5468], 7⟩, ⟨⟨0, 165384714⟩, ⟨0, 240000000⟩, ⟨0, 114615466⟩, ⟨149333466, 0⟩, ⟨114699950, 0⟩⟩⟩]

theorem w150D6Samples0383Chunk03_first : w150D6Samples0383Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk03_second : w150D6Samples0383Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk03_third : w150D6Samples0383Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk03_fourth : w150D6Samples0383Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0383Chunk03_fifth : w150D6Samples0383Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0383 : List (SampleRow 6) :=
  w150D6Samples0383Chunk01 ++ w150D6Samples0383Chunk02 ++ w150D6Samples0383Chunk03

theorem w150D6Samples0383_first {row : SampleRow 6} (h : row ∈ w150D6Samples0383) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0383.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0383, List.all_append, Bool.and_self,
      w150D6Samples0383Chunk01_first, w150D6Samples0383Chunk02_first, w150D6Samples0383Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0383_second {row : SampleRow 6} (h : row ∈ w150D6Samples0383) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0383.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0383, List.all_append, Bool.and_self,
      w150D6Samples0383Chunk01_second, w150D6Samples0383Chunk02_second, w150D6Samples0383Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0383_third {row : SampleRow 6} (h : row ∈ w150D6Samples0383) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0383.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0383, List.all_append, Bool.and_self,
      w150D6Samples0383Chunk01_third, w150D6Samples0383Chunk02_third, w150D6Samples0383Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0383_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0383) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0383.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0383, List.all_append, Bool.and_self,
      w150D6Samples0383Chunk01_fourth, w150D6Samples0383Chunk02_fourth, w150D6Samples0383Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0383_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0383) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0383.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0383, List.all_append, Bool.and_self,
      w150D6Samples0383Chunk01_fifth, w150D6Samples0383Chunk02_fifth, w150D6Samples0383Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
