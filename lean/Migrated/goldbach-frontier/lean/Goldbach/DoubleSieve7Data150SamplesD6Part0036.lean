import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0169Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5848, 5872, 5902, 7174, 7580, 10824], 12⟩, ⟨⟨0, 106307784⟩, ⟨0, 192000000⟩, ⟨0, 15384708⟩, ⟨120000112, 0⟩, ⟨69908906, 0⟩⟩⟩]

theorem w150D6Samples0169Chunk01_first : w150D6Samples0169Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0169Chunk01_second : w150D6Samples0169Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0169Chunk01_third : w150D6Samples0169Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0169Chunk01_fourth : w150D6Samples0169Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0169Chunk01_fifth : w150D6Samples0169Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0169Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3136, 3148, 3160, 3172, 3572, 5412], 6⟩, ⟨⟨0, 105846244⟩, ⟨0, 192000000⟩, ⟨0, 5230862⟩, ⟨110666778, 0⟩, ⟨60384548, 0⟩⟩⟩]

theorem w150D6Samples0169Chunk02_first : w150D6Samples0169Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0169Chunk02_second : w150D6Samples0169Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0169Chunk02_third : w150D6Samples0169Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0169Chunk02_fourth : w150D6Samples0169Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0169Chunk02_fifth : w150D6Samples0169Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0169 : List (SampleRow 6) :=
  w150D6Samples0169Chunk01 ++ w150D6Samples0169Chunk02

theorem w150D6Samples0169_first {row : SampleRow 6} (h : row ∈ w150D6Samples0169) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0169.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0169, List.all_append, Bool.and_self,
      w150D6Samples0169Chunk01_first, w150D6Samples0169Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0169_second {row : SampleRow 6} (h : row ∈ w150D6Samples0169) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0169.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0169, List.all_append, Bool.and_self,
      w150D6Samples0169Chunk01_second, w150D6Samples0169Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0169_third {row : SampleRow 6} (h : row ∈ w150D6Samples0169) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0169.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0169, List.all_append, Bool.and_self,
      w150D6Samples0169Chunk01_third, w150D6Samples0169Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0169_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0169) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0169.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0169, List.all_append, Bool.and_self,
      w150D6Samples0169Chunk01_fourth, w150D6Samples0169Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0169_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0169) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0169.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0169, List.all_append, Bool.and_self,
      w150D6Samples0169Chunk01_fifth, w150D6Samples0169Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0170Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4596, 4620, 5136, 6048, 6576, 9024], 10⟩, ⟨⟨0, 114615476⟩, ⟨0, 192000000⟩, ⟨0, 32461630⟩, ⟨115333448, 0⟩, ⟨84240956, 0⟩⟩⟩]

theorem w150D6Samples0170Chunk01_first : w150D6Samples0170Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0170Chunk01_second : w150D6Samples0170Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0170Chunk01_third : w150D6Samples0170Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0170Chunk01_fourth : w150D6Samples0170Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0170Chunk01_fifth : w150D6Samples0170Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0170Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3228, 3240, 3270, 4554, 4596, 6312], 7⟩, ⟨⟨0, 114153936⟩, ⟨0, 192000000⟩, ⟨0, 22307784⟩, ⟨106000114, 0⟩, ⟨74716598, 0⟩⟩⟩]

theorem w150D6Samples0170Chunk02_first : w150D6Samples0170Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0170Chunk02_second : w150D6Samples0170Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0170Chunk02_third : w150D6Samples0170Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0170Chunk02_fourth : w150D6Samples0170Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0170Chunk02_fifth : w150D6Samples0170Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0170 : List (SampleRow 6) :=
  w150D6Samples0170Chunk01 ++ w150D6Samples0170Chunk02

theorem w150D6Samples0170_first {row : SampleRow 6} (h : row ∈ w150D6Samples0170) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0170.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0170, List.all_append, Bool.and_self,
      w150D6Samples0170Chunk01_first, w150D6Samples0170Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0170_second {row : SampleRow 6} (h : row ∈ w150D6Samples0170) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0170.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0170, List.all_append, Bool.and_self,
      w150D6Samples0170Chunk01_second, w150D6Samples0170Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0170_third {row : SampleRow 6} (h : row ∈ w150D6Samples0170) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0170.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0170, List.all_append, Bool.and_self,
      w150D6Samples0170Chunk01_third, w150D6Samples0170Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0170_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0170) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0170.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0170, List.all_append, Bool.and_self,
      w150D6Samples0170Chunk01_fourth, w150D6Samples0170Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0170_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0170) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0170.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0170, List.all_append, Bool.and_self,
      w150D6Samples0170Chunk01_fifth, w150D6Samples0170Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
