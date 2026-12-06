import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0486Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8472, 9294, 10842, 11952, 12024, 12216], 18⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 89153934⟩, ⟨60666716, 0⟩, ⟨102131172, 0⟩⟩⟩]

theorem w150D6Samples0486Chunk01_first : w150D6Samples0486Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0486Chunk01_second : w150D6Samples0486Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0486Chunk01_third : w150D6Samples0486Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0486Chunk01_fourth : w150D6Samples0486Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0486Chunk01_fifth : w150D6Samples0486Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0486 : List (SampleRow 6) :=
  w150D6Samples0486Chunk01

theorem w150D6Samples0486_first {row : SampleRow 6} (h : row ∈ w150D6Samples0486) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0486.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0486, List.all_append, Bool.and_self,
      w150D6Samples0486Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0486_second {row : SampleRow 6} (h : row ∈ w150D6Samples0486) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0486.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0486, List.all_append, Bool.and_self,
      w150D6Samples0486Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0486_third {row : SampleRow 6} (h : row ∈ w150D6Samples0486) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0486.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0486, List.all_append, Bool.and_self,
      w150D6Samples0486Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0486_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0486) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0486.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0486, List.all_append, Bool.and_self,
      w150D6Samples0486Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0486_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0486) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0486.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0486, List.all_append, Bool.and_self,
      w150D6Samples0486Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0487Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4140, 4212, 5868, 5952, 6000, 6228], 9⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 96692398⟩, ⟨47777828, 0⟩, ⟨105454248, 0⟩⟩⟩]

theorem w150D6Samples0487Chunk01_first : w150D6Samples0487Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0487Chunk01_second : w150D6Samples0487Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0487Chunk01_third : w150D6Samples0487Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0487Chunk01_fourth : w150D6Samples0487Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0487Chunk01_fifth : w150D6Samples0487Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0487Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2752, 2888, 3952, 3968, 3976, 4064], 6⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 380307782⟩, ⟨312222270, 0⟩, ⟨423551682, 0⟩⟩⟩]

theorem w150D6Samples0487Chunk02_first : w150D6Samples0487Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0487Chunk02_second : w150D6Samples0487Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0487Chunk02_third : w150D6Samples0487Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0487Chunk02_fourth : w150D6Samples0487Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0487Chunk02_fifth : w150D6Samples0487Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0487 : List (SampleRow 6) :=
  w150D6Samples0487Chunk01 ++ w150D6Samples0487Chunk02

theorem w150D6Samples0487_first {row : SampleRow 6} (h : row ∈ w150D6Samples0487) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0487.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0487, List.all_append, Bool.and_self,
      w150D6Samples0487Chunk01_first, w150D6Samples0487Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0487_second {row : SampleRow 6} (h : row ∈ w150D6Samples0487) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0487.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0487, List.all_append, Bool.and_self,
      w150D6Samples0487Chunk01_second, w150D6Samples0487Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0487_third {row : SampleRow 6} (h : row ∈ w150D6Samples0487) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0487.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0487, List.all_append, Bool.and_self,
      w150D6Samples0487Chunk01_third, w150D6Samples0487Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0487_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0487) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0487.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0487, List.all_append, Bool.and_self,
      w150D6Samples0487Chunk01_fourth, w150D6Samples0487Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0487_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0487) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0487.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0487, List.all_append, Bool.and_self,
      w150D6Samples0487Chunk01_fifth, w150D6Samples0487Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0488Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4592, 4756, 6584, 6616, 6676, 6776], 10⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 236923166⟩, ⟨173555604, 0⟩, ⟨264617922, 0⟩⟩⟩]

theorem w150D6Samples0488Chunk01_first : w150D6Samples0488Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0488Chunk01_second : w150D6Samples0488Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0488Chunk01_third : w150D6Samples0488Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0488Chunk01_fourth : w150D6Samples0488Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0488Chunk01_fifth : w150D6Samples0488Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0488 : List (SampleRow 6) :=
  w150D6Samples0488Chunk01

theorem w150D6Samples0488_first {row : SampleRow 6} (h : row ∈ w150D6Samples0488) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0488.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0488, List.all_append, Bool.and_self,
      w150D6Samples0488Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0488_second {row : SampleRow 6} (h : row ∈ w150D6Samples0488) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0488.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0488, List.all_append, Bool.and_self,
      w150D6Samples0488Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0488_third {row : SampleRow 6} (h : row ∈ w150D6Samples0488) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0488.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0488, List.all_append, Bool.and_self,
      w150D6Samples0488Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0488_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0488) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0488.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0488, List.all_append, Bool.and_self,
      w150D6Samples0488Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0488_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0488) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0488.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0488, List.all_append, Bool.and_self,
      w150D6Samples0488Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0489Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8364, 8508, 11772, 11932, 12016, 12208], 18⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 93538550⟩, ⟨34888938, 0⟩, ⟨105684162, 0⟩⟩⟩]

theorem w150D6Samples0489Chunk01_first : w150D6Samples0489Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0489Chunk01_second : w150D6Samples0489Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0489Chunk01_third : w150D6Samples0489Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0489Chunk01_fourth : w150D6Samples0489Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0489Chunk01_fifth : w150D6Samples0489Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0489 : List (SampleRow 6) :=
  w150D6Samples0489Chunk01

theorem w150D6Samples0489_first {row : SampleRow 6} (h : row ∈ w150D6Samples0489) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0489.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0489, List.all_append, Bool.and_self,
      w150D6Samples0489Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0489_second {row : SampleRow 6} (h : row ∈ w150D6Samples0489) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0489.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0489, List.all_append, Bool.and_self,
      w150D6Samples0489Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0489_third {row : SampleRow 6} (h : row ∈ w150D6Samples0489) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0489.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0489, List.all_append, Bool.and_self,
      w150D6Samples0489Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0489_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0489) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0489.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0489, List.all_append, Bool.and_self,
      w150D6Samples0489Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0489_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0489) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0489.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0489, List.all_append, Bool.and_self,
      w150D6Samples0489Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0490Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6572, 6596, 9088, 9300, 9356, 9488], 14⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 89769318⟩, ⟨41333382, 0⟩, ⟨104022624, 0⟩⟩⟩]

theorem w150D6Samples0490Chunk01_first : w150D6Samples0490Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0490Chunk01_second : w150D6Samples0490Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0490Chunk01_third : w150D6Samples0490Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0490Chunk01_fourth : w150D6Samples0490Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0490Chunk01_fifth : w150D6Samples0490Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0490 : List (SampleRow 6) :=
  w150D6Samples0490Chunk01

theorem w150D6Samples0490_first {row : SampleRow 6} (h : row ∈ w150D6Samples0490) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0490.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0490, List.all_append, Bool.and_self,
      w150D6Samples0490Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0490_second {row : SampleRow 6} (h : row ∈ w150D6Samples0490) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0490.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0490, List.all_append, Bool.and_self,
      w150D6Samples0490Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0490_third {row : SampleRow 6} (h : row ∈ w150D6Samples0490) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0490.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0490, List.all_append, Bool.and_self,
      w150D6Samples0490Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0490_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0490) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0490.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0490, List.all_append, Bool.and_self,
      w150D6Samples0490Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0490_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0490) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0490.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0490, List.all_append, Bool.and_self,
      w150D6Samples0490Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
