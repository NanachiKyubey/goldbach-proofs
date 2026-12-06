import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0491Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6970, 7026, 9844, 9924, 10004, 10232], 15⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 97307782⟩, ⟨28444494, 0⟩, ⟨107345700, 0⟩⟩⟩]

theorem w150D6Samples0491Chunk01_first : w150D6Samples0491Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0491Chunk01_second : w150D6Samples0491Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0491Chunk01_third : w150D6Samples0491Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0491Chunk01_fourth : w150D6Samples0491Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0491Chunk01_fifth : w150D6Samples0491Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0491 : List (SampleRow 6) :=
  w150D6Samples0491Chunk01

theorem w150D6Samples0491_first {row : SampleRow 6} (h : row ∈ w150D6Samples0491) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0491.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0491, List.all_append, Bool.and_self,
      w150D6Samples0491Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0491_second {row : SampleRow 6} (h : row ∈ w150D6Samples0491) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0491.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0491, List.all_append, Bool.and_self,
      w150D6Samples0491Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0491_third {row : SampleRow 6} (h : row ∈ w150D6Samples0491) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0491.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0491, List.all_append, Bool.and_self,
      w150D6Samples0491Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0491_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0491) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0491.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0491, List.all_append, Bool.and_self,
      w150D6Samples0491Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0491_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0491) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0491.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0491, List.all_append, Bool.and_self,
      w150D6Samples0491Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0492Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6948, 7257, 7659, 9936, 10008, 12192], 15⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102461638⟩, ⟨78000028, 0⟩, ⟨106676886, 0⟩⟩⟩]

theorem w150D6Samples0492Chunk01_first : w150D6Samples0492Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0492Chunk01_second : w150D6Samples0492Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0492Chunk01_third : w150D6Samples0492Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0492Chunk01_fourth : w150D6Samples0492Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0492Chunk01_fifth : w150D6Samples0492Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0492 : List (SampleRow 6) :=
  w150D6Samples0492Chunk01

theorem w150D6Samples0492_first {row : SampleRow 6} (h : row ∈ w150D6Samples0492) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0492.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0492, List.all_append, Bool.and_self,
      w150D6Samples0492Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0492_second {row : SampleRow 6} (h : row ∈ w150D6Samples0492) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0492.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0492, List.all_append, Bool.and_self,
      w150D6Samples0492Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0492_third {row : SampleRow 6} (h : row ∈ w150D6Samples0492) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0492.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0492, List.all_append, Bool.and_self,
      w150D6Samples0492Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0492_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0492) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0492.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0492, List.all_append, Bool.and_self,
      w150D6Samples0492Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0492_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0492) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0492.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0492, List.all_append, Bool.and_self,
      w150D6Samples0492Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0493Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5694, 5811, 6045, 7968, 8016, 9666], 12⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102153944⟩, ⟨78000028, 0⟩, ⟨108476886, 0⟩⟩⟩]

theorem w150D6Samples0493Chunk01_first : w150D6Samples0493Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0493Chunk01_second : w150D6Samples0493Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0493Chunk01_third : w150D6Samples0493Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0493Chunk01_fourth : w150D6Samples0493Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0493Chunk01_fifth : w150D6Samples0493Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0493 : List (SampleRow 6) :=
  w150D6Samples0493Chunk01

theorem w150D6Samples0493_first {row : SampleRow 6} (h : row ∈ w150D6Samples0493) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0493.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0493, List.all_append, Bool.and_self,
      w150D6Samples0493Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0493_second {row : SampleRow 6} (h : row ∈ w150D6Samples0493) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0493.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0493, List.all_append, Bool.and_self,
      w150D6Samples0493Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0493_third {row : SampleRow 6} (h : row ∈ w150D6Samples0493) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0493.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0493, List.all_append, Bool.and_self,
      w150D6Samples0493Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0493_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0493) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0493.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0493, List.all_append, Bool.and_self,
      w150D6Samples0493Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0493_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0493) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0493.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0493, List.all_append, Bool.and_self,
      w150D6Samples0493Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0494Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6456, 6528, 7206, 9264, 9336, 11610], 14⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102769332⟩, ⟨78000028, 0⟩, ⟨104876886, 0⟩⟩⟩]

theorem w150D6Samples0494Chunk01_first : w150D6Samples0494Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0494Chunk01_second : w150D6Samples0494Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0494Chunk01_third : w150D6Samples0494Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0494Chunk01_fourth : w150D6Samples0494Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0494Chunk01_fifth : w150D6Samples0494Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0494 : List (SampleRow 6) :=
  w150D6Samples0494Chunk01

theorem w150D6Samples0494_first {row : SampleRow 6} (h : row ∈ w150D6Samples0494) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0494.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0494, List.all_append, Bool.and_self,
      w150D6Samples0494Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0494_second {row : SampleRow 6} (h : row ∈ w150D6Samples0494) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0494.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0494, List.all_append, Bool.and_self,
      w150D6Samples0494Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0494_third {row : SampleRow 6} (h : row ∈ w150D6Samples0494) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0494.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0494, List.all_append, Bool.and_self,
      w150D6Samples0494Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0494_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0494) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0494.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0494, List.all_append, Bool.and_self,
      w150D6Samples0494Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0494_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0494) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0494.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0494, List.all_append, Bool.and_self,
      w150D6Samples0494Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0495Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5512, 5554, 5602, 7938, 7986, 10608], 12⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 103077026⟩, ⟨78000028, 0⟩, ⟨103076886, 0⟩⟩⟩]

theorem w150D6Samples0495Chunk01_first : w150D6Samples0495Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0495Chunk01_second : w150D6Samples0495Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0495Chunk01_third : w150D6Samples0495Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0495Chunk01_fourth : w150D6Samples0495Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0495Chunk01_fifth : w150D6Samples0495Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0495Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2740, 2746, 2758, 3966, 3978, 5412], 6⟩, ⟨⟨0, 145538530⟩, ⟨0, 192000000⟩, ⟨0, 60615474⟩, ⟨70000028, 0⟩, ⟨110451246, 0⟩⟩⟩]

theorem w150D6Samples0495Chunk02_first : w150D6Samples0495Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0495Chunk02_second : w150D6Samples0495Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0495Chunk02_third : w150D6Samples0495Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0495Chunk02_fourth : w150D6Samples0495Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0495Chunk02_fifth : w150D6Samples0495Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0495 : List (SampleRow 6) :=
  w150D6Samples0495Chunk01 ++ w150D6Samples0495Chunk02

theorem w150D6Samples0495_first {row : SampleRow 6} (h : row ∈ w150D6Samples0495) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0495.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0495, List.all_append, Bool.and_self,
      w150D6Samples0495Chunk01_first, w150D6Samples0495Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0495_second {row : SampleRow 6} (h : row ∈ w150D6Samples0495) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0495.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0495, List.all_append, Bool.and_self,
      w150D6Samples0495Chunk01_second, w150D6Samples0495Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0495_third {row : SampleRow 6} (h : row ∈ w150D6Samples0495) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0495.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0495, List.all_append, Bool.and_self,
      w150D6Samples0495Chunk01_third, w150D6Samples0495Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0495_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0495) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0495.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0495, List.all_append, Bool.and_self,
      w150D6Samples0495Chunk01_fourth, w150D6Samples0495Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0495_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0495) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0495.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0495, List.all_append, Bool.and_self,
      w150D6Samples0495Chunk01_fifth, w150D6Samples0495Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
