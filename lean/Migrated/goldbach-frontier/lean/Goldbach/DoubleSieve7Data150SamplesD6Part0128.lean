import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0552Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2744, 2864, 3968, 3976, 3984, 4064], 6⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 404384708⟩, ⟨308444444, 0⟩, ⟨590324138, 0⟩⟩⟩]

theorem w150D6Samples0552Chunk01_first : w150D6Samples0552Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0552Chunk01_second : w150D6Samples0552Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0552Chunk01_third : w150D6Samples0552Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0552Chunk01_fourth : w150D6Samples0552Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0552Chunk01_fifth : w150D6Samples0552Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0552Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4576, 4716, 6616, 6632, 6684, 6776], 10⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 265615478⟩, ⟨169777778, 0⟩, ⟨436533326, 0⟩⟩⟩]

theorem w150D6Samples0552Chunk02_first : w150D6Samples0552Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0552Chunk02_second : w150D6Samples0552Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0552Chunk02_third : w150D6Samples0552Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0552Chunk02_fourth : w150D6Samples0552Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0552Chunk02_fifth : w150D6Samples0552Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0552 : List (SampleRow 6) :=
  w150D6Samples0552Chunk01 ++ w150D6Samples0552Chunk02

theorem w150D6Samples0552_first {row : SampleRow 6} (h : row ∈ w150D6Samples0552) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0552.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0552, List.all_append, Bool.and_self,
      w150D6Samples0552Chunk01_first, w150D6Samples0552Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0552_second {row : SampleRow 6} (h : row ∈ w150D6Samples0552) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0552.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0552, List.all_append, Bool.and_self,
      w150D6Samples0552Chunk01_second, w150D6Samples0552Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0552_third {row : SampleRow 6} (h : row ∈ w150D6Samples0552) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0552.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0552, List.all_append, Bool.and_self,
      w150D6Samples0552Chunk01_third, w150D6Samples0552Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0552_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0552) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0552.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0552, List.all_append, Bool.and_self,
      w150D6Samples0552Chunk01_fourth, w150D6Samples0552Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0552_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0552) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0552.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0552, List.all_append, Bool.and_self,
      w150D6Samples0552Chunk01_fifth, w150D6Samples0552Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0553Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5960, 6064, 8604, 8660, 8700, 8812], 13⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 126846248⟩, ⟨31111112, 0⟩, ⟨282742514, 0⟩⟩⟩]

theorem w150D6Samples0553Chunk01_first : w150D6Samples0553Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0553Chunk01_second : w150D6Samples0553Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0553Chunk01_third : w150D6Samples0553Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0553Chunk01_fourth : w150D6Samples0553Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0553Chunk01_fifth : w150D6Samples0553Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0553Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2756, 2764, 3968, 4020, 4028, 4064], 6⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 265615478⟩, ⟨169777778, 0⟩, ⟨436533326, 0⟩⟩⟩]

theorem w150D6Samples0553Chunk02_first : w150D6Samples0553Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0553Chunk02_second : w150D6Samples0553Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0553Chunk02_third : w150D6Samples0553Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0553Chunk02_fourth : w150D6Samples0553Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0553Chunk02_fifth : w150D6Samples0553Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0553 : List (SampleRow 6) :=
  w150D6Samples0553Chunk01 ++ w150D6Samples0553Chunk02

theorem w150D6Samples0553_first {row : SampleRow 6} (h : row ∈ w150D6Samples0553) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0553.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0553, List.all_append, Bool.and_self,
      w150D6Samples0553Chunk01_first, w150D6Samples0553Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0553_second {row : SampleRow 6} (h : row ∈ w150D6Samples0553) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0553.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0553, List.all_append, Bool.and_self,
      w150D6Samples0553Chunk01_second, w150D6Samples0553Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0553_third {row : SampleRow 6} (h : row ∈ w150D6Samples0553) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0553.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0553, List.all_append, Bool.and_self,
      w150D6Samples0553Chunk01_third, w150D6Samples0553Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0553_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0553) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0553.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0553, List.all_append, Bool.and_self,
      w150D6Samples0553Chunk01_fourth, w150D6Samples0553Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0553_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0553) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0553.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0553, List.all_append, Bool.and_self,
      w150D6Samples0553Chunk01_fifth, w150D6Samples0553Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0554Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8266, 8334, 11946, 11974, 12036, 12244], 18⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨11922982, 0⟩, ⟨0, 107555554⟩, ⟨128951702, 0⟩⟩⟩]

theorem w150D6Samples0554Chunk01_first : w150D6Samples0554Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0554Chunk01_second : w150D6Samples0554Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0554Chunk01_third : w150D6Samples0554Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0554Chunk01_fourth : w150D6Samples0554Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0554Chunk01_fifth : w150D6Samples0554Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0554 : List (SampleRow 6) :=
  w150D6Samples0554Chunk01

theorem w150D6Samples0554_first {row : SampleRow 6} (h : row ∈ w150D6Samples0554) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0554.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0554, List.all_append, Bool.and_self,
      w150D6Samples0554Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0554_second {row : SampleRow 6} (h : row ∈ w150D6Samples0554) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0554.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0554, List.all_append, Bool.and_self,
      w150D6Samples0554Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0554_third {row : SampleRow 6} (h : row ∈ w150D6Samples0554) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0554.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0554, List.all_append, Bool.and_self,
      w150D6Samples0554Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0554_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0554) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0554.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0554, List.all_append, Bool.and_self,
      w150D6Samples0554Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0554_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0554) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0554.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0554, List.all_append, Bool.and_self,
      w150D6Samples0554Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0555Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5500, 5600, 7948, 7976, 8080, 8096], 12⟩, ⟨⟨0, 195384692⟩, ⟨8000000, 0⟩, ⟨376307590, 0⟩, ⟨44000012, 0⟩, ⟨747469168, 0⟩⟩⟩]

theorem w150D6Samples0555Chunk01_first : w150D6Samples0555Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0555Chunk01_second : w150D6Samples0555Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0555Chunk01_third : w150D6Samples0555Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0555Chunk01_fourth : w150D6Samples0555Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0555Chunk01_fifth : w150D6Samples0555Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0555 : List (SampleRow 6) :=
  w150D6Samples0555Chunk01

theorem w150D6Samples0555_first {row : SampleRow 6} (h : row ∈ w150D6Samples0555) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0555.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0555, List.all_append, Bool.and_self,
      w150D6Samples0555Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0555_second {row : SampleRow 6} (h : row ∈ w150D6Samples0555) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0555.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0555, List.all_append, Bool.and_self,
      w150D6Samples0555Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0555_third {row : SampleRow 6} (h : row ∈ w150D6Samples0555) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0555.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0555, List.all_append, Bool.and_self,
      w150D6Samples0555Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0555_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0555) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0555.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0555, List.all_append, Bool.and_self,
      w150D6Samples0555Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0555_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0555) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0555.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0555, List.all_append, Bool.and_self,
      w150D6Samples0555Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
