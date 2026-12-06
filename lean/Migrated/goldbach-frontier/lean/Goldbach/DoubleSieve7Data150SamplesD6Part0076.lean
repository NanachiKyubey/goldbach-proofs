import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0325Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11042, 11610, 11686, 13018, 14836, 17008], 22⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 92615474⟩, ⟨89333458, 0⟩, ⟨99864456, 0⟩⟩⟩]

theorem w150D6Samples0325Chunk01_first : w150D6Samples0325Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0325Chunk01_second : w150D6Samples0325Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0325Chunk01_third : w150D6Samples0325Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0325Chunk01_fourth : w150D6Samples0325Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0325Chunk01_fifth : w150D6Samples0325Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0325 : List (SampleRow 6) :=
  w150D6Samples0325Chunk01

theorem w150D6Samples0325_first {row : SampleRow 6} (h : row ∈ w150D6Samples0325) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0325.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0325, List.all_append, Bool.and_self,
      w150D6Samples0325Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0325_second {row : SampleRow 6} (h : row ∈ w150D6Samples0325) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0325.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0325, List.all_append, Bool.and_self,
      w150D6Samples0325Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0325_third {row : SampleRow 6} (h : row ∈ w150D6Samples0325) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0325.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0325, List.all_append, Bool.and_self,
      w150D6Samples0325Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0325_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0325) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0325.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0325, List.all_append, Bool.and_self,
      w150D6Samples0325Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0325_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0325) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0325.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0325, List.all_append, Bool.and_self,
      w150D6Samples0325Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0326Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5904, 6388, 6756, 7304, 8092, 8756], 12⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 84153936⟩, ⟨90222346, 0⟩, ⟨94039672, 0⟩⟩⟩]

theorem w150D6Samples0326Chunk01_first : w150D6Samples0326Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0326Chunk01_second : w150D6Samples0326Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0326Chunk01_third : w150D6Samples0326Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0326Chunk01_fourth : w150D6Samples0326Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0326Chunk01_fifth : w150D6Samples0326Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0326 : List (SampleRow 6) :=
  w150D6Samples0326Chunk01

theorem w150D6Samples0326_first {row : SampleRow 6} (h : row ∈ w150D6Samples0326) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0326.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0326, List.all_append, Bool.and_self,
      w150D6Samples0326Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0326_second {row : SampleRow 6} (h : row ∈ w150D6Samples0326) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0326.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0326, List.all_append, Bool.and_self,
      w150D6Samples0326Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0326_third {row : SampleRow 6} (h : row ∈ w150D6Samples0326) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0326.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0326, List.all_append, Bool.and_self,
      w150D6Samples0326Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0326_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0326) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0326.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0326, List.all_append, Bool.and_self,
      w150D6Samples0326Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0326_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0326) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0326.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0326, List.all_append, Bool.and_self,
      w150D6Samples0326Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0327Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11860, 12672, 13584, 14208, 16184, 17892], 24⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 83307782⟩, ⟨83777902, 0⟩, ⟨91744372, 0⟩⟩⟩]

theorem w150D6Samples0327Chunk01_first : w150D6Samples0327Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0327Chunk01_second : w150D6Samples0327Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0327Chunk01_third : w150D6Samples0327Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0327Chunk01_fourth : w150D6Samples0327Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0327Chunk01_fifth : w150D6Samples0327Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0327 : List (SampleRow 6) :=
  w150D6Samples0327Chunk01

theorem w150D6Samples0327_first {row : SampleRow 6} (h : row ∈ w150D6Samples0327) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0327.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0327, List.all_append, Bool.and_self,
      w150D6Samples0327Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0327_second {row : SampleRow 6} (h : row ∈ w150D6Samples0327) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0327.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0327, List.all_append, Bool.and_self,
      w150D6Samples0327Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0327_third {row : SampleRow 6} (h : row ∈ w150D6Samples0327) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0327.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0327, List.all_append, Bool.and_self,
      w150D6Samples0327Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0327_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0327) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0327.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0327, List.all_append, Bool.and_self,
      w150D6Samples0327Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0327_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0327) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0327.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0327, List.all_append, Bool.and_self,
      w150D6Samples0327Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0328Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13172, 14108, 14204, 14984, 17532, 19600], 26⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 82461628⟩, ⟨77333458, 0⟩, ⟨89449072, 0⟩⟩⟩]

theorem w150D6Samples0328Chunk01_first : w150D6Samples0328Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0328Chunk01_second : w150D6Samples0328Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0328Chunk01_third : w150D6Samples0328Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0328Chunk01_fourth : w150D6Samples0328Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0328Chunk01_fifth : w150D6Samples0328Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0328 : List (SampleRow 6) :=
  w150D6Samples0328Chunk01

theorem w150D6Samples0328_first {row : SampleRow 6} (h : row ∈ w150D6Samples0328) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0328.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0328, List.all_append, Bool.and_self,
      w150D6Samples0328Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0328_second {row : SampleRow 6} (h : row ∈ w150D6Samples0328) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0328.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0328, List.all_append, Bool.and_self,
      w150D6Samples0328Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0328_third {row : SampleRow 6} (h : row ∈ w150D6Samples0328) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0328.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0328, List.all_append, Bool.and_self,
      w150D6Samples0328Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0328_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0328) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0328.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0328, List.all_append, Bool.and_self,
      w150D6Samples0328Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0328_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0328) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0328.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0328, List.all_append, Bool.and_self,
      w150D6Samples0328Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0329Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9500, 11114, 11874, 12254, 13480, 13778], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 87615474⟩, ⟨80000124, 0⟩, ⟨99335400, 0⟩⟩⟩]

theorem w150D6Samples0329Chunk01_first : w150D6Samples0329Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0329Chunk01_second : w150D6Samples0329Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0329Chunk01_third : w150D6Samples0329Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0329Chunk01_fourth : w150D6Samples0329Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0329Chunk01_fifth : w150D6Samples0329Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0329 : List (SampleRow 6) :=
  w150D6Samples0329Chunk01

theorem w150D6Samples0329_first {row : SampleRow 6} (h : row ∈ w150D6Samples0329) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0329.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0329, List.all_append, Bool.and_self,
      w150D6Samples0329Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0329_second {row : SampleRow 6} (h : row ∈ w150D6Samples0329) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0329.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0329, List.all_append, Bool.and_self,
      w150D6Samples0329Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0329_third {row : SampleRow 6} (h : row ∈ w150D6Samples0329) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0329.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0329, List.all_append, Bool.and_self,
      w150D6Samples0329Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0329_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0329) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0329.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0329, List.all_append, Bool.and_self,
      w150D6Samples0329Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0329_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0329) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0329.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0329, List.all_append, Bool.and_self,
      w150D6Samples0329Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0330Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7674, 8590, 9346, 9804, 10784, 11402], 16⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 86769320⟩, ⟨73555680, 0⟩, ⟨97040100, 0⟩⟩⟩]

theorem w150D6Samples0330Chunk01_first : w150D6Samples0330Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0330Chunk01_second : w150D6Samples0330Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0330Chunk01_third : w150D6Samples0330Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0330Chunk01_fourth : w150D6Samples0330Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0330Chunk01_fifth : w150D6Samples0330Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0330 : List (SampleRow 6) :=
  w150D6Samples0330Chunk01

theorem w150D6Samples0330_first {row : SampleRow 6} (h : row ∈ w150D6Samples0330) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0330.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0330, List.all_append, Bool.and_self,
      w150D6Samples0330Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0330_second {row : SampleRow 6} (h : row ∈ w150D6Samples0330) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0330.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0330, List.all_append, Bool.and_self,
      w150D6Samples0330Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0330_third {row : SampleRow 6} (h : row ∈ w150D6Samples0330) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0330.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0330, List.all_append, Bool.and_self,
      w150D6Samples0330Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0330_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0330) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0330.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0330, List.all_append, Bool.and_self,
      w150D6Samples0330Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0330_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0330) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0330.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0330, List.all_append, Bool.and_self,
      w150D6Samples0330Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
