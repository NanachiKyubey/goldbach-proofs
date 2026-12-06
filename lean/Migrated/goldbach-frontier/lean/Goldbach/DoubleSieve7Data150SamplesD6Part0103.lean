import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0438Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10229, 10646, 11046, 11846, 15954, 19479], 22⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 84564194⟩, ⟨181333450, 0⟩, ⟨85987128, 0⟩⟩⟩]

theorem w150D6Samples0438Chunk01_first : w150D6Samples0438Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0438Chunk01_second : w150D6Samples0438Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0438Chunk01_third : w150D6Samples0438Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0438Chunk01_fourth : w150D6Samples0438Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0438Chunk01_fifth : w150D6Samples0438Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0438 : List (SampleRow 6) :=
  w150D6Samples0438Chunk01

theorem w150D6Samples0438_first {row : SampleRow 6} (h : row ∈ w150D6Samples0438) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0438.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0438, List.all_append, Bool.and_self,
      w150D6Samples0438Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0438_second {row : SampleRow 6} (h : row ∈ w150D6Samples0438) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0438.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0438, List.all_append, Bool.and_self,
      w150D6Samples0438Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0438_third {row : SampleRow 6} (h : row ∈ w150D6Samples0438) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0438.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0438, List.all_append, Bool.and_self,
      w150D6Samples0438Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0438_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0438) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0438.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0438, List.all_append, Bool.and_self,
      w150D6Samples0438Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0438_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0438) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0438.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0438, List.all_append, Bool.and_self,
      w150D6Samples0438Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0439Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2770, 2923, 3161, 3637, 4291, 4818], 6⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 99846244⟩, ⟨123111230, 0⟩, ⟨103577300, 0⟩⟩⟩]

theorem w150D6Samples0439Chunk01_first : w150D6Samples0439Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0439Chunk01_second : w150D6Samples0439Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0439Chunk01_third : w150D6Samples0439Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0439Chunk01_fourth : w150D6Samples0439Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0439Chunk01_fifth : w150D6Samples0439Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0439Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2770, 2821, 3059, 3739, 4393, 4818], 6⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 103307782⟩, ⟨116666786, 0⟩, ⟨107038838, 0⟩⟩⟩]

theorem w150D6Samples0439Chunk02_first : w150D6Samples0439Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0439Chunk02_second : w150D6Samples0439Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0439Chunk02_third : w150D6Samples0439Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0439Chunk02_fourth : w150D6Samples0439Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0439Chunk02_fifth : w150D6Samples0439Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0439 : List (SampleRow 6) :=
  w150D6Samples0439Chunk01 ++ w150D6Samples0439Chunk02

theorem w150D6Samples0439_first {row : SampleRow 6} (h : row ∈ w150D6Samples0439) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0439.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0439, List.all_append, Bool.and_self,
      w150D6Samples0439Chunk01_first, w150D6Samples0439Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0439_second {row : SampleRow 6} (h : row ∈ w150D6Samples0439) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0439.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0439, List.all_append, Bool.and_self,
      w150D6Samples0439Chunk01_second, w150D6Samples0439Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0439_third {row : SampleRow 6} (h : row ∈ w150D6Samples0439) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0439.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0439, List.all_append, Bool.and_self,
      w150D6Samples0439Chunk01_third, w150D6Samples0439Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0439_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0439) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0439.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0439, List.all_append, Bool.and_self,
      w150D6Samples0439Chunk01_fourth, w150D6Samples0439Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0439_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0439) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0439.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0439, List.all_append, Bool.and_self,
      w150D6Samples0439Chunk01_fifth, w150D6Samples0439Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0440Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7021, 7315, 8231, 8895, 10332, 12206], 15⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 96384706⟩, ⟨129555674, 0⟩, ⟨100115762, 0⟩⟩⟩]

theorem w150D6Samples0440Chunk01_first : w150D6Samples0440Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0440Chunk01_second : w150D6Samples0440Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0440Chunk01_third : w150D6Samples0440Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0440Chunk01_fourth : w150D6Samples0440Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0440Chunk01_fifth : w150D6Samples0440Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0440 : List (SampleRow 6) :=
  w150D6Samples0440Chunk01

theorem w150D6Samples0440_first {row : SampleRow 6} (h : row ∈ w150D6Samples0440) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0440.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0440, List.all_append, Bool.and_self,
      w150D6Samples0440Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0440_second {row : SampleRow 6} (h : row ∈ w150D6Samples0440) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0440.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0440, List.all_append, Bool.and_self,
      w150D6Samples0440Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0440_third {row : SampleRow 6} (h : row ∈ w150D6Samples0440) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0440.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0440, List.all_append, Bool.and_self,
      w150D6Samples0440Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0440_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0440) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0440.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0440, List.all_append, Bool.and_self,
      w150D6Samples0440Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0440_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0440) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0440.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0440, List.all_append, Bool.and_self,
      w150D6Samples0440Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0441Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5623, 5925, 6410, 7014, 8144, 10084], 12⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 92923168⟩, ⟨136000118, 0⟩, ⟨96654224, 0⟩⟩⟩]

theorem w150D6Samples0441Chunk01_first : w150D6Samples0441Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0441Chunk01_second : w150D6Samples0441Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0441Chunk01_third : w150D6Samples0441Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0441Chunk01_fourth : w150D6Samples0441Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0441Chunk01_fifth : w150D6Samples0441Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0441Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2821, 2974, 3110, 3688, 4189, 4818], 6⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 89692398⟩, ⟨103111230, 0⟩, ⟨95283712, 0⟩⟩⟩]

theorem w150D6Samples0441Chunk02_first : w150D6Samples0441Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0441Chunk02_second : w150D6Samples0441Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0441Chunk02_third : w150D6Samples0441Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0441Chunk02_fourth : w150D6Samples0441Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0441Chunk02_fifth : w150D6Samples0441Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0441 : List (SampleRow 6) :=
  w150D6Samples0441Chunk01 ++ w150D6Samples0441Chunk02

theorem w150D6Samples0441_first {row : SampleRow 6} (h : row ∈ w150D6Samples0441) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0441.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0441, List.all_append, Bool.and_self,
      w150D6Samples0441Chunk01_first, w150D6Samples0441Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0441_second {row : SampleRow 6} (h : row ∈ w150D6Samples0441) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0441.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0441, List.all_append, Bool.and_self,
      w150D6Samples0441Chunk01_second, w150D6Samples0441Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0441_third {row : SampleRow 6} (h : row ∈ w150D6Samples0441) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0441.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0441, List.all_append, Bool.and_self,
      w150D6Samples0441Chunk01_third, w150D6Samples0441Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0441_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0441) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0441.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0441, List.all_append, Bool.and_self,
      w150D6Samples0441Chunk01_fourth, w150D6Samples0441Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0441_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0441) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0441.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0441, List.all_append, Bool.and_self,
      w150D6Samples0441Chunk01_fifth, w150D6Samples0441Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
