import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0049Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7823, 7874, 7925, 7942, 7976, 8928, 9132], 16⟩, ⟨⟨0, 466538784⟩, ⟨0, 720000000⟩, ⟨0, 312820772⟩, ⟨820000322, 0⟩, ⟨371435668, 0⟩⟩⟩]

theorem w150D7Samples0049Chunk01_first : w150D7Samples0049Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0049Chunk01_second : w150D7Samples0049Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0049Chunk01_third : w150D7Samples0049Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0049Chunk01_fourth : w150D7Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0049Chunk01_fifth : w150D7Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0049Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8735, 8786, 8837, 9058, 9092, 9942, 10350], 18⟩, ⟨⟨0, 441692630⟩, ⟨0, 672000000⟩, ⟨0, 285846412⟩, ⟨806666988, 0⟩, ⟨348642080, 0⟩⟩⟩]

theorem w150D7Samples0049Chunk02_first : w150D7Samples0049Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0049Chunk02_second : w150D7Samples0049Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0049Chunk02_third : w150D7Samples0049Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0049Chunk02_fourth : w150D7Samples0049Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0049Chunk02_fifth : w150D7Samples0049Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0049 : List (SampleRow 7) :=
  w150D7Samples0049Chunk01 ++ w150D7Samples0049Chunk02

theorem w150D7Samples0049_first {row : SampleRow 7} (h : row ∈ w150D7Samples0049) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0049.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0049, List.all_append, Bool.and_self,
      w150D7Samples0049Chunk01_first, w150D7Samples0049Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0049_second {row : SampleRow 7} (h : row ∈ w150D7Samples0049) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0049.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0049, List.all_append, Bool.and_self,
      w150D7Samples0049Chunk01_second, w150D7Samples0049Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0049_third {row : SampleRow 7} (h : row ∈ w150D7Samples0049) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0049.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0049, List.all_append, Bool.and_self,
      w150D7Samples0049Chunk01_third, w150D7Samples0049Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0049_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0049) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0049.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0049, List.all_append, Bool.and_self,
      w150D7Samples0049Chunk01_fourth, w150D7Samples0049Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0049_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0049) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0049.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0049, List.all_append, Bool.and_self,
      w150D7Samples0049Chunk01_fifth, w150D7Samples0049Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0050Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6707, 6758, 6809, 7132, 7166, 7812, 8016], 14⟩, ⟨⟨0, 416846476⟩, ⟨0, 624000000⟩, ⟨0, 258872052⟩, ⟨793333654, 0⟩, ⟨325848492, 0⟩⟩⟩]

theorem w150D7Samples0050Chunk01_first : w150D7Samples0050Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0050Chunk01_second : w150D7Samples0050Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0050Chunk01_third : w150D7Samples0050Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0050Chunk01_fourth : w150D7Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0050Chunk01_fifth : w150D7Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0050Chunk02 : List (SampleRow 7) := [
  ⟨⟨![9681, 9732, 9851, 10055, 10157, 11024, 11500], 20⟩, ⟨⟨0, 416846476⟩, ⟨0, 624000000⟩, ⟨0, 258872052⟩, ⟨793333654, 0⟩, ⟨325848492, 0⟩⟩⟩]

theorem w150D7Samples0050Chunk02_first : w150D7Samples0050Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0050Chunk02_second : w150D7Samples0050Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0050Chunk02_third : w150D7Samples0050Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0050Chunk02_fourth : w150D7Samples0050Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0050Chunk02_fifth : w150D7Samples0050Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0050 : List (SampleRow 7) :=
  w150D7Samples0050Chunk01 ++ w150D7Samples0050Chunk02

theorem w150D7Samples0050_first {row : SampleRow 7} (h : row ∈ w150D7Samples0050) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0050.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0050, List.all_append, Bool.and_self,
      w150D7Samples0050Chunk01_first, w150D7Samples0050Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0050_second {row : SampleRow 7} (h : row ∈ w150D7Samples0050) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0050.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0050, List.all_append, Bool.and_self,
      w150D7Samples0050Chunk01_second, w150D7Samples0050Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0050_third {row : SampleRow 7} (h : row ∈ w150D7Samples0050) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0050.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0050, List.all_append, Bool.and_self,
      w150D7Samples0050Chunk01_third, w150D7Samples0050Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0050_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0050) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0050.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0050, List.all_append, Bool.and_self,
      w150D7Samples0050Chunk01_fourth, w150D7Samples0050Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0050_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0050) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0050.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0050, List.all_append, Bool.and_self,
      w150D7Samples0050Chunk01_fifth, w150D7Samples0050Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
