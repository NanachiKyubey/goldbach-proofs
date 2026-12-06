import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0535Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4596, 4620, 6576, 6724, 6736, 6748], 10⟩, ⟨⟨0, 62307774⟩, ⟨0, 116000000⟩, ⟨29538366, 0⟩, ⟨0, 62666578⟩, ⟨115758870, 0⟩⟩⟩]

theorem w150D6Samples0535Chunk01_first : w150D6Samples0535Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0535Chunk01_second : w150D6Samples0535Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0535Chunk01_third : w150D6Samples0535Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0535Chunk01_fourth : w150D6Samples0535Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0535Chunk01_fifth : w150D6Samples0535Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0535 : List (SampleRow 6) :=
  w150D6Samples0535Chunk01

theorem w150D6Samples0535_first {row : SampleRow 6} (h : row ∈ w150D6Samples0535) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0535.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0535, List.all_append, Bool.and_self,
      w150D6Samples0535Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0535_second {row : SampleRow 6} (h : row ∈ w150D6Samples0535) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0535.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0535, List.all_append, Bool.and_self,
      w150D6Samples0535Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0535_third {row : SampleRow 6} (h : row ∈ w150D6Samples0535) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0535.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0535, List.all_append, Bool.and_self,
      w150D6Samples0535Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0535_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0535) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0535.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0535, List.all_append, Bool.and_self,
      w150D6Samples0535Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0535_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0535) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0535.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0535, List.all_append, Bool.and_self,
      w150D6Samples0535Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0536Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10462, 10915, 11821, 14816, 14848, 16338], 22⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 98692396⟩, ⟨106666776, 0⟩, ⟨121423424, 0⟩⟩⟩]

theorem w150D6Samples0536Chunk01_first : w150D6Samples0536Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0536Chunk01_second : w150D6Samples0536Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0536Chunk01_third : w150D6Samples0536Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0536Chunk01_fourth : w150D6Samples0536Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0536Chunk01_fifth : w150D6Samples0536Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0536 : List (SampleRow 6) :=
  w150D6Samples0536Chunk01

theorem w150D6Samples0536_first {row : SampleRow 6} (h : row ∈ w150D6Samples0536) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0536.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0536, List.all_append, Bool.and_self,
      w150D6Samples0536Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0536_second {row : SampleRow 6} (h : row ∈ w150D6Samples0536) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0536.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0536, List.all_append, Bool.and_self,
      w150D6Samples0536Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0536_third {row : SampleRow 6} (h : row ∈ w150D6Samples0536) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0536.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0536, List.all_append, Bool.and_self,
      w150D6Samples0536Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0536_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0536) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0536.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0536, List.all_append, Bool.and_self,
      w150D6Samples0536Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0536_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0536) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0536.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0536, List.all_append, Bool.and_self,
      w150D6Samples0536Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0537Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9312, 9810, 10806, 12780, 12812, 12880], 19⟩, ⟨⟨0, 57077006⟩, ⟨0, 116000000⟩, ⟨32538374, 0⟩, ⟨0, 38666558⟩, ⟨112604194, 0⟩⟩⟩]

theorem w150D6Samples0537Chunk01_first : w150D6Samples0537Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0537Chunk01_second : w150D6Samples0537Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0537Chunk01_third : w150D6Samples0537Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0537Chunk01_fourth : w150D6Samples0537Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0537Chunk01_fifth : w150D6Samples0537Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0537 : List (SampleRow 6) :=
  w150D6Samples0537Chunk01

theorem w150D6Samples0537_first {row : SampleRow 6} (h : row ∈ w150D6Samples0537) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0537.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0537, List.all_append, Bool.and_self,
      w150D6Samples0537Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0537_second {row : SampleRow 6} (h : row ∈ w150D6Samples0537) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0537.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0537, List.all_append, Bool.and_self,
      w150D6Samples0537Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0537_third {row : SampleRow 6} (h : row ∈ w150D6Samples0537) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0537.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0537, List.all_append, Bool.and_self,
      w150D6Samples0537Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0537_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0537) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0537.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0537, List.all_append, Bool.and_self,
      w150D6Samples0537Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0537_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0537) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0537.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0537, List.all_append, Bool.and_self,
      w150D6Samples0537Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0538Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6408, 7128, 8520, 9416, 9440, 9488], 14⟩, ⟨⟨0, 59692390⟩, ⟨0, 116000000⟩, ⟨31922990, 0⟩, ⟨0, 57999892⟩, ⟨114684110, 0⟩⟩⟩]

theorem w150D6Samples0538Chunk01_first : w150D6Samples0538Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0538Chunk01_second : w150D6Samples0538Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0538Chunk01_third : w150D6Samples0538Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0538Chunk01_fourth : w150D6Samples0538Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0538Chunk01_fifth : w150D6Samples0538Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0538 : List (SampleRow 6) :=
  w150D6Samples0538Chunk01

theorem w150D6Samples0538_first {row : SampleRow 6} (h : row ∈ w150D6Samples0538) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0538.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0538, List.all_append, Bool.and_self,
      w150D6Samples0538Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0538_second {row : SampleRow 6} (h : row ∈ w150D6Samples0538) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0538.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0538, List.all_append, Bool.and_self,
      w150D6Samples0538Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0538_third {row : SampleRow 6} (h : row ∈ w150D6Samples0538) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0538.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0538, List.all_append, Bool.and_self,
      w150D6Samples0538Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0538_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0538) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0538.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0538, List.all_append, Bool.and_self,
      w150D6Samples0538Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0538_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0538) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0538.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0538, List.all_append, Bool.and_self,
      w150D6Samples0538Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0539Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4122, 4134, 5928, 6052, 6068, 6096], 9⟩, ⟨⟨0, 62307774⟩, ⟨0, 116000000⟩, ⟨31307606, 0⟩, ⟨0, 77333226⟩, ⟨116764026, 0⟩⟩⟩]

theorem w150D6Samples0539Chunk01_first : w150D6Samples0539Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0539Chunk01_second : w150D6Samples0539Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0539Chunk01_third : w150D6Samples0539Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0539Chunk01_fourth : w150D6Samples0539Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0539Chunk01_fifth : w150D6Samples0539Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0539 : List (SampleRow 6) :=
  w150D6Samples0539Chunk01

theorem w150D6Samples0539_first {row : SampleRow 6} (h : row ∈ w150D6Samples0539) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0539.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0539, List.all_append, Bool.and_self,
      w150D6Samples0539Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0539_second {row : SampleRow 6} (h : row ∈ w150D6Samples0539) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0539.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0539, List.all_append, Bool.and_self,
      w150D6Samples0539Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0539_third {row : SampleRow 6} (h : row ∈ w150D6Samples0539) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0539.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0539, List.all_append, Bool.and_self,
      w150D6Samples0539Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0539_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0539) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0539.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0539, List.all_append, Bool.and_self,
      w150D6Samples0539Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0539_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0539) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0539.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0539, List.all_append, Bool.and_self,
      w150D6Samples0539Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0540Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7522, 7669, 7963, 10776, 10800, 12870], 16⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102153944⟩, ⟨92666754, 0⟩, ⟨107840938, 0⟩⟩⟩]

theorem w150D6Samples0540Chunk01_first : w150D6Samples0540Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0540Chunk01_second : w150D6Samples0540Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0540Chunk01_third : w150D6Samples0540Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0540Chunk01_fourth : w150D6Samples0540Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0540Chunk01_fifth : w150D6Samples0540Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0540 : List (SampleRow 6) :=
  w150D6Samples0540Chunk01

theorem w150D6Samples0540_first {row : SampleRow 6} (h : row ∈ w150D6Samples0540) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0540.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0540, List.all_append, Bool.and_self,
      w150D6Samples0540Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0540_second {row : SampleRow 6} (h : row ∈ w150D6Samples0540) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0540.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0540, List.all_append, Bool.and_self,
      w150D6Samples0540Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0540_third {row : SampleRow 6} (h : row ∈ w150D6Samples0540) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0540.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0540, List.all_append, Bool.and_self,
      w150D6Samples0540Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0540_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0540) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0540.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0540, List.all_append, Bool.and_self,
      w150D6Samples0540Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0540_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0540) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0540.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0540, List.all_append, Bool.and_self,
      w150D6Samples0540Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
