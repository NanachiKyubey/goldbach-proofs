import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0447Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5114, 5499, 5695, 6915, 7535, 8842], 11⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 92000090⟩, ⟨93777898, 0⟩, ⟨97602088, 0⟩⟩⟩]

theorem w150D6Samples0447Chunk01_first : w150D6Samples0447Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0447Chunk01_second : w150D6Samples0447Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0447Chunk01_third : w150D6Samples0447Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0447Chunk01_fourth : w150D6Samples0447Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0447Chunk01_fifth : w150D6Samples0447Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0447Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2787, 2889, 2991, 3858, 4257, 4818], 6⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 95461628⟩, ⟨87333454, 0⟩, ⟨101063626, 0⟩⟩⟩]

theorem w150D6Samples0447Chunk02_first : w150D6Samples0447Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0447Chunk02_second : w150D6Samples0447Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0447Chunk02_third : w150D6Samples0447Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0447Chunk02_fourth : w150D6Samples0447Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0447Chunk02_fifth : w150D6Samples0447Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0447 : List (SampleRow 6) :=
  w150D6Samples0447Chunk01 ++ w150D6Samples0447Chunk02

theorem w150D6Samples0447_first {row : SampleRow 6} (h : row ∈ w150D6Samples0447) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0447.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0447, List.all_append, Bool.and_self,
      w150D6Samples0447Chunk01_first, w150D6Samples0447Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0447_second {row : SampleRow 6} (h : row ∈ w150D6Samples0447) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0447.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0447, List.all_append, Bool.and_self,
      w150D6Samples0447Chunk01_second, w150D6Samples0447Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0447_third {row : SampleRow 6} (h : row ∈ w150D6Samples0447) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0447.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0447, List.all_append, Bool.and_self,
      w150D6Samples0447Chunk01_third, w150D6Samples0447Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0447_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0447) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0447.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0447, List.all_append, Bool.and_self,
      w150D6Samples0447Chunk01_fourth, w150D6Samples0447Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0447_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0447) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0447.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0447, List.all_append, Bool.and_self,
      w150D6Samples0447Chunk01_fifth, w150D6Samples0447Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0448Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6541, 7047, 7401, 8609, 9496, 11306], 14⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 88538552⟩, ⟨100222342, 0⟩, ⟨94140550, 0⟩⟩⟩]

theorem w150D6Samples0448Chunk01_first : w150D6Samples0448Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0448Chunk01_second : w150D6Samples0448Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0448Chunk01_third : w150D6Samples0448Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0448Chunk01_fourth : w150D6Samples0448Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0448Chunk01_fifth : w150D6Samples0448Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0448 : List (SampleRow 6) :=
  w150D6Samples0448Chunk01

theorem w150D6Samples0448_first {row : SampleRow 6} (h : row ∈ w150D6Samples0448) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0448.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0448, List.all_append, Bool.and_self,
      w150D6Samples0448Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0448_second {row : SampleRow 6} (h : row ∈ w150D6Samples0448) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0448.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0448, List.all_append, Bool.and_self,
      w150D6Samples0448Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0448_third {row : SampleRow 6} (h : row ∈ w150D6Samples0448) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0448.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0448, List.all_append, Bool.and_self,
      w150D6Samples0448Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0448_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0448) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0448.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0448, List.all_append, Bool.and_self,
      w150D6Samples0448Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0448_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0448) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0448.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0448, List.all_append, Bool.and_self,
      w150D6Samples0448Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0449Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6612, 7196, 7228, 8452, 9488, 11424], 14⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 85077014⟩, ⟨106666786, 0⟩, ⟨90679012, 0⟩⟩⟩]

theorem w150D6Samples0449Chunk01_first : w150D6Samples0449Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0449Chunk01_second : w150D6Samples0449Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0449Chunk01_third : w150D6Samples0449Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0449Chunk01_fourth : w150D6Samples0449Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0449Chunk01_fifth : w150D6Samples0449Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0449 : List (SampleRow 6) :=
  w150D6Samples0449Chunk01

theorem w150D6Samples0449_first {row : SampleRow 6} (h : row ∈ w150D6Samples0449) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0449.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0449, List.all_append, Bool.and_self,
      w150D6Samples0449Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0449_second {row : SampleRow 6} (h : row ∈ w150D6Samples0449) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0449.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0449, List.all_append, Bool.and_self,
      w150D6Samples0449Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0449_third {row : SampleRow 6} (h : row ∈ w150D6Samples0449) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0449.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0449, List.all_append, Bool.and_self,
      w150D6Samples0449Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0449_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0449) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0449.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0449, List.all_append, Bool.and_self,
      w150D6Samples0449Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0449_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0449) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0449.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0449, List.all_append, Bool.and_self,
      w150D6Samples0449Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
