import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0431Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6707, 7081, 7336, 7795, 9859, 11622], 14⟩, ⟨⟨0, 165384714⟩, ⟨0, 240000000⟩, ⟨0, 100769322⟩, ⟨165333450, 0⟩, ⟨102629436, 0⟩⟩⟩]

theorem w150D6Samples0431Chunk01_first : w150D6Samples0431Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0431Chunk01_second : w150D6Samples0431Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0431Chunk01_third : w150D6Samples0431Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0431Chunk01_fourth : w150D6Samples0431Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0431Chunk01_fifth : w150D6Samples0431Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0431 : List (SampleRow 6) :=
  w150D6Samples0431Chunk01

theorem w150D6Samples0431_first {row : SampleRow 6} (h : row ∈ w150D6Samples0431) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0431.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0431, List.all_append, Bool.and_self,
      w150D6Samples0431Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0431_second {row : SampleRow 6} (h : row ∈ w150D6Samples0431) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0431.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0431, List.all_append, Bool.and_self,
      w150D6Samples0431Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0431_third {row : SampleRow 6} (h : row ∈ w150D6Samples0431) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0431.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0431, List.all_append, Bool.and_self,
      w150D6Samples0431Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0431_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0431) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0431.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0431, List.all_append, Bool.and_self,
      w150D6Samples0431Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0431_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0431) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0431.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0431, List.all_append, Bool.and_self,
      w150D6Samples0431Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0432Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6809, 6979, 7234, 7693, 9961, 11724], 14⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 110923168⟩, ⟨185333450, 0⟩, ⟨110923024, 0⟩⟩⟩]

theorem w150D6Samples0432Chunk01_first : w150D6Samples0432Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0432Chunk01_second : w150D6Samples0432Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0432Chunk01_third : w150D6Samples0432Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0432Chunk01_fourth : w150D6Samples0432Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0432Chunk01_fifth : w150D6Samples0432Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0432 : List (SampleRow 6) :=
  w150D6Samples0432Chunk01

theorem w150D6Samples0432_first {row : SampleRow 6} (h : row ∈ w150D6Samples0432) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0432.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0432, List.all_append, Bool.and_self,
      w150D6Samples0432Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0432_second {row : SampleRow 6} (h : row ∈ w150D6Samples0432) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0432.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0432, List.all_append, Bool.and_self,
      w150D6Samples0432Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0432_third {row : SampleRow 6} (h : row ∈ w150D6Samples0432) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0432.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0432, List.all_append, Bool.and_self,
      w150D6Samples0432Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0432_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0432) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0432.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0432, List.all_append, Bool.and_self,
      w150D6Samples0432Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0432_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0432) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0432.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0432, List.all_append, Bool.and_self,
      w150D6Samples0432Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0433Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6319, 6523, 6880, 7339, 9039, 10700], 13⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 90615476⟩, ⟨145333450, 0⟩, ⟨94335848, 0⟩⟩⟩]

theorem w150D6Samples0433Chunk01_first : w150D6Samples0433Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0433Chunk01_second : w150D6Samples0433Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0433Chunk01_third : w150D6Samples0433Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0433Chunk01_fourth : w150D6Samples0433Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0433Chunk01_fifth : w150D6Samples0433Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0433Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2872, 3025, 3059, 3586, 4240, 4818], 6⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 87384706⟩, ⟨112444562, 0⟩, ⟨92965336, 0⟩⟩⟩]

theorem w150D6Samples0433Chunk02_first : w150D6Samples0433Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0433Chunk02_second : w150D6Samples0433Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0433Chunk02_third : w150D6Samples0433Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0433Chunk02_fourth : w150D6Samples0433Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0433Chunk02_fifth : w150D6Samples0433Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0433 : List (SampleRow 6) :=
  w150D6Samples0433Chunk01 ++ w150D6Samples0433Chunk02

theorem w150D6Samples0433_first {row : SampleRow 6} (h : row ∈ w150D6Samples0433) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0433.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0433, List.all_append, Bool.and_self,
      w150D6Samples0433Chunk01_first, w150D6Samples0433Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0433_second {row : SampleRow 6} (h : row ∈ w150D6Samples0433) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0433.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0433, List.all_append, Bool.and_self,
      w150D6Samples0433Chunk01_second, w150D6Samples0433Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0433_third {row : SampleRow 6} (h : row ∈ w150D6Samples0433) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0433.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0433, List.all_append, Bool.and_self,
      w150D6Samples0433Chunk01_third, w150D6Samples0433Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0433_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0433) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0433.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0433, List.all_append, Bool.and_self,
      w150D6Samples0433Chunk01_fourth, w150D6Samples0433Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0433_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0433) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0433.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0433, List.all_append, Bool.and_self,
      w150D6Samples0433Chunk01_fifth, w150D6Samples0433Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0434Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2872, 2923, 2957, 3688, 4342, 4818], 6⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 90846244⟩, ⟨106000118, 0⟩, ⟨96426874, 0⟩⟩⟩]

theorem w150D6Samples0434Chunk01_first : w150D6Samples0434Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0434Chunk01_second : w150D6Samples0434Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0434Chunk01_third : w150D6Samples0434Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0434Chunk01_fourth : w150D6Samples0434Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0434Chunk01_fifth : w150D6Samples0434Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0434Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2923, 3025, 3110, 3535, 4189, 4818], 6⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 83923168⟩, ⟨118889006, 0⟩, ⟨89503798, 0⟩⟩⟩]

theorem w150D6Samples0434Chunk02_first : w150D6Samples0434Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0434Chunk02_second : w150D6Samples0434Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0434Chunk02_third : w150D6Samples0434Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0434Chunk02_fourth : w150D6Samples0434Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0434Chunk02_fifth : w150D6Samples0434Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0434 : List (SampleRow 6) :=
  w150D6Samples0434Chunk01 ++ w150D6Samples0434Chunk02

theorem w150D6Samples0434_first {row : SampleRow 6} (h : row ∈ w150D6Samples0434) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0434.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0434, List.all_append, Bool.and_self,
      w150D6Samples0434Chunk01_first, w150D6Samples0434Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0434_second {row : SampleRow 6} (h : row ∈ w150D6Samples0434) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0434.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0434, List.all_append, Bool.and_self,
      w150D6Samples0434Chunk01_second, w150D6Samples0434Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0434_third {row : SampleRow 6} (h : row ∈ w150D6Samples0434) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0434.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0434, List.all_append, Bool.and_self,
      w150D6Samples0434Chunk01_third, w150D6Samples0434Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0434_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0434) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0434.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0434, List.all_append, Bool.and_self,
      w150D6Samples0434Chunk01_fourth, w150D6Samples0434Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0434_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0434) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0434.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0434, List.all_append, Bool.and_self,
      w150D6Samples0434Chunk01_fifth, w150D6Samples0434Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
