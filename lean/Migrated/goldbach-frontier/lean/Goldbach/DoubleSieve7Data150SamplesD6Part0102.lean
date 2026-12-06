import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0435Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6918, 7200, 7341, 8070, 9597, 11274], 14⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 80461630⟩, ⟨125333450, 0⟩, ⟨86042260, 0⟩⟩⟩]

theorem w150D6Samples0435Chunk01_first : w150D6Samples0435Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0435Chunk01_second : w150D6Samples0435Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0435Chunk01_third : w150D6Samples0435Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0435Chunk01_fourth : w150D6Samples0435Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0435Chunk01_fifth : w150D6Samples0435Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0435 : List (SampleRow 6) :=
  w150D6Samples0435Chunk01

theorem w150D6Samples0435_first {row : SampleRow 6} (h : row ∈ w150D6Samples0435) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0435.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0435, List.all_append, Bool.and_self,
      w150D6Samples0435Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0435_second {row : SampleRow 6} (h : row ∈ w150D6Samples0435) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0435.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0435, List.all_append, Bool.and_self,
      w150D6Samples0435Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0435_third {row : SampleRow 6} (h : row ∈ w150D6Samples0435) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0435.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0435, List.all_append, Bool.and_self,
      w150D6Samples0435Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0435_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0435) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0435.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0435, List.all_append, Bool.and_self,
      w150D6Samples0435Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0435_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0435) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0435.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0435, List.all_append, Bool.and_self,
      w150D6Samples0435Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0436Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6525, 6901, 7089, 7163, 8846, 10276], 13⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 70307784⟩, ⟨105333450, 0⟩, ⟨77748672, 0⟩⟩⟩]

theorem w150D6Samples0436Chunk01_first : w150D6Samples0436Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0436Chunk01_second : w150D6Samples0436Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0436Chunk01_third : w150D6Samples0436Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0436Chunk01_fourth : w150D6Samples0436Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0436Chunk01_fifth : w150D6Samples0436Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0436Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2787, 3025, 3127, 3178, 4682, 4801], 6⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 94948808⟩, ⟨162000118, 0⟩, ⟨96371742, 0⟩⟩⟩]

theorem w150D6Samples0436Chunk02_first : w150D6Samples0436Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0436Chunk02_second : w150D6Samples0436Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0436Chunk02_third : w150D6Samples0436Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0436Chunk02_fourth : w150D6Samples0436Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0436Chunk02_fifth : w150D6Samples0436Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0436 : List (SampleRow 6) :=
  w150D6Samples0436Chunk01 ++ w150D6Samples0436Chunk02

theorem w150D6Samples0436_first {row : SampleRow 6} (h : row ∈ w150D6Samples0436) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0436.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0436, List.all_append, Bool.and_self,
      w150D6Samples0436Chunk01_first, w150D6Samples0436Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0436_second {row : SampleRow 6} (h : row ∈ w150D6Samples0436) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0436.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0436, List.all_append, Bool.and_self,
      w150D6Samples0436Chunk01_second, w150D6Samples0436Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0436_third {row : SampleRow 6} (h : row ∈ w150D6Samples0436) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0436.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0436, List.all_append, Bool.and_self,
      w150D6Samples0436Chunk01_third, w150D6Samples0436Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0436_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0436) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0436.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0436, List.all_append, Bool.and_self,
      w150D6Samples0436Chunk01_fourth, w150D6Samples0436Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0436_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0436) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0436.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0436, List.all_append, Bool.and_self,
      w150D6Samples0436Chunk01_fifth, w150D6Samples0436Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0437Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3243, 3413, 3515, 3872, 5366, 5791], 7⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 91487270⟩, ⟨168444562, 0⟩, ⟨92910204, 0⟩⟩⟩]

theorem w150D6Samples0437Chunk01_first : w150D6Samples0437Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk01_second : w150D6Samples0437Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk01_third : w150D6Samples0437Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk01_fourth : w150D6Samples0437Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk01_fifth : w150D6Samples0437Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0437Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2787, 2838, 2940, 3501, 4614, 4920], 6⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 94948808⟩, ⟨162000118, 0⟩, ⟨96371742, 0⟩⟩⟩]

theorem w150D6Samples0437Chunk02_first : w150D6Samples0437Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk02_second : w150D6Samples0437Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk02_third : w150D6Samples0437Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk02_fourth : w150D6Samples0437Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk02_fifth : w150D6Samples0437Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0437Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3699, 3818, 4073, 4379, 6050, 6781], 8⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 88025732⟩, ⟨174889006, 0⟩, ⟨89448666, 0⟩⟩⟩]

theorem w150D6Samples0437Chunk03_first : w150D6Samples0437Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk03_second : w150D6Samples0437Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk03_third : w150D6Samples0437Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk03_fourth : w150D6Samples0437Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0437Chunk03_fifth : w150D6Samples0437Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0437 : List (SampleRow 6) :=
  w150D6Samples0437Chunk01 ++ w150D6Samples0437Chunk02 ++ w150D6Samples0437Chunk03

theorem w150D6Samples0437_first {row : SampleRow 6} (h : row ∈ w150D6Samples0437) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0437.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0437, List.all_append, Bool.and_self,
      w150D6Samples0437Chunk01_first, w150D6Samples0437Chunk02_first, w150D6Samples0437Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0437_second {row : SampleRow 6} (h : row ∈ w150D6Samples0437) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0437.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0437, List.all_append, Bool.and_self,
      w150D6Samples0437Chunk01_second, w150D6Samples0437Chunk02_second, w150D6Samples0437Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0437_third {row : SampleRow 6} (h : row ∈ w150D6Samples0437) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0437.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0437, List.all_append, Bool.and_self,
      w150D6Samples0437Chunk01_third, w150D6Samples0437Chunk02_third, w150D6Samples0437Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0437_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0437) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0437.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0437, List.all_append, Bool.and_self,
      w150D6Samples0437Chunk01_fourth, w150D6Samples0437Chunk02_fourth, w150D6Samples0437Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0437_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0437) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0437.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0437, List.all_append, Bool.and_self,
      w150D6Samples0437Chunk01_fifth, w150D6Samples0437Chunk02_fifth, w150D6Samples0437Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
