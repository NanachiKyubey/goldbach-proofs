import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0384Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3566, 3600, 3651, 3702, 5213, 5468], 7⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 124769312⟩, ⟨164000134, 0⟩, ⟨124769180, 0⟩⟩⟩]

theorem w150D6Samples0384Chunk01_first : w150D6Samples0384Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk01_second : w150D6Samples0384Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk01_third : w150D6Samples0384Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk01_fourth : w150D6Samples0384Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk01_fifth : w150D6Samples0384Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0384Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3532, 3634, 3736, 3787, 5043, 5468], 7⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 104461620⟩, ⟨134666798, 0⟩, ⟨104630720, 0⟩⟩⟩]

theorem w150D6Samples0384Chunk02_first : w150D6Samples0384Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk02_second : w150D6Samples0384Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk02_third : w150D6Samples0384Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk02_fourth : w150D6Samples0384Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk02_fifth : w150D6Samples0384Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0384Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4883, 5359, 5410, 5682, 7282, 7384], 10⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨120000130, 0⟩, ⟨94561490, 0⟩⟩⟩]

theorem w150D6Samples0384Chunk03_first : w150D6Samples0384Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk03_second : w150D6Samples0384Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk03_third : w150D6Samples0384Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk03_fourth : w150D6Samples0384Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0384Chunk03_fifth : w150D6Samples0384Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0384 : List (SampleRow 6) :=
  w150D6Samples0384Chunk01 ++ w150D6Samples0384Chunk02 ++ w150D6Samples0384Chunk03

theorem w150D6Samples0384_first {row : SampleRow 6} (h : row ∈ w150D6Samples0384) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0384.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0384, List.all_append, Bool.and_self,
      w150D6Samples0384Chunk01_first, w150D6Samples0384Chunk02_first, w150D6Samples0384Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0384_second {row : SampleRow 6} (h : row ∈ w150D6Samples0384) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0384.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0384, List.all_append, Bool.and_self,
      w150D6Samples0384Chunk01_second, w150D6Samples0384Chunk02_second, w150D6Samples0384Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0384_third {row : SampleRow 6} (h : row ∈ w150D6Samples0384) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0384.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0384, List.all_append, Bool.and_self,
      w150D6Samples0384Chunk01_third, w150D6Samples0384Chunk02_third, w150D6Samples0384Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0384_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0384) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0384.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0384, List.all_append, Bool.and_self,
      w150D6Samples0384Chunk01_fourth, w150D6Samples0384Chunk02_fourth, w150D6Samples0384Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0384_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0384) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0384.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0384, List.all_append, Bool.and_self,
      w150D6Samples0384Chunk01_fifth, w150D6Samples0384Chunk02_fifth, w150D6Samples0384Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0385Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6911, 7336, 7421, 8084, 10103, 10545], 14⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨120000130, 0⟩, ⟨94561490, 0⟩⟩⟩]

theorem w150D6Samples0385Chunk01_first : w150D6Samples0385Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0385Chunk01_second : w150D6Samples0385Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0385Chunk01_third : w150D6Samples0385Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0385Chunk01_fourth : w150D6Samples0385Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0385Chunk01_fifth : w150D6Samples0385Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0385 : List (SampleRow 6) :=
  w150D6Samples0385Chunk01

theorem w150D6Samples0385_first {row : SampleRow 6} (h : row ∈ w150D6Samples0385) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0385.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0385, List.all_append, Bool.and_self,
      w150D6Samples0385Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0385_second {row : SampleRow 6} (h : row ∈ w150D6Samples0385) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0385.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0385, List.all_append, Bool.and_self,
      w150D6Samples0385Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0385_third {row : SampleRow 6} (h : row ∈ w150D6Samples0385) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0385.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0385, List.all_append, Bool.and_self,
      w150D6Samples0385Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0385_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0385) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0385.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0385, List.all_append, Bool.and_self,
      w150D6Samples0385Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0385_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0385) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0385.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0385, List.all_append, Bool.and_self,
      w150D6Samples0385Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0386Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7435, 7758, 7843, 8778, 10923, 11263], 15⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨120000130, 0⟩, ⟨94561490, 0⟩⟩⟩]

theorem w150D6Samples0386Chunk01_first : w150D6Samples0386Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0386Chunk01_second : w150D6Samples0386Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0386Chunk01_third : w150D6Samples0386Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0386Chunk01_fourth : w150D6Samples0386Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0386Chunk01_fifth : w150D6Samples0386Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0386Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4022, 4124, 4260, 4549, 5676, 6169], 8⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨120000130, 0⟩, ⟨94561490, 0⟩⟩⟩]

theorem w150D6Samples0386Chunk02_first : w150D6Samples0386Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0386Chunk02_second : w150D6Samples0386Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0386Chunk02_third : w150D6Samples0386Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0386Chunk02_fourth : w150D6Samples0386Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0386Chunk02_fifth : w150D6Samples0386Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0386 : List (SampleRow 6) :=
  w150D6Samples0386Chunk01 ++ w150D6Samples0386Chunk02

theorem w150D6Samples0386_first {row : SampleRow 6} (h : row ∈ w150D6Samples0386) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0386.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0386, List.all_append, Bool.and_self,
      w150D6Samples0386Chunk01_first, w150D6Samples0386Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0386_second {row : SampleRow 6} (h : row ∈ w150D6Samples0386) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0386.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0386, List.all_append, Bool.and_self,
      w150D6Samples0386Chunk01_second, w150D6Samples0386Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0386_third {row : SampleRow 6} (h : row ∈ w150D6Samples0386) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0386.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0386, List.all_append, Bool.and_self,
      w150D6Samples0386Chunk01_third, w150D6Samples0386Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0386_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0386) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0386.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0386, List.all_append, Bool.and_self,
      w150D6Samples0386Chunk01_fourth, w150D6Samples0386Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0386_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0386) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0386.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0386, List.all_append, Bool.and_self,
      w150D6Samples0386Chunk01_fifth, w150D6Samples0386Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
