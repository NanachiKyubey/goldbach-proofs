import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0390Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2787, 3059, 3416, 3484, 4376, 4478], 6⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 104461620⟩, ⟨125333466, 0⟩, ⟨106062344, 0⟩⟩⟩]

theorem w150D6Samples0390Chunk01_first : w150D6Samples0390Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk01_second : w150D6Samples0390Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk01_third : w150D6Samples0390Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk01_fourth : w150D6Samples0390Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk01_fifth : w150D6Samples0390Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0390Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3733, 3954, 4447, 4787, 5778, 6101], 8⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 104461620⟩, ⟨125333466, 0⟩, ⟨106062344, 0⟩⟩⟩]

theorem w150D6Samples0390Chunk02_first : w150D6Samples0390Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk02_second : w150D6Samples0390Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk02_third : w150D6Samples0390Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk02_fourth : w150D6Samples0390Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk02_fifth : w150D6Samples0390Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0390Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3733, 3852, 4345, 4889, 5880, 6101], 8⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 104461620⟩, ⟨125333466, 0⟩, ⟨106062344, 0⟩⟩⟩]

theorem w150D6Samples0390Chunk03_first : w150D6Samples0390Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk03_second : w150D6Samples0390Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk03_third : w150D6Samples0390Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk03_fourth : w150D6Samples0390Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0390Chunk03_fifth : w150D6Samples0390Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0390 : List (SampleRow 6) :=
  w150D6Samples0390Chunk01 ++ w150D6Samples0390Chunk02 ++ w150D6Samples0390Chunk03

theorem w150D6Samples0390_first {row : SampleRow 6} (h : row ∈ w150D6Samples0390) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0390.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0390, List.all_append, Bool.and_self,
      w150D6Samples0390Chunk01_first, w150D6Samples0390Chunk02_first, w150D6Samples0390Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0390_second {row : SampleRow 6} (h : row ∈ w150D6Samples0390) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0390.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0390, List.all_append, Bool.and_self,
      w150D6Samples0390Chunk01_second, w150D6Samples0390Chunk02_second, w150D6Samples0390Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0390_third {row : SampleRow 6} (h : row ∈ w150D6Samples0390) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0390.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0390, List.all_append, Bool.and_self,
      w150D6Samples0390Chunk01_third, w150D6Samples0390Chunk02_third, w150D6Samples0390Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0390_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0390) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0390.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0390, List.all_append, Bool.and_self,
      w150D6Samples0390Chunk01_fourth, w150D6Samples0390Chunk02_fourth, w150D6Samples0390Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0390_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0390) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0390.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0390, List.all_append, Bool.and_self,
      w150D6Samples0390Chunk01_fifth, w150D6Samples0390Chunk02_fifth, w150D6Samples0390Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0391Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5655, 5851, 6945, 7209, 8355, 9185], 12⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 104461620⟩, ⟨125333466, 0⟩, ⟨106062344, 0⟩⟩⟩]

theorem w150D6Samples0391Chunk01_first : w150D6Samples0391Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0391Chunk01_second : w150D6Samples0391Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0391Chunk01_third : w150D6Samples0391Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0391Chunk01_fourth : w150D6Samples0391Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0391Chunk01_fifth : w150D6Samples0391Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0391Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4815, 5291, 5546, 5818, 7214, 7316], 10⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨110666798, 0⟩, ⟨95993114, 0⟩⟩⟩]

theorem w150D6Samples0391Chunk02_first : w150D6Samples0391Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0391Chunk02_second : w150D6Samples0391Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0391Chunk02_third : w150D6Samples0391Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0391Chunk02_fourth : w150D6Samples0391Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0391Chunk02_fifth : w150D6Samples0391Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0391 : List (SampleRow 6) :=
  w150D6Samples0391Chunk01 ++ w150D6Samples0391Chunk02

theorem w150D6Samples0391_first {row : SampleRow 6} (h : row ∈ w150D6Samples0391) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0391.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0391, List.all_append, Bool.and_self,
      w150D6Samples0391Chunk01_first, w150D6Samples0391Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0391_second {row : SampleRow 6} (h : row ∈ w150D6Samples0391) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0391.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0391, List.all_append, Bool.and_self,
      w150D6Samples0391Chunk01_second, w150D6Samples0391Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0391_third {row : SampleRow 6} (h : row ∈ w150D6Samples0391) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0391.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0391, List.all_append, Bool.and_self,
      w150D6Samples0391Chunk01_third, w150D6Samples0391Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0391_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0391) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0391.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0391, List.all_append, Bool.and_self,
      w150D6Samples0391Chunk01_fourth, w150D6Samples0391Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0391_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0391) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0391.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0391, List.all_append, Bool.and_self,
      w150D6Samples0391Chunk01_fifth, w150D6Samples0391Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0392Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6792, 7217, 7608, 8322, 9984, 10477], 14⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨110666798, 0⟩, ⟨95993114, 0⟩⟩⟩]

theorem w150D6Samples0392Chunk01_first : w150D6Samples0392Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0392Chunk01_second : w150D6Samples0392Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0392Chunk01_third : w150D6Samples0392Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0392Chunk01_fourth : w150D6Samples0392Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0392Chunk01_fifth : w150D6Samples0392Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0392 : List (SampleRow 6) :=
  w150D6Samples0392Chunk01

theorem w150D6Samples0392_first {row : SampleRow 6} (h : row ∈ w150D6Samples0392) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0392.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0392, List.all_append, Bool.and_self,
      w150D6Samples0392Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0392_second {row : SampleRow 6} (h : row ∈ w150D6Samples0392) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0392.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0392, List.all_append, Bool.and_self,
      w150D6Samples0392Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0392_third {row : SampleRow 6} (h : row ∈ w150D6Samples0392) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0392.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0392, List.all_append, Bool.and_self,
      w150D6Samples0392Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0392_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0392) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0392.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0392, List.all_append, Bool.and_self,
      w150D6Samples0392Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0392_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0392) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0392.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0392, List.all_append, Bool.and_self,
      w150D6Samples0392Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
