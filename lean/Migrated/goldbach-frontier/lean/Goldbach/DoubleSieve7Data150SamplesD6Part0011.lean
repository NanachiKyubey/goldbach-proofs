import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0051Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3231, 3270, 4360, 4438, 4477, 5424], 7⟩, ⟨⟨0, 141846266⟩, ⟨0, 240000000⟩, ⟨0, 88846248⟩, ⟨164444574, 0⟩, ⟨100883692, 0⟩⟩⟩]

theorem w150D6Samples0051Chunk01_first : w150D6Samples0051Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk01_second : w150D6Samples0051Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk01_third : w150D6Samples0051Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk01_fourth : w150D6Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk01_fifth : w150D6Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0051Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3257, 3296, 4334, 4412, 4477, 5424], 7⟩, ⟨⟨0, 141384726⟩, ⟨0, 240000000⟩, ⟨0, 78692402⟩, ⟨152444574, 0⟩, ⟨88872154, 0⟩⟩⟩]

theorem w150D6Samples0051Chunk02_first : w150D6Samples0051Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk02_second : w150D6Samples0051Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk02_third : w150D6Samples0051Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk02_fourth : w150D6Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk02_fifth : w150D6Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0051Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3296, 3335, 4295, 4412, 4438, 5424], 7⟩, ⟨⟨0, 140923186⟩, ⟨0, 240000000⟩, ⟨0, 68538556⟩, ⟨140444574, 0⟩, ⟨76860616, 0⟩⟩⟩]

theorem w150D6Samples0051Chunk03_first : w150D6Samples0051Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk03_second : w150D6Samples0051Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk03_third : w150D6Samples0051Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk03_fourth : w150D6Samples0051Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0051Chunk03_fifth : w150D6Samples0051Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0051 : List (SampleRow 6) :=
  w150D6Samples0051Chunk01 ++ w150D6Samples0051Chunk02 ++ w150D6Samples0051Chunk03

theorem w150D6Samples0051_first {row : SampleRow 6} (h : row ∈ w150D6Samples0051) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0051.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0051, List.all_append, Bool.and_self,
      w150D6Samples0051Chunk01_first, w150D6Samples0051Chunk02_first, w150D6Samples0051Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0051_second {row : SampleRow 6} (h : row ∈ w150D6Samples0051) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0051.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0051, List.all_append, Bool.and_self,
      w150D6Samples0051Chunk01_second, w150D6Samples0051Chunk02_second, w150D6Samples0051Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0051_third {row : SampleRow 6} (h : row ∈ w150D6Samples0051) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0051.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0051, List.all_append, Bool.and_self,
      w150D6Samples0051Chunk01_third, w150D6Samples0051Chunk02_third, w150D6Samples0051Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0051_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0051) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0051.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0051, List.all_append, Bool.and_self,
      w150D6Samples0051Chunk01_fourth, w150D6Samples0051Chunk02_fourth, w150D6Samples0051Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0051_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0051) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0051.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0051, List.all_append, Bool.and_self,
      w150D6Samples0051Chunk01_fifth, w150D6Samples0051Chunk02_fifth, w150D6Samples0051Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0052Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5882, 5939, 7286, 7352, 7405, 9336], 12⟩, ⟨⟨0, 140461646⟩, ⟨0, 240000000⟩, ⟨0, 58384710⟩, ⟨128444574, 0⟩, ⟨64849078, 0⟩⟩⟩]

theorem w150D6Samples0052Chunk01_first : w150D6Samples0052Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk01_second : w150D6Samples0052Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk01_third : w150D6Samples0052Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk01_fourth : w150D6Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk01_fifth : w150D6Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0052Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3576, 3594, 4155, 4182, 4209, 5484], 7⟩, ⟨⟨0, 140461646⟩, ⟨0, 240000000⟩, ⟨0, 56923172⟩, ⟨124666796, 0⟩, ⟨61784120, 0⟩⟩⟩]

theorem w150D6Samples0052Chunk02_first : w150D6Samples0052Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk02_second : w150D6Samples0052Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk02_third : w150D6Samples0052Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk02_fourth : w150D6Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk02_fifth : w150D6Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0052Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2762, 2879, 3674, 3752, 3895, 4638], 6⟩, ⟨⟨0, 149230878⟩, ⟨0, 240000000⟩, ⟨0, 83307786⟩, ⟨138444576, 0⟩, ⟨92793094, 0⟩⟩⟩]

theorem w150D6Samples0052Chunk03_first : w150D6Samples0052Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk03_second : w150D6Samples0052Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk03_third : w150D6Samples0052Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk03_fourth : w150D6Samples0052Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0052Chunk03_fifth : w150D6Samples0052Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0052 : List (SampleRow 6) :=
  w150D6Samples0052Chunk01 ++ w150D6Samples0052Chunk02 ++ w150D6Samples0052Chunk03

theorem w150D6Samples0052_first {row : SampleRow 6} (h : row ∈ w150D6Samples0052) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0052.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0052, List.all_append, Bool.and_self,
      w150D6Samples0052Chunk01_first, w150D6Samples0052Chunk02_first, w150D6Samples0052Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0052_second {row : SampleRow 6} (h : row ∈ w150D6Samples0052) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0052.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0052, List.all_append, Bool.and_self,
      w150D6Samples0052Chunk01_second, w150D6Samples0052Chunk02_second, w150D6Samples0052Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0052_third {row : SampleRow 6} (h : row ∈ w150D6Samples0052) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0052.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0052, List.all_append, Bool.and_self,
      w150D6Samples0052Chunk01_third, w150D6Samples0052Chunk02_third, w150D6Samples0052Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0052_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0052) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0052.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0052, List.all_append, Bool.and_self,
      w150D6Samples0052Chunk01_fourth, w150D6Samples0052Chunk02_fourth, w150D6Samples0052Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0052_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0052) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0052.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0052, List.all_append, Bool.and_self,
      w150D6Samples0052Chunk01_fifth, w150D6Samples0052Chunk02_fifth, w150D6Samples0052Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
