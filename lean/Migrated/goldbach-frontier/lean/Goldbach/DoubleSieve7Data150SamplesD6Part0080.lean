import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0349Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11292, 11340, 13338, 13386, 14820, 15024], 22⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 91153934⟩, ⟨33777904, 0⟩, ⟨100745656, 0⟩⟩⟩]

theorem w150D6Samples0349Chunk01_first : w150D6Samples0349Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0349Chunk01_second : w150D6Samples0349Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0349Chunk01_third : w150D6Samples0349Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0349Chunk01_fourth : w150D6Samples0349Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0349Chunk01_fifth : w150D6Samples0349Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0349 : List (SampleRow 6) :=
  w150D6Samples0349Chunk01

theorem w150D6Samples0349_first {row : SampleRow 6} (h : row ∈ w150D6Samples0349) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0349.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0349, List.all_append, Bool.and_self,
      w150D6Samples0349Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0349_second {row : SampleRow 6} (h : row ∈ w150D6Samples0349) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0349.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0349, List.all_append, Bool.and_self,
      w150D6Samples0349Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0349_third {row : SampleRow 6} (h : row ∈ w150D6Samples0349) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0349.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0349, List.all_append, Bool.and_self,
      w150D6Samples0349Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0349_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0349) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0349.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0349, List.all_append, Bool.and_self,
      w150D6Samples0349Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0349_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0349) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0349.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0349, List.all_append, Bool.and_self,
      w150D6Samples0349Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0350Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5560, 5580, 5610, 5630, 6740, 6880], 10⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 90307780⟩, ⟨27333460, 0⟩, ⟨98450356, 0⟩⟩⟩]

theorem w150D6Samples0350Chunk01_first : w150D6Samples0350Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0350Chunk01_second : w150D6Samples0350Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0350Chunk01_third : w150D6Samples0350Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0350Chunk01_fourth : w150D6Samples0350Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0350Chunk01_fifth : w150D6Samples0350Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0350Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5546, 5630, 5646, 5662, 6740, 6776], 10⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 95461626⟩, ⟨30000126, 0⟩, ⟨108336684, 0⟩⟩⟩]

theorem w150D6Samples0350Chunk02_first : w150D6Samples0350Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0350Chunk02_second : w150D6Samples0350Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0350Chunk02_third : w150D6Samples0350Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0350Chunk02_fourth : w150D6Samples0350Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0350Chunk02_fifth : w150D6Samples0350Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0350 : List (SampleRow 6) :=
  w150D6Samples0350Chunk01 ++ w150D6Samples0350Chunk02

theorem w150D6Samples0350_first {row : SampleRow 6} (h : row ∈ w150D6Samples0350) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0350.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0350, List.all_append, Bool.and_self,
      w150D6Samples0350Chunk01_first, w150D6Samples0350Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0350_second {row : SampleRow 6} (h : row ∈ w150D6Samples0350) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0350.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0350, List.all_append, Bool.and_self,
      w150D6Samples0350Chunk01_second, w150D6Samples0350Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0350_third {row : SampleRow 6} (h : row ∈ w150D6Samples0350) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0350.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0350, List.all_append, Bool.and_self,
      w150D6Samples0350Chunk01_third, w150D6Samples0350Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0350_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0350) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0350.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0350, List.all_append, Bool.and_self,
      w150D6Samples0350Chunk01_fourth, w150D6Samples0350Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0350_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0350) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0350.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0350, List.all_append, Bool.and_self,
      w150D6Samples0350Chunk01_fifth, w150D6Samples0350Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0351Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7238, 7294, 7318, 7374, 8756, 8820], 13⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 94615472⟩, ⟨23555682, 0⟩, ⟨106041384, 0⟩⟩⟩]

theorem w150D6Samples0351Chunk01_first : w150D6Samples0351Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0351Chunk01_second : w150D6Samples0351Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0351Chunk01_third : w150D6Samples0351Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0351Chunk01_fourth : w150D6Samples0351Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0351Chunk01_fifth : w150D6Samples0351Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0351 : List (SampleRow 6) :=
  w150D6Samples0351Chunk01

theorem w150D6Samples0351_first {row : SampleRow 6} (h : row ∈ w150D6Samples0351) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0351.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0351, List.all_append, Bool.and_self,
      w150D6Samples0351Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0351_second {row : SampleRow 6} (h : row ∈ w150D6Samples0351) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0351.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0351, List.all_append, Bool.and_self,
      w150D6Samples0351Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0351_third {row : SampleRow 6} (h : row ∈ w150D6Samples0351) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0351.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0351, List.all_append, Bool.and_self,
      w150D6Samples0351Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0351_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0351) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0351.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0351, List.all_append, Bool.and_self,
      w150D6Samples0351Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0351_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0351) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0351.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0351, List.all_append, Bool.and_self,
      w150D6Samples0351Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0352Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5580, 5596, 5612, 5696, 6740, 6776], 10⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 95461626⟩, ⟨30000126, 0⟩, ⟨108336684, 0⟩⟩⟩]

theorem w150D6Samples0352Chunk01_first : w150D6Samples0352Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0352Chunk01_second : w150D6Samples0352Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0352Chunk01_third : w150D6Samples0352Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0352Chunk01_fourth : w150D6Samples0352Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0352Chunk01_fifth : w150D6Samples0352Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0352 : List (SampleRow 6) :=
  w150D6Samples0352Chunk01

theorem w150D6Samples0352_first {row : SampleRow 6} (h : row ∈ w150D6Samples0352) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0352.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0352, List.all_append, Bool.and_self,
      w150D6Samples0352Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0352_second {row : SampleRow 6} (h : row ∈ w150D6Samples0352) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0352.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0352, List.all_append, Bool.and_self,
      w150D6Samples0352Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0352_third {row : SampleRow 6} (h : row ∈ w150D6Samples0352) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0352.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0352, List.all_append, Bool.and_self,
      w150D6Samples0352Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0352_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0352) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0352.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0352, List.all_append, Bool.and_self,
      w150D6Samples0352Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0352_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0352) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0352.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0352, List.all_append, Bool.and_self,
      w150D6Samples0352Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0353Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7814, 7842, 7888, 7916, 9428, 9512], 14⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 93769318⟩, ⟨17111238, 0⟩, ⟨103746084, 0⟩⟩⟩]

theorem w150D6Samples0353Chunk01_first : w150D6Samples0353Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0353Chunk01_second : w150D6Samples0353Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0353Chunk01_third : w150D6Samples0353Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0353Chunk01_fourth : w150D6Samples0353Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0353Chunk01_fifth : w150D6Samples0353Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0353 : List (SampleRow 6) :=
  w150D6Samples0353Chunk01

theorem w150D6Samples0353_first {row : SampleRow 6} (h : row ∈ w150D6Samples0353) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0353.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0353, List.all_append, Bool.and_self,
      w150D6Samples0353Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0353_second {row : SampleRow 6} (h : row ∈ w150D6Samples0353) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0353.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0353, List.all_append, Bool.and_self,
      w150D6Samples0353Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0353_third {row : SampleRow 6} (h : row ∈ w150D6Samples0353) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0353.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0353, List.all_append, Bool.and_self,
      w150D6Samples0353Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0353_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0353) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0353.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0353, List.all_append, Bool.and_self,
      w150D6Samples0353Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0353_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0353) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0353.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0353, List.all_append, Bool.and_self,
      w150D6Samples0353Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
