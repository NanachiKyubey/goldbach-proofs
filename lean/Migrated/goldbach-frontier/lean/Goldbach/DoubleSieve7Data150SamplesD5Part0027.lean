import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0131Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5961, 6843, 7968, 10848, 11580], 12⟩, ⟨⟨10923058, 0⟩, ⟨0, 0⟩, ⟨0, 7076948⟩, ⟨7333346, 0⟩, ⟨30362386, 0⟩⟩⟩,
  ⟨⟨![5919, 6813, 8016, 10896, 11556], 12⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333346, 0⟩, ⟨17123924, 0⟩⟩⟩]

theorem w150D5Samples0131Chunk01_first : w150D5Samples0131Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0131Chunk01_second : w150D5Samples0131Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0131Chunk01_third : w150D5Samples0131Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0131Chunk01_fourth : w150D5Samples0131Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0131Chunk01_fifth : w150D5Samples0131Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0131 : List (SampleRow 5) :=
  w150D5Samples0131Chunk01

theorem w150D5Samples0131_first {row : SampleRow 5} (h : row ∈ w150D5Samples0131) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0131.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0131, List.all_append, Bool.and_self,
      w150D5Samples0131Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0131_second {row : SampleRow 5} (h : row ∈ w150D5Samples0131) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0131.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0131, List.all_append, Bool.and_self,
      w150D5Samples0131Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0131_third {row : SampleRow 5} (h : row ∈ w150D5Samples0131) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0131.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0131, List.all_append, Bool.and_self,
      w150D5Samples0131Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0131_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0131) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0131.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0131, List.all_append, Bool.and_self,
      w150D5Samples0131Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0131_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0131) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0131.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0131, List.all_append, Bool.and_self,
      w150D5Samples0131Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0132Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3672, 4872, 5304, 7224, 7728], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333346, 0⟩, ⟨21311744, 0⟩⟩⟩,
  ⟨⟨![4086, 4866, 5304, 7224, 7320], 8⟩, ⟨⟨10923058, 0⟩, ⟨0, 0⟩, ⟨0, 7384640⟩, ⟨12, 0⟩, ⟨30950206, 0⟩⟩⟩,
  ⟨⟨![2304, 3288, 3312, 4512, 4584], 5⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2153822, 0⟩, ⟨12, 0⟩, ⟨21899564, 0⟩⟩⟩]

theorem w150D5Samples0132Chunk01_first : w150D5Samples0132Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0132Chunk01_second : w150D5Samples0132Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0132Chunk01_third : w150D5Samples0132Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0132Chunk01_fourth : w150D5Samples0132Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0132Chunk01_fifth : w150D5Samples0132Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0132Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4287, 4581, 5976, 8136, 9420], 9⟩, ⟨⟨10923058, 0⟩, ⟨0, 0⟩, ⟨0, 7076948⟩, ⟨7333346, 0⟩, ⟨30362386, 0⟩⟩⟩]

theorem w150D5Samples0132Chunk02_first : w150D5Samples0132Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0132Chunk02_second : w150D5Samples0132Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0132Chunk02_third : w150D5Samples0132Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0132Chunk02_fourth : w150D5Samples0132Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0132Chunk02_fifth : w150D5Samples0132Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0132 : List (SampleRow 5) :=
  w150D5Samples0132Chunk01 ++ w150D5Samples0132Chunk02

theorem w150D5Samples0132_first {row : SampleRow 5} (h : row ∈ w150D5Samples0132) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0132.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0132, List.all_append, Bool.and_self,
      w150D5Samples0132Chunk01_first, w150D5Samples0132Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0132_second {row : SampleRow 5} (h : row ∈ w150D5Samples0132) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0132.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0132, List.all_append, Bool.and_self,
      w150D5Samples0132Chunk01_second, w150D5Samples0132Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0132_third {row : SampleRow 5} (h : row ∈ w150D5Samples0132) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0132.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0132, List.all_append, Bool.and_self,
      w150D5Samples0132Chunk01_third, w150D5Samples0132Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0132_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0132) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0132.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0132, List.all_append, Bool.and_self,
      w150D5Samples0132Chunk01_fourth, w150D5Samples0132Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0132_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0132) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0132.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0132, List.all_append, Bool.and_self,
      w150D5Samples0132Chunk01_fifth, w150D5Samples0132Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0133Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4251, 4545, 6012, 8172, 9420], 9⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333346, 0⟩, ⟨17123924, 0⟩⟩⟩,
  ⟨⟨![3672, 4092, 5304, 7224, 8508], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333346, 0⟩, ⟨21311744, 0⟩⟩⟩,
  ⟨⟨![2298, 2310, 3312, 4512, 5568], 5⟩, ⟨⟨1692290, 0⟩, ⟨0, 0⟩, ⟨11999976, 0⟩, ⟨7333346, 0⟩, ⟨12261102, 0⟩⟩⟩]

theorem w150D5Samples0133Chunk01_first : w150D5Samples0133Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0133Chunk01_second : w150D5Samples0133Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0133Chunk01_third : w150D5Samples0133Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0133Chunk01_fourth : w150D5Samples0133Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0133Chunk01_fifth : w150D5Samples0133Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0133Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2286, 2298, 3312, 4512, 5592], 5⟩, ⟨⟨730750, 0⟩, ⟨0, 0⟩, ⟨11038436, 0⟩, ⟨7333346, 0⟩, ⟨13107256, 0⟩⟩⟩]

theorem w150D5Samples0133Chunk02_first : w150D5Samples0133Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0133Chunk02_second : w150D5Samples0133Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0133Chunk02_third : w150D5Samples0133Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0133Chunk02_fourth : w150D5Samples0133Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0133Chunk02_fifth : w150D5Samples0133Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0133 : List (SampleRow 5) :=
  w150D5Samples0133Chunk01 ++ w150D5Samples0133Chunk02

theorem w150D5Samples0133_first {row : SampleRow 5} (h : row ∈ w150D5Samples0133) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0133.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0133, List.all_append, Bool.and_self,
      w150D5Samples0133Chunk01_first, w150D5Samples0133Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0133_second {row : SampleRow 5} (h : row ∈ w150D5Samples0133) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0133.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0133, List.all_append, Bool.and_self,
      w150D5Samples0133Chunk01_second, w150D5Samples0133Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0133_third {row : SampleRow 5} (h : row ∈ w150D5Samples0133) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0133.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0133, List.all_append, Bool.and_self,
      w150D5Samples0133Chunk01_third, w150D5Samples0133Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0133_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0133) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0133.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0133, List.all_append, Bool.and_self,
      w150D5Samples0133Chunk01_fourth, w150D5Samples0133Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0133_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0133) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0133.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0133, List.all_append, Bool.and_self,
      w150D5Samples0133Chunk01_fifth, w150D5Samples0133Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0134Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5310, 5898, 7332, 10320, 10740], 11⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333346, 0⟩, ⟨17123924, 0⟩⟩⟩,
  ⟨⟨![3744, 3936, 5328, 7488, 8304], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333346, 0⟩, ⟨17123924, 0⟩⟩⟩,
  ⟨⟨![5571, 5817, 6060, 6072, 8880], 9⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨14666694, 0⟩, ⟨11523902, 0⟩⟩⟩]

theorem w150D5Samples0134Chunk01_first : w150D5Samples0134Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0134Chunk01_second : w150D5Samples0134Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0134Chunk01_third : w150D5Samples0134Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0134Chunk01_fourth : w150D5Samples0134Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0134Chunk01_fifth : w150D5Samples0134Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0134 : List (SampleRow 5) :=
  w150D5Samples0134Chunk01

theorem w150D5Samples0134_first {row : SampleRow 5} (h : row ∈ w150D5Samples0134) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0134.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0134, List.all_append, Bool.and_self,
      w150D5Samples0134Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0134_second {row : SampleRow 5} (h : row ∈ w150D5Samples0134) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0134.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0134, List.all_append, Bool.and_self,
      w150D5Samples0134Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0134_third {row : SampleRow 5} (h : row ∈ w150D5Samples0134) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0134.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0134, List.all_append, Bool.and_self,
      w150D5Samples0134Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0134_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0134) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0134.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0134, List.all_append, Bool.and_self,
      w150D5Samples0134Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0134_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0134) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0134.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0134, List.all_append, Bool.and_self,
      w150D5Samples0134Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
