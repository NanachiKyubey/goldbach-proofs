import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0084Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3566, 3872, 4399, 6503, 6860], 7⟩, ⟨⟨13538438, 0⟩, ⟨0, 0⟩, ⟨0, 4461564⟩, ⟨7333368, 0⟩, ⟨26423062, 0⟩⟩⟩,
  ⟨⟨![3464, 3770, 4501, 6605, 6860], 7⟩, ⟨⟨8923054, 0⟩, ⟨0, 0⟩, ⟨5076898, 0⟩, ⟨7333368, 0⟩, ⟨16871780, 0⟩⟩⟩,
  ⟨⟨![2722, 2926, 3028, 4611, 4713], 5⟩, ⟨⟨15538438, 0⟩, ⟨0, 0⟩, ⟨0, 16307718⟩, ⟨2666702, 0⟩, ⟨37576908, 0⟩⟩⟩]

theorem w150D5Samples0084Chunk01_first : w150D5Samples0084Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0084Chunk01_second : w150D5Samples0084Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0084Chunk01_third : w150D5Samples0084Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0084Chunk01_fourth : w150D5Samples0084Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0084Chunk01_fifth : w150D5Samples0084Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0084Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2569, 2671, 2722, 4934, 5104], 5⟩, ⟨⟨23384590, 0⟩, ⟨0, 0⟩, ⟨0, 9384642⟩, ⟨16666700, 0⟩, ⟨32769216, 0⟩⟩⟩,
  ⟨⟨![2518, 2620, 2671, 5036, 5155], 5⟩, ⟨⟨18307666, 0⟩, ⟨0, 0⟩, ⟨0, 10000028⟩, ⟨26000034, 0⟩, ⟨32742292, 0⟩⟩⟩,
  ⟨⟨![3008, 3110, 3467, 5795, 6220], 6⟩, ⟨⟨18769206, 0⟩, ⟨0, 0⟩, ⟨153820, 0⟩, ⟨16666700, 0⟩, ⟨23217934, 0⟩⟩⟩]

theorem w150D5Samples0084Chunk02_first : w150D5Samples0084Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0084Chunk02_second : w150D5Samples0084Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0084Chunk02_third : w150D5Samples0084Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0084Chunk02_fourth : w150D5Samples0084Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0084Chunk02_fifth : w150D5Samples0084Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0084 : List (SampleRow 5) :=
  w150D5Samples0084Chunk01 ++ w150D5Samples0084Chunk02

theorem w150D5Samples0084_first {row : SampleRow 5} (h : row ∈ w150D5Samples0084) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0084.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0084, List.all_append, Bool.and_self,
      w150D5Samples0084Chunk01_first, w150D5Samples0084Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0084_second {row : SampleRow 5} (h : row ∈ w150D5Samples0084) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0084.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0084, List.all_append, Bool.and_self,
      w150D5Samples0084Chunk01_second, w150D5Samples0084Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0084_third {row : SampleRow 5} (h : row ∈ w150D5Samples0084) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0084.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0084, List.all_append, Bool.and_self,
      w150D5Samples0084Chunk01_third, w150D5Samples0084Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0084_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0084) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0084.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0084, List.all_append, Bool.and_self,
      w150D5Samples0084Chunk01_fourth, w150D5Samples0084Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0084_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0084) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0084.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0084, List.all_append, Bool.and_self,
      w150D5Samples0084Chunk01_fifth, w150D5Samples0084Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0085Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2906, 3008, 3365, 5948, 6373], 6⟩, ⟨⟨13692282, 0⟩, ⟨0, 0⟩, ⟨0, 461566⟩, ⟨26000034, 0⟩, ⟨23191010, 0⟩⟩⟩,
  ⟨⟨![2382, 2484, 3045, 4917, 5172], 5⟩, ⟨⟨14153822, 0⟩, ⟨0, 0⟩, ⟨9692282, 0⟩, ⟨16666700, 0⟩, ⟨13666652, 0⟩⟩⟩,
  ⟨⟨![2331, 2433, 2994, 4968, 5274], 5⟩, ⟨⟨9076898, 0⟩, ⟨0, 0⟩, ⟨9076896, 0⟩, ⟨26000034, 0⟩, ⟨13639728, 0⟩⟩⟩]

theorem w150D5Samples0085Chunk01_first : w150D5Samples0085Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk01_second : w150D5Samples0085Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk01_third : w150D5Samples0085Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk01_fourth : w150D5Samples0085Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk01_fifth : w150D5Samples0085Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0085Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2450, 2654, 2858, 4730, 5308], 5⟩, ⟨⟨14153822, 0⟩, ⟨0, 0⟩, ⟨9692282, 0⟩, ⟨16666700, 0⟩, ⟨13666652, 0⟩⟩⟩,
  ⟨⟨![3311, 3566, 3872, 6860, 7591], 7⟩, ⟨⟨9076898, 0⟩, ⟨0, 0⟩, ⟨9076896, 0⟩, ⟨26000034, 0⟩, ⟨13639728, 0⟩⟩⟩,
  ⟨⟨![2433, 2637, 3045, 4713, 5172], 5⟩, ⟨⟨16153822, 0⟩, ⟨0, 0⟩, ⟨0, 2153872⟩, ⟨12000034, 0⟩, ⟨24820498, 0⟩⟩⟩]

theorem w150D5Samples0085Chunk02_first : w150D5Samples0085Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk02_second : w150D5Samples0085Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk02_third : w150D5Samples0085Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk02_fourth : w150D5Samples0085Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk02_fifth : w150D5Samples0085Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0085Chunk03 : List (SampleRow 5) := [
  ⟨⟨![2331, 2535, 3147, 4815, 5172], 5⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩]

theorem w150D5Samples0085Chunk03_first : w150D5Samples0085Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk03_second : w150D5Samples0085Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk03_third : w150D5Samples0085Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk03_fourth : w150D5Samples0085Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0085Chunk03_fifth : w150D5Samples0085Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0085 : List (SampleRow 5) :=
  w150D5Samples0085Chunk01 ++ w150D5Samples0085Chunk02 ++ w150D5Samples0085Chunk03

theorem w150D5Samples0085_first {row : SampleRow 5} (h : row ∈ w150D5Samples0085) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0085.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0085, List.all_append, Bool.and_self,
      w150D5Samples0085Chunk01_first, w150D5Samples0085Chunk02_first, w150D5Samples0085Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0085_second {row : SampleRow 5} (h : row ∈ w150D5Samples0085) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0085.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0085, List.all_append, Bool.and_self,
      w150D5Samples0085Chunk01_second, w150D5Samples0085Chunk02_second, w150D5Samples0085Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0085_third {row : SampleRow 5} (h : row ∈ w150D5Samples0085) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0085.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0085, List.all_append, Bool.and_self,
      w150D5Samples0085Chunk01_third, w150D5Samples0085Chunk02_third, w150D5Samples0085Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0085_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0085) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0085.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0085, List.all_append, Bool.and_self,
      w150D5Samples0085Chunk01_fourth, w150D5Samples0085Chunk02_fourth, w150D5Samples0085Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0085_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0085) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0085.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0085, List.all_append, Bool.and_self,
      w150D5Samples0085Chunk01_fifth, w150D5Samples0085Chunk02_fifth, w150D5Samples0085Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
