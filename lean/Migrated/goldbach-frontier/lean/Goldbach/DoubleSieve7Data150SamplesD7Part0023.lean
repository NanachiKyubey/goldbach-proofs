import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0055Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6030, 6285, 6404, 6506, 6863, 7220, 7492], 13⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

theorem w150D7Samples0055Chunk01_first : w150D7Samples0055Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0055Chunk01_second : w150D7Samples0055Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0055Chunk01_third : w150D7Samples0055Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0055Chunk01_fourth : w150D7Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0055Chunk01_fifth : w150D7Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0055Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10964, 11219, 11355, 11559, 11831, 12562, 13310], 23⟩, ⟨⟨0, 367154168⟩, ⟨0, 528000000⟩, ⟨0, 204923332⟩, ⟨766666986, 0⟩, ⟨280261316, 0⟩⟩⟩]

theorem w150D7Samples0055Chunk02_first : w150D7Samples0055Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0055Chunk02_second : w150D7Samples0055Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0055Chunk02_third : w150D7Samples0055Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0055Chunk02_fourth : w150D7Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0055Chunk02_fifth : w150D7Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0055 : List (SampleRow 7) :=
  w150D7Samples0055Chunk01 ++ w150D7Samples0055Chunk02

theorem w150D7Samples0055_first {row : SampleRow 7} (h : row ∈ w150D7Samples0055) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0055.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0055, List.all_append, Bool.and_self,
      w150D7Samples0055Chunk01_first, w150D7Samples0055Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0055_second {row : SampleRow 7} (h : row ∈ w150D7Samples0055) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0055.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0055, List.all_append, Bool.and_self,
      w150D7Samples0055Chunk01_second, w150D7Samples0055Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0055_third {row : SampleRow 7} (h : row ∈ w150D7Samples0055) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0055.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0055, List.all_append, Bool.and_self,
      w150D7Samples0055Chunk01_third, w150D7Samples0055Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0055_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0055) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0055.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0055, List.all_append, Bool.and_self,
      w150D7Samples0055Chunk01_fourth, w150D7Samples0055Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0055_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0055) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0055.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0055, List.all_append, Bool.and_self,
      w150D7Samples0055Chunk01_fifth, w150D7Samples0055Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0056Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8936, 9191, 9327, 9633, 9905, 10432, 10976], 19⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

theorem w150D7Samples0056Chunk01_first : w150D7Samples0056Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0056Chunk01_second : w150D7Samples0056Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0056Chunk01_third : w150D7Samples0056Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0056Chunk01_fourth : w150D7Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0056Chunk01_fifth : w150D7Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0056Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5996, 6251, 6438, 6540, 6863, 7186, 7526], 13⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

theorem w150D7Samples0056Chunk02_first : w150D7Samples0056Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0056Chunk02_second : w150D7Samples0056Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0056Chunk02_third : w150D7Samples0056Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0056Chunk02_fourth : w150D7Samples0056Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0056Chunk02_fifth : w150D7Samples0056Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0056 : List (SampleRow 7) :=
  w150D7Samples0056Chunk01 ++ w150D7Samples0056Chunk02

theorem w150D7Samples0056_first {row : SampleRow 7} (h : row ∈ w150D7Samples0056) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0056.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0056, List.all_append, Bool.and_self,
      w150D7Samples0056Chunk01_first, w150D7Samples0056Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0056_second {row : SampleRow 7} (h : row ∈ w150D7Samples0056) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0056.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0056, List.all_append, Bool.and_self,
      w150D7Samples0056Chunk01_second, w150D7Samples0056Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0056_third {row : SampleRow 7} (h : row ∈ w150D7Samples0056) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0056.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0056, List.all_append, Bool.and_self,
      w150D7Samples0056Chunk01_third, w150D7Samples0056Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0056_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0056) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0056.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0056, List.all_append, Bool.and_self,
      w150D7Samples0056Chunk01_fourth, w150D7Samples0056Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0056_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0056) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0056.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0056, List.all_append, Bool.and_self,
      w150D7Samples0056Chunk01_fifth, w150D7Samples0056Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
