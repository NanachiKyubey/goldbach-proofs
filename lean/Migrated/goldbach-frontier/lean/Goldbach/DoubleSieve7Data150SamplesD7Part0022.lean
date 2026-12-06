import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0053Chunk01 : List (SampleRow 7) := [
  ⟨⟨![4679, 4730, 4968, 5070, 5189, 5614, 5750], 10⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

theorem w150D7Samples0053Chunk01_first : w150D7Samples0053Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0053Chunk01_second : w150D7Samples0053Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0053Chunk01_third : w150D7Samples0053Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0053Chunk01_fourth : w150D7Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0053Chunk01_fifth : w150D7Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0053Chunk02 : List (SampleRow 7) := [
  ⟨⟨![3699, 3750, 3988, 4090, 4141, 4532, 4600], 8⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

theorem w150D7Samples0053Chunk02_first : w150D7Samples0053Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0053Chunk02_second : w150D7Samples0053Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0053Chunk02_third : w150D7Samples0053Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0053Chunk02_fourth : w150D7Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0053Chunk02_fifth : w150D7Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0053 : List (SampleRow 7) :=
  w150D7Samples0053Chunk01 ++ w150D7Samples0053Chunk02

theorem w150D7Samples0053_first {row : SampleRow 7} (h : row ∈ w150D7Samples0053) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0053.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0053, List.all_append, Bool.and_self,
      w150D7Samples0053Chunk01_first, w150D7Samples0053Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0053_second {row : SampleRow 7} (h : row ∈ w150D7Samples0053) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0053.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0053, List.all_append, Bool.and_self,
      w150D7Samples0053Chunk01_second, w150D7Samples0053Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0053_third {row : SampleRow 7} (h : row ∈ w150D7Samples0053) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0053.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0053, List.all_append, Bool.and_self,
      w150D7Samples0053Chunk01_third, w150D7Samples0053Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0053_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0053) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0053.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0053, List.all_append, Bool.and_self,
      w150D7Samples0053Chunk01_fourth, w150D7Samples0053Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0053_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0053) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0053.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0053, List.all_append, Bool.and_self,
      w150D7Samples0053Chunk01_fifth, w150D7Samples0053Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0054Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10998, 11253, 11321, 11525, 11831, 12596, 13276], 23⟩, ⟨⟨0, 392000322⟩, ⟨0, 576000000⟩, ⟨0, 231897692⟩, ⟨780000320, 0⟩, ⟨303054904, 0⟩⟩⟩]

theorem w150D7Samples0054Chunk01_first : w150D7Samples0054Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0054Chunk01_second : w150D7Samples0054Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0054Chunk01_third : w150D7Samples0054Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0054Chunk01_fourth : w150D7Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0054Chunk01_fifth : w150D7Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0054Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8970, 9225, 9293, 9599, 9905, 10466, 10942], 19⟩, ⟨⟨0, 367154168⟩, ⟨0, 528000000⟩, ⟨0, 204923332⟩, ⟨766666986, 0⟩, ⟨280261316, 0⟩⟩⟩]

theorem w150D7Samples0054Chunk02_first : w150D7Samples0054Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0054Chunk02_second : w150D7Samples0054Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0054Chunk02_third : w150D7Samples0054Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0054Chunk02_fourth : w150D7Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0054Chunk02_fifth : w150D7Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0054 : List (SampleRow 7) :=
  w150D7Samples0054Chunk01 ++ w150D7Samples0054Chunk02

theorem w150D7Samples0054_first {row : SampleRow 7} (h : row ∈ w150D7Samples0054) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0054.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0054, List.all_append, Bool.and_self,
      w150D7Samples0054Chunk01_first, w150D7Samples0054Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0054_second {row : SampleRow 7} (h : row ∈ w150D7Samples0054) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0054.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0054, List.all_append, Bool.and_self,
      w150D7Samples0054Chunk01_second, w150D7Samples0054Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0054_third {row : SampleRow 7} (h : row ∈ w150D7Samples0054) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0054.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0054, List.all_append, Bool.and_self,
      w150D7Samples0054Chunk01_third, w150D7Samples0054Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0054_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0054) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0054.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0054, List.all_append, Bool.and_self,
      w150D7Samples0054Chunk01_fourth, w150D7Samples0054Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0054_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0054) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0054.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0054, List.all_append, Bool.and_self,
      w150D7Samples0054Chunk01_fifth, w150D7Samples0054Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
