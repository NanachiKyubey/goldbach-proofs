import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0063Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11825, 12029, 12267, 12624, 13151, 13627, 14477], 25⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

theorem w150D7Samples0063Chunk01_first : w150D7Samples0063Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0063Chunk01_second : w150D7Samples0063Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0063Chunk01_third : w150D7Samples0063Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0063Chunk01_fourth : w150D7Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0063Chunk01_fifth : w150D7Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0063 : List (SampleRow 7) :=
  w150D7Samples0063Chunk01

theorem w150D7Samples0063_first {row : SampleRow 7} (h : row ∈ w150D7Samples0063) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0063.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0063, List.all_append, Bool.and_self,
      w150D7Samples0063Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0063_second {row : SampleRow 7} (h : row ∈ w150D7Samples0063) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0063.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0063, List.all_append, Bool.and_self,
      w150D7Samples0063Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0063_third {row : SampleRow 7} (h : row ∈ w150D7Samples0063) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0063.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0063, List.all_append, Bool.and_self,
      w150D7Samples0063Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0063_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0063) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0063.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0063, List.all_append, Bool.and_self,
      w150D7Samples0063Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0063_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0063) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0063.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0063, List.all_append, Bool.and_self,
      w150D7Samples0063Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0064Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7922, 8126, 8415, 8517, 9044, 9316, 9860], 17⟩, ⟨⟨0, 292615706⟩, ⟨0, 384000000⟩, ⟨0, 124000252⟩, ⟨726666984, 0⟩, ⟨211880552, 0⟩⟩⟩]

theorem w150D7Samples0064Chunk01_first : w150D7Samples0064Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0064Chunk01_second : w150D7Samples0064Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0064Chunk01_third : w150D7Samples0064Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0064Chunk01_fourth : w150D7Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0064Chunk01_fifth : w150D7Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0064Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7990, 8228, 8279, 8381, 9146, 9384, 9792], 17⟩, ⟨⟨0, 292615706⟩, ⟨0, 384000000⟩, ⟨0, 124000252⟩, ⟨726666984, 0⟩, ⟨211880552, 0⟩⟩⟩]

theorem w150D7Samples0064Chunk02_first : w150D7Samples0064Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0064Chunk02_second : w150D7Samples0064Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0064Chunk02_third : w150D7Samples0064Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0064Chunk02_fourth : w150D7Samples0064Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0064Chunk02_fifth : w150D7Samples0064Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0064 : List (SampleRow 7) :=
  w150D7Samples0064Chunk01 ++ w150D7Samples0064Chunk02

theorem w150D7Samples0064_first {row : SampleRow 7} (h : row ∈ w150D7Samples0064) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0064.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0064, List.all_append, Bool.and_self,
      w150D7Samples0064Chunk01_first, w150D7Samples0064Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0064_second {row : SampleRow 7} (h : row ∈ w150D7Samples0064) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0064.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0064, List.all_append, Bool.and_self,
      w150D7Samples0064Chunk01_second, w150D7Samples0064Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0064_third {row : SampleRow 7} (h : row ∈ w150D7Samples0064) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0064.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0064, List.all_append, Bool.and_self,
      w150D7Samples0064Chunk01_third, w150D7Samples0064Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0064_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0064) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0064.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0064, List.all_append, Bool.and_self,
      w150D7Samples0064Chunk01_fourth, w150D7Samples0064Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0064_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0064) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0064.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0064, List.all_append, Bool.and_self,
      w150D7Samples0064Chunk01_fifth, w150D7Samples0064Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0065Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10981, 11219, 11287, 11576, 11865, 12477, 13395], 23⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

theorem w150D7Samples0065Chunk01_first : w150D7Samples0065Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0065Chunk01_second : w150D7Samples0065Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0065Chunk01_third : w150D7Samples0065Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0065Chunk01_fourth : w150D7Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0065Chunk01_fifth : w150D7Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0065 : List (SampleRow 7) :=
  w150D7Samples0065Chunk01

theorem w150D7Samples0065_first {row : SampleRow 7} (h : row ∈ w150D7Samples0065) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0065.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0065, List.all_append, Bool.and_self,
      w150D7Samples0065Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0065_second {row : SampleRow 7} (h : row ∈ w150D7Samples0065) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0065.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0065, List.all_append, Bool.and_self,
      w150D7Samples0065Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0065_third {row : SampleRow 7} (h : row ∈ w150D7Samples0065) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0065.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0065, List.all_append, Bool.and_self,
      w150D7Samples0065Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0065_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0065) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0065.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0065, List.all_append, Bool.and_self,
      w150D7Samples0065Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0065_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0065) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0065.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0065, List.all_append, Bool.and_self,
      w150D7Samples0065Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
