import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0530Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5496, 5712, 6096, 7944, 8136, 9816], 12⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 244692396⟩, ⟨216666742, 0⟩, ⟨261636292, 0⟩⟩⟩]

theorem w150D6Samples0530Chunk01_first : w150D6Samples0530Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0530Chunk01_second : w150D6Samples0530Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0530Chunk01_third : w150D6Samples0530Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0530Chunk01_fourth : w150D6Samples0530Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0530Chunk01_fifth : w150D6Samples0530Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0530 : List (SampleRow 6) :=
  w150D6Samples0530Chunk01

theorem w150D6Samples0530_first {row : SampleRow 6} (h : row ∈ w150D6Samples0530) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0530.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0530, List.all_append, Bool.and_self,
      w150D6Samples0530Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0530_second {row : SampleRow 6} (h : row ∈ w150D6Samples0530) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0530.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0530, List.all_append, Bool.and_self,
      w150D6Samples0530Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0530_third {row : SampleRow 6} (h : row ∈ w150D6Samples0530) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0530.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0530, List.all_append, Bool.and_self,
      w150D6Samples0530Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0530_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0530) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0530.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0530, List.all_append, Bool.and_self,
      w150D6Samples0530Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0530_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0530) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0530.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0530, List.all_append, Bool.and_self,
      w150D6Samples0530Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0531Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9352, 9546, 9934, 13308, 13752, 16108], 20⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 105615472⟩, ⟨78000076, 0⟩, ⟨109645480, 0⟩⟩⟩]

theorem w150D6Samples0531Chunk01_first : w150D6Samples0531Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0531Chunk01_second : w150D6Samples0531Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0531Chunk01_third : w150D6Samples0531Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0531Chunk01_fourth : w150D6Samples0531Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0531Chunk01_fifth : w150D6Samples0531Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0531 : List (SampleRow 6) :=
  w150D6Samples0531Chunk01

theorem w150D6Samples0531_first {row : SampleRow 6} (h : row ∈ w150D6Samples0531) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0531.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0531, List.all_append, Bool.and_self,
      w150D6Samples0531Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0531_second {row : SampleRow 6} (h : row ∈ w150D6Samples0531) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0531.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0531, List.all_append, Bool.and_self,
      w150D6Samples0531Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0531_third {row : SampleRow 6} (h : row ∈ w150D6Samples0531) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0531.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0531, List.all_append, Bool.and_self,
      w150D6Samples0531Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0531_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0531) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0531.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0531, List.all_append, Bool.and_self,
      w150D6Samples0531Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0531_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0531) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0531.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0531, List.all_append, Bool.and_self,
      w150D6Samples0531Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0532Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4576, 4592, 5094, 6616, 6776, 8346], 10⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 383769320⟩, ⟨355333408, 0⟩, ⟨413627104, 0⟩⟩⟩]

theorem w150D6Samples0532Chunk01_first : w150D6Samples0532Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0532Chunk01_second : w150D6Samples0532Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0532Chunk01_third : w150D6Samples0532Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0532Chunk01_fourth : w150D6Samples0532Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0532Chunk01_fifth : w150D6Samples0532Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0532Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2744, 2752, 2760, 3968, 4064, 5312], 6⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 522846244⟩, ⟨494000074, 0⟩, ⟨565617916, 0⟩⟩⟩]

theorem w150D6Samples0532Chunk02_first : w150D6Samples0532Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0532Chunk02_second : w150D6Samples0532Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0532Chunk02_third : w150D6Samples0532Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0532Chunk02_fourth : w150D6Samples0532Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0532Chunk02_fifth : w150D6Samples0532Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0532 : List (SampleRow 6) :=
  w150D6Samples0532Chunk01 ++ w150D6Samples0532Chunk02

theorem w150D6Samples0532_first {row : SampleRow 6} (h : row ∈ w150D6Samples0532) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0532.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0532, List.all_append, Bool.and_self,
      w150D6Samples0532Chunk01_first, w150D6Samples0532Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0532_second {row : SampleRow 6} (h : row ∈ w150D6Samples0532) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0532.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0532, List.all_append, Bool.and_self,
      w150D6Samples0532Chunk01_second, w150D6Samples0532Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0532_third {row : SampleRow 6} (h : row ∈ w150D6Samples0532) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0532.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0532, List.all_append, Bool.and_self,
      w150D6Samples0532Chunk01_third, w150D6Samples0532Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0532_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0532) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0532.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0532, List.all_append, Bool.and_self,
      w150D6Samples0532Chunk01_fourth, w150D6Samples0532Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0532_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0532) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0532.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0532, List.all_append, Bool.and_self,
      w150D6Samples0532Chunk01_fifth, w150D6Samples0532Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0533Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7904, 8288, 9056, 10764, 10784, 10804], 16⟩, ⟨⟨0, 57077006⟩, ⟨0, 116000000⟩, ⟨35999902, 0⟩, ⟨0, 9333242⟩, ⟨108461430, 0⟩⟩⟩]

theorem w150D6Samples0533Chunk01_first : w150D6Samples0533Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0533Chunk01_second : w150D6Samples0533Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0533Chunk01_third : w150D6Samples0533Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0533Chunk01_fourth : w150D6Samples0533Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0533Chunk01_fifth : w150D6Samples0533Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0533 : List (SampleRow 6) :=
  w150D6Samples0533Chunk01

theorem w150D6Samples0533_first {row : SampleRow 6} (h : row ∈ w150D6Samples0533) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0533.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0533, List.all_append, Bool.and_self,
      w150D6Samples0533Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0533_second {row : SampleRow 6} (h : row ∈ w150D6Samples0533) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0533.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0533, List.all_append, Bool.and_self,
      w150D6Samples0533Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0533_third {row : SampleRow 6} (h : row ∈ w150D6Samples0533) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0533.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0533, List.all_append, Bool.and_self,
      w150D6Samples0533Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0533_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0533) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0533.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0533, List.all_append, Bool.and_self,
      w150D6Samples0533Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0533_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0533) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0533.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0533, List.all_append, Bool.and_self,
      w150D6Samples0533Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0534Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6432, 7158, 8514, 9416, 9432, 9448], 14⟩, ⟨⟨0, 59692390⟩, ⟨0, 116000000⟩, ⟨32769134, 0⟩, ⟨0, 35999910⟩, ⟨112110150, 0⟩⟩⟩]

theorem w150D6Samples0534Chunk01_first : w150D6Samples0534Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0534Chunk01_second : w150D6Samples0534Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0534Chunk01_third : w150D6Samples0534Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0534Chunk01_fourth : w150D6Samples0534Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0534Chunk01_fifth : w150D6Samples0534Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0534 : List (SampleRow 6) :=
  w150D6Samples0534Chunk01

theorem w150D6Samples0534_first {row : SampleRow 6} (h : row ∈ w150D6Samples0534) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0534.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0534, List.all_append, Bool.and_self,
      w150D6Samples0534Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0534_second {row : SampleRow 6} (h : row ∈ w150D6Samples0534) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0534.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0534, List.all_append, Bool.and_self,
      w150D6Samples0534Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0534_third {row : SampleRow 6} (h : row ∈ w150D6Samples0534) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0534.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0534, List.all_append, Bool.and_self,
      w150D6Samples0534Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0534_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0534) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0534.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0534, List.all_append, Bool.and_self,
      w150D6Samples0534Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0534_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0534) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0534.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0534, List.all_append, Bool.and_self,
      w150D6Samples0534Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
