import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0089Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3712, 3808, 4000, 8304, 8976], 8⟩, ⟨⟨3615358, 0⟩, ⟨0, 0⟩, ⟨17769204, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![3684, 3738, 3846, 8220, 9312], 8⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![2286, 2295, 2313, 5088, 6018], 5⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨22000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

theorem w150D5Samples0089Chunk01_first : w150D5Samples0089Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0089Chunk01_second : w150D5Samples0089Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0089Chunk01_third : w150D5Samples0089Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0089Chunk01_fourth : w150D5Samples0089Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0089Chunk01_fifth : w150D5Samples0089Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0089Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5643, 5841, 5976, 6012, 8928], 9⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨0, 0⟩, ⟨9238456, 0⟩⟩⟩]

theorem w150D5Samples0089Chunk02_first : w150D5Samples0089Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0089Chunk02_second : w150D5Samples0089Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0089Chunk02_third : w150D5Samples0089Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0089Chunk02_fourth : w150D5Samples0089Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0089Chunk02_fifth : w150D5Samples0089Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0089 : List (SampleRow 5) :=
  w150D5Samples0089Chunk01 ++ w150D5Samples0089Chunk02

theorem w150D5Samples0089_first {row : SampleRow 5} (h : row ∈ w150D5Samples0089) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0089.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0089, List.all_append, Bool.and_self,
      w150D5Samples0089Chunk01_first, w150D5Samples0089Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0089_second {row : SampleRow 5} (h : row ∈ w150D5Samples0089) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0089.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0089, List.all_append, Bool.and_self,
      w150D5Samples0089Chunk01_second, w150D5Samples0089Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0089_third {row : SampleRow 5} (h : row ∈ w150D5Samples0089) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0089.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0089, List.all_append, Bool.and_self,
      w150D5Samples0089Chunk01_third, w150D5Samples0089Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0089_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0089) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0089.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0089, List.all_append, Bool.and_self,
      w150D5Samples0089Chunk01_fourth, w150D5Samples0089Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0089_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0089) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0089.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0089, List.all_append, Bool.and_self,
      w150D5Samples0089Chunk01_fifth, w150D5Samples0089Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0090Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6867, 7569, 7968, 8016, 12780], 12⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨0, 0⟩, ⟨9238456, 0⟩⟩⟩,
  ⟨⟨![6354, 7398, 7968, 8016, 13464], 12⟩, ⟨⟨0, 3153872⟩, ⟨0, 0⟩, ⟨6384582, 0⟩, ⟨0, 0⟩, ⟨9238456, 0⟩⟩⟩]

theorem w150D5Samples0090Chunk01_first : w150D5Samples0090Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0090Chunk01_second : w150D5Samples0090Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0090Chunk01_third : w150D5Samples0090Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0090Chunk01_fourth : w150D5Samples0090Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0090Chunk01_fifth : w150D5Samples0090Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0090 : List (SampleRow 5) :=
  w150D5Samples0090Chunk01

theorem w150D5Samples0090_first {row : SampleRow 5} (h : row ∈ w150D5Samples0090) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0090.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0090, List.all_append, Bool.and_self,
      w150D5Samples0090Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0090_second {row : SampleRow 5} (h : row ∈ w150D5Samples0090) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0090.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0090, List.all_append, Bool.and_self,
      w150D5Samples0090Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0090_third {row : SampleRow 5} (h : row ∈ w150D5Samples0090) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0090.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0090, List.all_append, Bool.and_self,
      w150D5Samples0090Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0090_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0090) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0090.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0090, List.all_append, Bool.and_self,
      w150D5Samples0090Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0090_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0090) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0090.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0090, List.all_append, Bool.and_self,
      w150D5Samples0090Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0091Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6084, 7020, 7968, 8016, 14112], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨5230738, 0⟩, ⟨14666668, 0⟩, ⟨20460680, 0⟩⟩⟩,
  ⟨⟨![4632, 6300, 6624, 6672, 11772], 10⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2769198, 0⟩, ⟨14666668, 0⟩, ⟨31802558, 0⟩⟩⟩,
  ⟨⟨![4200, 4920, 5304, 5328, 9048], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨8307662, 0⟩, ⟨0, 0⟩, ⟨9238456, 0⟩⟩⟩]

theorem w150D5Samples0091Chunk01_first : w150D5Samples0091Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0091Chunk01_second : w150D5Samples0091Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0091Chunk01_third : w150D5Samples0091Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0091Chunk01_fourth : w150D5Samples0091Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0091Chunk01_fifth : w150D5Samples0091Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0091 : List (SampleRow 5) :=
  w150D5Samples0091Chunk01

theorem w150D5Samples0091_first {row : SampleRow 5} (h : row ∈ w150D5Samples0091) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0091.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0091, List.all_append, Bool.and_self,
      w150D5Samples0091Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0091_second {row : SampleRow 5} (h : row ∈ w150D5Samples0091) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0091.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0091, List.all_append, Bool.and_self,
      w150D5Samples0091Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0091_third {row : SampleRow 5} (h : row ∈ w150D5Samples0091) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0091.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0091, List.all_append, Bool.and_self,
      w150D5Samples0091Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0091_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0091) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0091.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0091, List.all_append, Bool.and_self,
      w150D5Samples0091Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0091_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0091) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0091.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0091, List.all_append, Bool.and_self,
      w150D5Samples0091Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0092Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4164, 4908, 5304, 5352, 9072], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨6461508, 0⟩, ⟨0, 0⟩, ⟨15437388, 0⟩⟩⟩,
  ⟨⟨![6192, 7296, 7968, 8016, 13728], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4615354, 0⟩, ⟨0, 0⟩, ⟨21636320, 0⟩⟩⟩,
  ⟨⟨![3264, 4584, 4632, 4668, 8052], 7⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2153814, 0⟩, ⟨0, 0⟩, ⟨32978198, 0⟩⟩⟩]

theorem w150D5Samples0092Chunk01_first : w150D5Samples0092Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0092Chunk01_second : w150D5Samples0092Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0092Chunk01_third : w150D5Samples0092Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0092Chunk01_fourth : w150D5Samples0092Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0092Chunk01_fifth : w150D5Samples0092Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0092 : List (SampleRow 5) :=
  w150D5Samples0092Chunk01

theorem w150D5Samples0092_first {row : SampleRow 5} (h : row ∈ w150D5Samples0092) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0092.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0092, List.all_append, Bool.and_self,
      w150D5Samples0092Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0092_second {row : SampleRow 5} (h : row ∈ w150D5Samples0092) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0092.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0092, List.all_append, Bool.and_self,
      w150D5Samples0092Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0092_third {row : SampleRow 5} (h : row ∈ w150D5Samples0092) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0092.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0092, List.all_append, Bool.and_self,
      w150D5Samples0092Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0092_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0092) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0092.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0092, List.all_append, Bool.and_self,
      w150D5Samples0092Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0092_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0092) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0092.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0092, List.all_append, Bool.and_self,
      w150D5Samples0092Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
