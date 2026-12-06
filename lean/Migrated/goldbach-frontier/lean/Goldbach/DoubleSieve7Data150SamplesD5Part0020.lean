import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0086Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2838, 3297, 3603, 5574, 6288], 6⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![2518, 2620, 2824, 4628, 5410], 5⟩, ⟨⟨9538438, 0⟩, ⟨0, 0⟩, ⟨19230744, 0⟩, ⟨16666700, 0⟩, ⟨4115370, 0⟩⟩⟩,
  ⟨⟨![3869, 4022, 4328, 7772, 8809], 8⟩, ⟨⟨4461514, 0⟩, ⟨0, 0⟩, ⟨18615358, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

theorem w150D5Samples0086Chunk01_first : w150D5Samples0086Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0086Chunk01_second : w150D5Samples0086Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0086Chunk01_third : w150D5Samples0086Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0086Chunk01_fourth : w150D5Samples0086Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0086Chunk01_fifth : w150D5Samples0086Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0086Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2484, 2586, 3147, 4611, 5172], 5⟩, ⟨⟨13538438, 0⟩, ⟨0, 0⟩, ⟨0, 4461564⟩, ⟨7333368, 0⟩, ⟨26423062, 0⟩⟩⟩,
  ⟨⟨![2382, 2484, 3249, 4713, 5172], 5⟩, ⟨⟨8923054, 0⟩, ⟨0, 0⟩, ⟨5076898, 0⟩, ⟨7333368, 0⟩, ⟨16871780, 0⟩⟩⟩]

theorem w150D5Samples0086Chunk02_first : w150D5Samples0086Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0086Chunk02_second : w150D5Samples0086Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0086Chunk02_third : w150D5Samples0086Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0086Chunk02_fourth : w150D5Samples0086Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0086Chunk02_fifth : w150D5Samples0086Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0086 : List (SampleRow 5) :=
  w150D5Samples0086Chunk01 ++ w150D5Samples0086Chunk02

theorem w150D5Samples0086_first {row : SampleRow 5} (h : row ∈ w150D5Samples0086) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0086.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0086, List.all_append, Bool.and_self,
      w150D5Samples0086Chunk01_first, w150D5Samples0086Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0086_second {row : SampleRow 5} (h : row ∈ w150D5Samples0086) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0086.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0086, List.all_append, Bool.and_self,
      w150D5Samples0086Chunk01_second, w150D5Samples0086Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0086_third {row : SampleRow 5} (h : row ∈ w150D5Samples0086) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0086.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0086, List.all_append, Bool.and_self,
      w150D5Samples0086Chunk01_third, w150D5Samples0086Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0086_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0086) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0086.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0086, List.all_append, Bool.and_self,
      w150D5Samples0086Chunk01_fourth, w150D5Samples0086Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0086_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0086) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0086.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0086, List.all_append, Bool.and_self,
      w150D5Samples0086Chunk01_fifth, w150D5Samples0086Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0087Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5668, 5962, 6550, 11556, 13464], 12⟩, ⟨⟨3615358, 0⟩, ⟨0, 0⟩, ⟨17769204, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![5612, 5822, 6242, 11556, 13968], 12⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

theorem w150D5Samples0087Chunk01_first : w150D5Samples0087Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0087Chunk01_second : w150D5Samples0087Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0087Chunk01_third : w150D5Samples0087Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0087Chunk01_fourth : w150D5Samples0087Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0087Chunk01_fifth : w150D5Samples0087Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0087 : List (SampleRow 5) :=
  w150D5Samples0087Chunk01

theorem w150D5Samples0087_first {row : SampleRow 5} (h : row ∈ w150D5Samples0087) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0087.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0087, List.all_append, Bool.and_self,
      w150D5Samples0087Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0087_second {row : SampleRow 5} (h : row ∈ w150D5Samples0087) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0087.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0087, List.all_append, Bool.and_self,
      w150D5Samples0087Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0087_third {row : SampleRow 5} (h : row ∈ w150D5Samples0087) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0087.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0087, List.all_append, Bool.and_self,
      w150D5Samples0087Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0087_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0087) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0087.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0087, List.all_append, Bool.and_self,
      w150D5Samples0087Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0087_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0087) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0087.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0087, List.all_append, Bool.and_self,
      w150D5Samples0087Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0088Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3694, 3763, 3901, 7704, 9738], 8⟩, ⟨⟨2153822, 0⟩, ⟨0, 0⟩, ⟨16307666, 0⟩, ⟨22000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![2450, 2552, 2603, 5172, 5223], 5⟩, ⟨⟨18307666, 0⟩, ⟨0, 0⟩, ⟨0, 10000028⟩, ⟨26000034, 0⟩, ⟨32742292, 0⟩⟩⟩,
  ⟨⟨![2382, 2484, 2637, 5172, 5325], 5⟩, ⟨⟨13692282, 0⟩, ⟨0, 0⟩, ⟨0, 461566⟩, ⟨26000034, 0⟩, ⟨23191010, 0⟩⟩⟩]

theorem w150D5Samples0088Chunk01_first : w150D5Samples0088Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0088Chunk01_second : w150D5Samples0088Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0088Chunk01_third : w150D5Samples0088Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0088Chunk01_fourth : w150D5Samples0088Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0088Chunk01_fifth : w150D5Samples0088Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0088Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2331, 2433, 2790, 5172, 5274], 5⟩, ⟨⟨9076898, 0⟩, ⟨0, 0⟩, ⟨9076896, 0⟩, ⟨26000034, 0⟩, ⟨13639728, 0⟩⟩⟩,
  ⟨⟨![2331, 2484, 2586, 5172, 5427], 5⟩, ⟨⟨9076898, 0⟩, ⟨0, 0⟩, ⟨9076896, 0⟩, ⟨26000034, 0⟩, ⟨13639728, 0⟩⟩⟩,
  ⟨⟨![2365, 2416, 2518, 5172, 5529], 5⟩, ⟨⟨4461514, 0⟩, ⟨0, 0⟩, ⟨18615358, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

theorem w150D5Samples0088Chunk02_first : w150D5Samples0088Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0088Chunk02_second : w150D5Samples0088Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0088Chunk02_third : w150D5Samples0088Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0088Chunk02_fourth : w150D5Samples0088Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0088Chunk02_fifth : w150D5Samples0088Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0088 : List (SampleRow 5) :=
  w150D5Samples0088Chunk01 ++ w150D5Samples0088Chunk02

theorem w150D5Samples0088_first {row : SampleRow 5} (h : row ∈ w150D5Samples0088) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0088.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0088, List.all_append, Bool.and_self,
      w150D5Samples0088Chunk01_first, w150D5Samples0088Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0088_second {row : SampleRow 5} (h : row ∈ w150D5Samples0088) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0088.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0088, List.all_append, Bool.and_self,
      w150D5Samples0088Chunk01_second, w150D5Samples0088Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0088_third {row : SampleRow 5} (h : row ∈ w150D5Samples0088) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0088.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0088, List.all_append, Bool.and_self,
      w150D5Samples0088Chunk01_third, w150D5Samples0088Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0088_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0088) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0088.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0088, List.all_append, Bool.and_self,
      w150D5Samples0088Chunk01_fourth, w150D5Samples0088Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0088_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0088) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0088.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0088, List.all_append, Bool.and_self,
      w150D5Samples0088Chunk01_fifth, w150D5Samples0088Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
