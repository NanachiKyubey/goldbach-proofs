import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0078Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4632, 5442, 5466, 8124, 8736], 9⟩, ⟨⟨6307670, 0⟩, ⟨0, 0⟩, ⟨2769206, 0⟩, ⟨2666702, 0⟩, ⟨18474344, 0⟩⟩⟩,
  ⟨⟨![2800, 2806, 2818, 4512, 5064], 5⟩, ⟨⟨1692286, 0⟩, ⟨0, 0⟩, ⟨12307668, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩,
  ⟨⟨![5304, 6090, 6678, 9960, 11568], 11⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩]

theorem w150D5Samples0078Chunk01_first : w150D5Samples0078Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0078Chunk01_second : w150D5Samples0078Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0078Chunk01_third : w150D5Samples0078Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0078Chunk01_fourth : w150D5Samples0078Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0078Chunk01_fifth : w150D5Samples0078Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0078Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4016, 4208, 4592, 7248, 8736], 8⟩, ⟨⟨9538438, 0⟩, ⟨0, 0⟩, ⟨19230744, 0⟩, ⟨16666700, 0⟩, ⟨4115370, 0⟩⟩⟩]

theorem w150D5Samples0078Chunk02_first : w150D5Samples0078Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0078Chunk02_second : w150D5Samples0078Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0078Chunk02_third : w150D5Samples0078Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0078Chunk02_fourth : w150D5Samples0078Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0078Chunk02_fifth : w150D5Samples0078Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0078 : List (SampleRow 5) :=
  w150D5Samples0078Chunk01 ++ w150D5Samples0078Chunk02

theorem w150D5Samples0078_first {row : SampleRow 5} (h : row ∈ w150D5Samples0078) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0078.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0078, List.all_append, Bool.and_self,
      w150D5Samples0078Chunk01_first, w150D5Samples0078Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0078_second {row : SampleRow 5} (h : row ∈ w150D5Samples0078) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0078.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0078, List.all_append, Bool.and_self,
      w150D5Samples0078Chunk01_second, w150D5Samples0078Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0078_third {row : SampleRow 5} (h : row ∈ w150D5Samples0078) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0078.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0078, List.all_append, Bool.and_self,
      w150D5Samples0078Chunk01_third, w150D5Samples0078Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0078_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0078) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0078.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0078, List.all_append, Bool.and_self,
      w150D5Samples0078Chunk01_fourth, w150D5Samples0078Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0078_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0078) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0078.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0078, List.all_append, Bool.and_self,
      w150D5Samples0078Chunk01_fifth, w150D5Samples0078Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0079Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4428, 4752, 5328, 8136, 9756], 9⟩, ⟨⟨6923054, 0⟩, ⟨0, 0⟩, ⟨16923052, 0⟩, ⟨12000034, 0⟩, ⟨5717934, 0⟩⟩⟩,
  ⟨⟨![3984, 4176, 5088, 7248, 8304], 8⟩, ⟨⟨13538438, 0⟩, ⟨0, 0⟩, ⟨0, 4461564⟩, ⟨7333368, 0⟩, ⟨26423062, 0⟩⟩⟩,
  ⟨⟨![4974, 5328, 6222, 9036, 10440], 10⟩, ⟨⟨8923054, 0⟩, ⟨0, 0⟩, ⟨5076898, 0⟩, ⟨7333368, 0⟩, ⟨16871780, 0⟩⟩⟩]

theorem w150D5Samples0079Chunk01_first : w150D5Samples0079Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0079Chunk01_second : w150D5Samples0079Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0079Chunk01_third : w150D5Samples0079Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0079Chunk01_fourth : w150D5Samples0079Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0079Chunk01_fifth : w150D5Samples0079Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0079 : List (SampleRow 5) :=
  w150D5Samples0079Chunk01

theorem w150D5Samples0079_first {row : SampleRow 5} (h : row ∈ w150D5Samples0079) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0079.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0079, List.all_append, Bool.and_self,
      w150D5Samples0079Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0079_second {row : SampleRow 5} (h : row ∈ w150D5Samples0079) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0079.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0079, List.all_append, Bool.and_self,
      w150D5Samples0079Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0079_third {row : SampleRow 5} (h : row ∈ w150D5Samples0079) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0079.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0079, List.all_append, Bool.and_self,
      w150D5Samples0079Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0079_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0079) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0079.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0079, List.all_append, Bool.and_self,
      w150D5Samples0079Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0079_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0079) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0079.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0079, List.all_append, Bool.and_self,
      w150D5Samples0079Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0080Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4536, 4560, 5538, 8124, 9642], 9⟩, ⟨⟨4307670, 0⟩, ⟨0, 0⟩, ⟨14615360, 0⟩, ⟨7333368, 0⟩, ⟨7320498, 0⟩⟩⟩,
  ⟨⟨![2772, 2814, 2826, 4512, 5076], 5⟩, ⟨⟨6307670, 0⟩, ⟨0, 0⟩, ⟨2769206, 0⟩, ⟨2666702, 0⟩, ⟨18474344, 0⟩⟩⟩,
  ⟨⟨![3346, 3364, 3376, 5412, 6102], 6⟩, ⟨⟨1692286, 0⟩, ⟨0, 0⟩, ⟨12307668, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩]

theorem w150D5Samples0080Chunk01_first : w150D5Samples0080Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0080Chunk01_second : w150D5Samples0080Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0080Chunk01_third : w150D5Samples0080Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0080Chunk01_fourth : w150D5Samples0080Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0080Chunk01_fifth : w150D5Samples0080Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0080Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4336, 4630, 5218, 8136, 10080], 9⟩, ⟨⟨6999974, 0⟩, ⟨0, 0⟩, ⟨16692282, 0⟩, ⟨16666700, 0⟩, ⟨4961524, 0⟩⟩⟩]

theorem w150D5Samples0080Chunk02_first : w150D5Samples0080Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0080Chunk02_second : w150D5Samples0080Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0080Chunk02_third : w150D5Samples0080Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0080Chunk02_fourth : w150D5Samples0080Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0080Chunk02_fifth : w150D5Samples0080Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0080 : List (SampleRow 5) :=
  w150D5Samples0080Chunk01 ++ w150D5Samples0080Chunk02

theorem w150D5Samples0080_first {row : SampleRow 5} (h : row ∈ w150D5Samples0080) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0080.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0080, List.all_append, Bool.and_self,
      w150D5Samples0080Chunk01_first, w150D5Samples0080Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0080_second {row : SampleRow 5} (h : row ∈ w150D5Samples0080) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0080.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0080, List.all_append, Bool.and_self,
      w150D5Samples0080Chunk01_second, w150D5Samples0080Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0080_third {row : SampleRow 5} (h : row ∈ w150D5Samples0080) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0080.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0080, List.all_append, Bool.and_self,
      w150D5Samples0080Chunk01_third, w150D5Samples0080Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0080_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0080) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0080.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0080, List.all_append, Bool.and_self,
      w150D5Samples0080Chunk01_fourth, w150D5Samples0080Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0080_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0080) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0080.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0080, List.all_append, Bool.and_self,
      w150D5Samples0080Chunk01_fifth, w150D5Samples0080Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0081Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4304, 4604, 5204, 8172, 10116], 9⟩, ⟨⟨3615358, 0⟩, ⟨0, 0⟩, ⟨17769204, 0⟩, ⟨26000034, 0⟩, ⟨4088446, 0⟩⟩⟩,
  ⟨⟨![3672, 4086, 4866, 7224, 8952], 8⟩, ⟨⟨4384590, 0⟩, ⟨0, 0⟩, ⟨14384590, 0⟩, ⟨12000034, 0⟩, ⟨6564088, 0⟩⟩⟩,
  ⟨⟨![2298, 2310, 3288, 4512, 5592], 5⟩, ⟨⟨1769206, 0⟩, ⟨0, 0⟩, ⟨12076898, 0⟩, ⟨7333368, 0⟩, ⟨8166652, 0⟩⟩⟩]

theorem w150D5Samples0081Chunk01_first : w150D5Samples0081Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0081Chunk01_second : w150D5Samples0081Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0081Chunk01_third : w150D5Samples0081Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0081Chunk01_fourth : w150D5Samples0081Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0081Chunk01_fifth : w150D5Samples0081Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0081 : List (SampleRow 5) :=
  w150D5Samples0081Chunk01

theorem w150D5Samples0081_first {row : SampleRow 5} (h : row ∈ w150D5Samples0081) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0081.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0081, List.all_append, Bool.and_self,
      w150D5Samples0081Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0081_second {row : SampleRow 5} (h : row ∈ w150D5Samples0081) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0081.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0081, List.all_append, Bool.and_self,
      w150D5Samples0081Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0081_third {row : SampleRow 5} (h : row ∈ w150D5Samples0081) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0081.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0081, List.all_append, Bool.and_self,
      w150D5Samples0081Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0081_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0081) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0081.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0081, List.all_append, Bool.and_self,
      w150D5Samples0081Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0081_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0081) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0081.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0081, List.all_append, Bool.and_self,
      w150D5Samples0081Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
