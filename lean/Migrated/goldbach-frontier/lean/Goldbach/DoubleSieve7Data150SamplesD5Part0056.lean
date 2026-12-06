import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0275Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4721, 4725, 4727, 4731, 6296], 7⟩, ⟨⟨517230736, 0⟩, ⟨496000000, 0⟩, ⟨493846120, 0⟩, ⟨0, 431999992⟩, ⟨36892264, 0⟩⟩⟩,
  ⟨⟨![6061, 6065, 6071, 6079, 8124], 9⟩, ⟨⟨517230744, 0⟩, ⟨496000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 455999992⟩, ⟨36892264, 0⟩⟩⟩,
  ⟨⟨![5384, 5392, 5400, 5868, 6756], 8⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999968, 0⟩, ⟨0, 59999984⟩, ⟨68252538, 0⟩⟩⟩]

theorem w150D5Samples0275Chunk01_first : w150D5Samples0275Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0275Chunk01_second : w150D5Samples0275Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0275Chunk01_third : w150D5Samples0275Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0275Chunk01_fourth : w150D5Samples0275Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0275Chunk01_fifth : w150D5Samples0275Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0275Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3364, 3368, 3376, 3404, 4488], 5⟩, ⟨⟨265538428, 0⟩, ⟨248000000, 0⟩, ⟨232615354, 0⟩, ⟨0, 195999984⟩, ⟨58329460, 0⟩⟩⟩,
  ⟨⟨![3364, 3372, 3376, 3396, 4492], 5⟩, ⟨⟨391384582, 0⟩, ⟨372000000, 0⟩, ⟨363230740, 0⟩, ⟨0, 331999984⟩, ⟨48406382, 0⟩⟩⟩,
  ⟨⟨![5390, 5394, 5400, 5420, 7196], 8⟩, ⟨⟨517230736, 0⟩, ⟨496000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 467999984⟩, ⟨38483304, 0⟩⟩⟩]

theorem w150D5Samples0275Chunk02_first : w150D5Samples0275Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0275Chunk02_second : w150D5Samples0275Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0275Chunk02_third : w150D5Samples0275Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0275Chunk02_fourth : w150D5Samples0275Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0275Chunk02_fifth : w150D5Samples0275Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0275 : List (SampleRow 5) :=
  w150D5Samples0275Chunk01 ++ w150D5Samples0275Chunk02

theorem w150D5Samples0275_first {row : SampleRow 5} (h : row ∈ w150D5Samples0275) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0275.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0275, List.all_append, Bool.and_self,
      w150D5Samples0275Chunk01_first, w150D5Samples0275Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0275_second {row : SampleRow 5} (h : row ∈ w150D5Samples0275) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0275.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0275, List.all_append, Bool.and_self,
      w150D5Samples0275Chunk01_second, w150D5Samples0275Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0275_third {row : SampleRow 5} (h : row ∈ w150D5Samples0275) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0275.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0275, List.all_append, Bool.and_self,
      w150D5Samples0275Chunk01_third, w150D5Samples0275Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0275_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0275) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0275.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0275, List.all_append, Bool.and_self,
      w150D5Samples0275Chunk01_fourth, w150D5Samples0275Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0275_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0275) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0275.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0275, List.all_append, Bool.and_self,
      w150D5Samples0275Chunk01_fifth, w150D5Samples0275Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0276Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6058, 6062, 6072, 6096, 8112], 9⟩, ⟨⟨517230744, 0⟩, ⟨496000000, 0⟩, ⟨493846132, 0⟩, ⟨0, 491999984⟩, ⟨38483304, 0⟩⟩⟩,
  ⟨⟨![4708, 4716, 4724, 5514, 5538], 7⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999962, 0⟩, ⟨0, 43999996⟩, ⟨45369204, 0⟩⟩⟩,
  ⟨⟨![8756, 8776, 9491, 9809, 9968], 13⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨38666698, 0⟩, ⟨88607680, 0⟩⟩⟩]

theorem w150D5Samples0276Chunk01_first : w150D5Samples0276Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0276Chunk01_second : w150D5Samples0276Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0276Chunk01_third : w150D5Samples0276Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0276Chunk01_fourth : w150D5Samples0276Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0276Chunk01_fifth : w150D5Samples0276Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0276Chunk02 : List (SampleRow 5) := [
  ⟨⟨![6060, 6072, 6279, 6597, 7392], 9⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨54666690, 0⟩, ⟨73711096, 0⟩⟩⟩]

theorem w150D5Samples0276Chunk02_first : w150D5Samples0276Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0276Chunk02_second : w150D5Samples0276Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0276Chunk02_third : w150D5Samples0276Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0276Chunk02_fourth : w150D5Samples0276Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0276Chunk02_fifth : w150D5Samples0276Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0276 : List (SampleRow 5) :=
  w150D5Samples0276Chunk01 ++ w150D5Samples0276Chunk02

theorem w150D5Samples0276_first {row : SampleRow 5} (h : row ∈ w150D5Samples0276) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0276.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0276, List.all_append, Bool.and_self,
      w150D5Samples0276Chunk01_first, w150D5Samples0276Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0276_second {row : SampleRow 5} (h : row ∈ w150D5Samples0276) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0276.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0276, List.all_append, Bool.and_self,
      w150D5Samples0276Chunk01_second, w150D5Samples0276Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0276_third {row : SampleRow 5} (h : row ∈ w150D5Samples0276) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0276.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0276, List.all_append, Bool.and_self,
      w150D5Samples0276Chunk01_third, w150D5Samples0276Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0276_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0276) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0276.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0276, List.all_append, Bool.and_self,
      w150D5Samples0276Chunk01_fourth, w150D5Samples0276Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0276_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0276) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0276.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0276, List.all_append, Bool.and_self,
      w150D5Samples0276Chunk01_fifth, w150D5Samples0276Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
