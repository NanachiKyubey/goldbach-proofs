import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0241Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4410, 6060, 6072, 6426, 9432], 9⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨17333360, 0⟩, ⟨28963652, 0⟩⟩⟩,
  ⟨⟨![5094, 6728, 6744, 6784, 10650], 10⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615360, 0⟩, ⟨0, 118666640⟩, ⟨20117498, 0⟩⟩⟩,
  ⟨⟨![3204, 4708, 4720, 4744, 7824], 7⟩, ⟨⟨133615358, 0⟩, ⟨124000000, 0⟩, ⟨138384590, 0⟩, ⟨0, 118666640⟩, ⟨20117502, 0⟩⟩⟩]

theorem w150D5Samples0241Chunk01_first : w150D5Samples0241Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0241Chunk01_second : w150D5Samples0241Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0241Chunk01_third : w150D5Samples0241Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0241Chunk01_fourth : w150D5Samples0241Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0241Chunk01_fifth : w150D5Samples0241Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0241 : List (SampleRow 5) :=
  w150D5Samples0241Chunk01

theorem w150D5Samples0241_first {row : SampleRow 5} (h : row ∈ w150D5Samples0241) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0241.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0241, List.all_append, Bool.and_self,
      w150D5Samples0241Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0241_second {row : SampleRow 5} (h : row ∈ w150D5Samples0241) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0241.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0241, List.all_append, Bool.and_self,
      w150D5Samples0241Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0241_third {row : SampleRow 5} (h : row ∈ w150D5Samples0241) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0241.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0241, List.all_append, Bool.and_self,
      w150D5Samples0241Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0241_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0241) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0241.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0241, List.all_append, Bool.and_self,
      w150D5Samples0241Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0241_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0241) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0241.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0241, List.all_append, Bool.and_self,
      w150D5Samples0241Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0242Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7038, 8080, 8096, 9796, 10190], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076962⟩, ⟨62666682, 0⟩, ⟨34259380, 0⟩⟩⟩,
  ⟨⟨![4100, 5384, 5400, 6732, 7184], 8⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538500⟩, ⟨54666682, 0⟩, ⟨23804250, 0⟩⟩⟩,
  ⟨⟨![2284, 3364, 3376, 4486, 4490], 5⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨46666682, 0⟩, ⟨13349120, 0⟩⟩⟩]

theorem w150D5Samples0242Chunk01_first : w150D5Samples0242Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0242Chunk01_second : w150D5Samples0242Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0242Chunk01_third : w150D5Samples0242Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0242Chunk01_fourth : w150D5Samples0242Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0242Chunk01_fifth : w150D5Samples0242Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0242Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4088, 5392, 5400, 6728, 7192], 8⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨46666682, 0⟩, ⟨13349120, 0⟩⟩⟩]

theorem w150D5Samples0242Chunk02_first : w150D5Samples0242Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0242Chunk02_second : w150D5Samples0242Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0242Chunk02_third : w150D5Samples0242Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0242Chunk02_fourth : w150D5Samples0242Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0242Chunk02_fifth : w150D5Samples0242Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0242 : List (SampleRow 5) :=
  w150D5Samples0242Chunk01 ++ w150D5Samples0242Chunk02

theorem w150D5Samples0242_first {row : SampleRow 5} (h : row ∈ w150D5Samples0242) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0242.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0242, List.all_append, Bool.and_self,
      w150D5Samples0242Chunk01_first, w150D5Samples0242Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0242_second {row : SampleRow 5} (h : row ∈ w150D5Samples0242) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0242.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0242, List.all_append, Bool.and_self,
      w150D5Samples0242Chunk01_second, w150D5Samples0242Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0242_third {row : SampleRow 5} (h : row ∈ w150D5Samples0242) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0242.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0242, List.all_append, Bool.and_self,
      w150D5Samples0242Chunk01_third, w150D5Samples0242Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0242_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0242) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0242.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0242, List.all_append, Bool.and_self,
      w150D5Samples0242Chunk01_fourth, w150D5Samples0242Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0242_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0242) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0242.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0242, List.all_append, Bool.and_self,
      w150D5Samples0242Chunk01_fifth, w150D5Samples0242Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0243Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6096, 8080, 8096, 10056, 10872], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨22666682, 0⟩, ⟨13349120, 0⟩⟩⟩,
  ⟨⟨![4398, 6060, 6072, 7368, 8502], 9⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨22666682, 0⟩, ⟨13349120, 0⟩⟩⟩,
  ⟨⟨![6416, 6744, 7460, 7644, 7736], 10⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨24000038, 0⟩, ⟨68017942, 0⟩⟩⟩]

theorem w150D5Samples0243Chunk01_first : w150D5Samples0243Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0243Chunk01_second : w150D5Samples0243Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0243Chunk01_third : w150D5Samples0243Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0243Chunk01_fourth : w150D5Samples0243Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0243Chunk01_fifth : w150D5Samples0243Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0243 : List (SampleRow 5) :=
  w150D5Samples0243Chunk01

theorem w150D5Samples0243_first {row : SampleRow 5} (h : row ∈ w150D5Samples0243) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0243.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0243, List.all_append, Bool.and_self,
      w150D5Samples0243Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0243_second {row : SampleRow 5} (h : row ∈ w150D5Samples0243) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0243.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0243, List.all_append, Bool.and_self,
      w150D5Samples0243Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0243_third {row : SampleRow 5} (h : row ∈ w150D5Samples0243) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0243.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0243, List.all_append, Bool.and_self,
      w150D5Samples0243Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0243_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0243) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0243.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0243, List.all_append, Bool.and_self,
      w150D5Samples0243Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0243_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0243) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0243.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0243, List.all_append, Bool.and_self,
      w150D5Samples0243Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0244Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5096, 5392, 5828, 6012, 6472], 8⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨40000032, 0⟩, ⟨58261956, 0⟩⟩⟩,
  ⟨⟨![7552, 8088, 8404, 9064, 10092], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨37333366, 0⟩, ⟨45704264, 0⟩⟩⟩]

theorem w150D5Samples0244Chunk01_first : w150D5Samples0244Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0244Chunk01_second : w150D5Samples0244Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0244Chunk01_third : w150D5Samples0244Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0244Chunk01_fourth : w150D5Samples0244Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0244Chunk01_fifth : w150D5Samples0244Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0244 : List (SampleRow 5) :=
  w150D5Samples0244Chunk01

theorem w150D5Samples0244_first {row : SampleRow 5} (h : row ∈ w150D5Samples0244) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0244.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0244, List.all_append, Bool.and_self,
      w150D5Samples0244Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0244_second {row : SampleRow 5} (h : row ∈ w150D5Samples0244) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0244.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0244, List.all_append, Bool.and_self,
      w150D5Samples0244Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0244_third {row : SampleRow 5} (h : row ∈ w150D5Samples0244) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0244.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0244, List.all_append, Bool.and_self,
      w150D5Samples0244Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0244_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0244) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0244.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0244, List.all_append, Bool.and_self,
      w150D5Samples0244Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0244_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0244) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0244.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0244, List.all_append, Bool.and_self,
      w150D5Samples0244Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0245Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8370, 9432, 9956, 10338, 12304], 14⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538490⟩, ⟨34666700, 0⟩, ⟨33146572, 0⟩⟩⟩,
  ⟨⟨![7478, 8772, 9244, 9622, 11684], 13⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨29333366, 0⟩, ⟨21973494, 0⟩⟩⟩]

theorem w150D5Samples0245Chunk01_first : w150D5Samples0245Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0245Chunk01_second : w150D5Samples0245Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0245Chunk01_third : w150D5Samples0245Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0245Chunk01_fourth : w150D5Samples0245Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0245Chunk01_fifth : w150D5Samples0245Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0245 : List (SampleRow 5) :=
  w150D5Samples0245Chunk01

theorem w150D5Samples0245_first {row : SampleRow 5} (h : row ∈ w150D5Samples0245) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0245.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0245, List.all_append, Bool.and_self,
      w150D5Samples0245Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0245_second {row : SampleRow 5} (h : row ∈ w150D5Samples0245) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0245.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0245, List.all_append, Bool.and_self,
      w150D5Samples0245Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0245_third {row : SampleRow 5} (h : row ∈ w150D5Samples0245) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0245.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0245, List.all_append, Bool.and_self,
      w150D5Samples0245Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0245_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0245) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0245.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0245, List.all_append, Bool.and_self,
      w150D5Samples0245Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0245_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0245) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0245.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0245, List.all_append, Bool.and_self,
      w150D5Samples0245Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
