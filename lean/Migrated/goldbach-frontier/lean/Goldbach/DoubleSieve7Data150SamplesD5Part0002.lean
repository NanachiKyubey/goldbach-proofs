import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0004Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3801, 4456, 4822, 5005, 10716], 8⟩, ⟨⟨22461500, 0⟩, ⟨0, 0⟩, ⟨20615350, 0⟩, ⟨30666704, 0⟩, ⟨26076892, 0⟩⟩⟩,
  ⟨⟨![3852, 4752, 4968, 5202, 10026], 8⟩, ⟨⟨13230732, 0⟩, ⟨0, 0⟩, ⟨13230736, 0⟩, ⟨18666706, 0⟩, ⟨22666638, 0⟩⟩⟩,
  ⟨⟨![2594, 2678, 2846, 3216, 6666], 5⟩, ⟨⟨22461500, 0⟩, ⟨0, 0⟩, ⟨20615350, 0⟩, ⟨30666704, 0⟩, ⟨26076892, 0⟩⟩⟩]

theorem w150D5Samples0004Chunk01_first : w150D5Samples0004Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0004Chunk01_second : w150D5Samples0004Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0004Chunk01_third : w150D5Samples0004Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0004Chunk01_fourth : w150D5Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0004Chunk01_fifth : w150D5Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0004Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5499, 5976, 6510, 7023, 14592], 11⟩, ⟨⟨17230732, 0⟩, ⟨0, 0⟩, ⟨15999966, 0⟩, ⟨21333372, 0⟩, ⟨29282020, 0⟩⟩⟩]

theorem w150D5Samples0004Chunk02_first : w150D5Samples0004Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0004Chunk02_second : w150D5Samples0004Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0004Chunk02_third : w150D5Samples0004Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0004Chunk02_fourth : w150D5Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0004Chunk02_fifth : w150D5Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0004 : List (SampleRow 5) :=
  w150D5Samples0004Chunk01 ++ w150D5Samples0004Chunk02

theorem w150D5Samples0004_first {row : SampleRow 5} (h : row ∈ w150D5Samples0004) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0004.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0004, List.all_append, Bool.and_self,
      w150D5Samples0004Chunk01_first, w150D5Samples0004Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0004_second {row : SampleRow 5} (h : row ∈ w150D5Samples0004) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0004.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0004, List.all_append, Bool.and_self,
      w150D5Samples0004Chunk01_second, w150D5Samples0004Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0004_third {row : SampleRow 5} (h : row ∈ w150D5Samples0004) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0004.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0004, List.all_append, Bool.and_self,
      w150D5Samples0004Chunk01_third, w150D5Samples0004Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0004_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0004) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0004.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0004, List.all_append, Bool.and_self,
      w150D5Samples0004Chunk01_fourth, w150D5Samples0004Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0004_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0004) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0004.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0004, List.all_append, Bool.and_self,
      w150D5Samples0004Chunk01_fifth, w150D5Samples0004Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0005Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4764, 5052, 5715, 5865, 11004], 9⟩, ⟨⟨3999964, 0⟩, ⟨0, 0⟩, ⟨5846122, 0⟩, ⟨6666708, 0⟩, ⟨19256384, 0⟩⟩⟩,
  ⟨⟨![6048, 6936, 7545, 7785, 14886], 12⟩, ⟨⟨7999964, 0⟩, ⟨0, 0⟩, ⟨8615352, 0⟩, ⟨9333374, 0⟩, ⟨25871766, 0⟩⟩⟩]

theorem w150D5Samples0005Chunk01_first : w150D5Samples0005Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0005Chunk01_second : w150D5Samples0005Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0005Chunk01_third : w150D5Samples0005Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0005Chunk01_fourth : w150D5Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0005Chunk01_fifth : w150D5Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0005 : List (SampleRow 5) :=
  w150D5Samples0005Chunk01

theorem w150D5Samples0005_first {row : SampleRow 5} (h : row ∈ w150D5Samples0005) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0005.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0005, List.all_append, Bool.and_self,
      w150D5Samples0005Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0005_second {row : SampleRow 5} (h : row ∈ w150D5Samples0005) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0005.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0005, List.all_append, Bool.and_self,
      w150D5Samples0005Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0005_third {row : SampleRow 5} (h : row ∈ w150D5Samples0005) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0005.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0005, List.all_append, Bool.and_self,
      w150D5Samples0005Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0005_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0005) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0005.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0005, List.all_append, Bool.and_self,
      w150D5Samples0005Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0005_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0005) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0005.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0005, List.all_append, Bool.and_self,
      w150D5Samples0005Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0006Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6732, 6900, 7905, 8211, 17052], 13⟩, ⟨⟨11999964, 0⟩, ⟨0, 0⟩, ⟨11384582, 0⟩, ⟨12000040, 0⟩, ⟨32487148, 0⟩⟩⟩,
  ⟨⟨![2860, 2920, 2950, 3240, 6030], 5⟩, ⟨⟨0, 5230804⟩, ⟨0, 0⟩, ⟨0, 1538492⟩, ⟨0, 5333290⟩, ⟨15846130, 0⟩⟩⟩,
  ⟨⟨![5544, 5772, 6105, 6465, 12114], 10⟩, ⟨⟨0, 1230804⟩, ⟨0, 0⟩, ⟨1230738, 0⟩, ⟨0, 2666624⟩, ⟨22461512, 0⟩⟩⟩]

theorem w150D5Samples0006Chunk01_first : w150D5Samples0006Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0006Chunk01_second : w150D5Samples0006Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0006Chunk01_third : w150D5Samples0006Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0006Chunk01_fourth : w150D5Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0006Chunk01_fifth : w150D5Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0006 : List (SampleRow 5) :=
  w150D5Samples0006Chunk01

theorem w150D5Samples0006_first {row : SampleRow 5} (h : row ∈ w150D5Samples0006) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0006.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0006, List.all_append, Bool.and_self,
      w150D5Samples0006Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0006_second {row : SampleRow 5} (h : row ∈ w150D5Samples0006) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0006.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0006, List.all_append, Bool.and_self,
      w150D5Samples0006Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0006_third {row : SampleRow 5} (h : row ∈ w150D5Samples0006) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0006.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0006, List.all_append, Bool.and_self,
      w150D5Samples0006Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0006_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0006) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0006.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0006, List.all_append, Bool.and_self,
      w150D5Samples0006Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0006_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0006) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0006.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0006, List.all_append, Bool.and_self,
      w150D5Samples0006Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0007Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5886, 6522, 6675, 7065, 13452], 11⟩, ⟨⟨2769196, 0⟩, ⟨0, 0⟩, ⟨3999968, 0⟩, ⟨42, 0⟩, ⟨29076894, 0⟩⟩⟩,
  ⟨⟨![6696, 6822, 6918, 7296, 15468], 12⟩, ⟨⟨6769196, 0⟩, ⟨0, 0⟩, ⟨6769198, 0⟩, ⟨2666708, 0⟩, ⟨35692276, 0⟩⟩⟩,
  ⟨⟨![3843, 4370, 4760, 4955, 10872], 8⟩, ⟨⟨0, 6153886⟩, ⟨0, 48000000⟩, ⟨0, 8000028⟩, ⟨38666704, 0⟩, ⟨26076892, 0⟩⟩⟩]

theorem w150D5Samples0007Chunk01_first : w150D5Samples0007Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0007Chunk01_second : w150D5Samples0007Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0007Chunk01_third : w150D5Samples0007Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0007Chunk01_fourth : w150D5Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0007Chunk01_fifth : w150D5Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0007 : List (SampleRow 5) :=
  w150D5Samples0007Chunk01

theorem w150D5Samples0007_first {row : SampleRow 5} (h : row ∈ w150D5Samples0007) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0007.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0007, List.all_append, Bool.and_self,
      w150D5Samples0007Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0007_second {row : SampleRow 5} (h : row ∈ w150D5Samples0007) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0007.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0007, List.all_append, Bool.and_self,
      w150D5Samples0007Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0007_third {row : SampleRow 5} (h : row ∈ w150D5Samples0007) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0007.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0007, List.all_append, Bool.and_self,
      w150D5Samples0007Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0007_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0007) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0007.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0007, List.all_append, Bool.and_self,
      w150D5Samples0007Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0007_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0007) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0007.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0007, List.all_append, Bool.and_self,
      w150D5Samples0007Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
