import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0201Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3668, 5300, 5320, 5392, 9120], 8⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨118615350, 0⟩, ⟨135999992, 0⟩, ⟨349345714, 0⟩⟩⟩,
  ⟨⟨![5706, 5976, 6012, 6840, 7866], 9⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076956⟩, ⟨31999998, 0⟩, ⟨35769232, 0⟩⟩⟩,
  ⟨⟨![4968, 5304, 5328, 5976, 7224], 8⟩, ⟨⟨9230744, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨7999998, 0⟩, ⟨43143592, 0⟩⟩⟩]

theorem w150D5Samples0201Chunk01_first : w150D5Samples0201Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0201Chunk01_second : w150D5Samples0201Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0201Chunk01_third : w150D5Samples0201Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0201Chunk01_fourth : w150D5Samples0201Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0201Chunk01_fifth : w150D5Samples0201Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0201Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4944, 5304, 5352, 5952, 7248], 8⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨0, 9538488⟩, ⟨5333332, 0⟩, ⟨28919874, 0⟩⟩⟩]

theorem w150D5Samples0201Chunk02_first : w150D5Samples0201Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0201Chunk02_second : w150D5Samples0201Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0201Chunk02_third : w150D5Samples0201Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0201Chunk02_fourth : w150D5Samples0201Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0201Chunk02_fifth : w150D5Samples0201Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0201 : List (SampleRow 5) :=
  w150D5Samples0201Chunk01 ++ w150D5Samples0201Chunk02

theorem w150D5Samples0201_first {row : SampleRow 5} (h : row ∈ w150D5Samples0201) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0201.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0201, List.all_append, Bool.and_self,
      w150D5Samples0201Chunk01_first, w150D5Samples0201Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0201_second {row : SampleRow 5} (h : row ∈ w150D5Samples0201) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0201.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0201, List.all_append, Bool.and_self,
      w150D5Samples0201Chunk01_second, w150D5Samples0201Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0201_third {row : SampleRow 5} (h : row ∈ w150D5Samples0201) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0201.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0201, List.all_append, Bool.and_self,
      w150D5Samples0201Chunk01_third, w150D5Samples0201Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0201_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0201) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0201.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0201, List.all_append, Bool.and_self,
      w150D5Samples0201Chunk01_fourth, w150D5Samples0201Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0201_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0201) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0201.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0201, List.all_append, Bool.and_self,
      w150D5Samples0201Chunk01_fifth, w150D5Samples0201Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0202Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4920, 5328, 5352, 5928, 7272], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨2666666, 0⟩, ⟨14696156, 0⟩⟩⟩,
  ⟨⟨![6768, 7968, 8016, 8892, 11556], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨2666666, 0⟩, ⟨14696156, 0⟩⟩⟩]

theorem w150D5Samples0202Chunk01_first : w150D5Samples0202Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0202Chunk01_second : w150D5Samples0202Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0202Chunk01_third : w150D5Samples0202Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0202Chunk01_fourth : w150D5Samples0202Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0202Chunk01_fifth : w150D5Samples0202Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0202 : List (SampleRow 5) :=
  w150D5Samples0202Chunk01

theorem w150D5Samples0202_first {row : SampleRow 5} (h : row ∈ w150D5Samples0202) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0202.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0202, List.all_append, Bool.and_self,
      w150D5Samples0202Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0202_second {row : SampleRow 5} (h : row ∈ w150D5Samples0202) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0202.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0202, List.all_append, Bool.and_self,
      w150D5Samples0202Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0202_third {row : SampleRow 5} (h : row ∈ w150D5Samples0202) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0202.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0202, List.all_append, Bool.and_self,
      w150D5Samples0202Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0202_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0202) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0202.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0202, List.all_append, Bool.and_self,
      w150D5Samples0202Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0202_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0202) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0202.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0202, List.all_append, Bool.and_self,
      w150D5Samples0202Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0203Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7368, 7968, 8016, 8232, 11616], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538436, 0⟩, ⟨0, 0⟩, ⟨5661540, 0⟩⟩⟩,
  ⟨⟨![4482, 5976, 6012, 6534, 9396], 9⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨2666666, 0⟩, ⟨14696156, 0⟩⟩⟩,
  ⟨⟨![4632, 6624, 6672, 7422, 10650], 10⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 2461564⟩, ⟨2666666, 0⟩, ⟨26038036, 0⟩⟩⟩]

theorem w150D5Samples0203Chunk01_first : w150D5Samples0203Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0203Chunk01_second : w150D5Samples0203Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0203Chunk01_third : w150D5Samples0203Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0203Chunk01_fourth : w150D5Samples0203Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0203Chunk01_fifth : w150D5Samples0203Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0203 : List (SampleRow 5) :=
  w150D5Samples0203Chunk01

theorem w150D5Samples0203_first {row : SampleRow 5} (h : row ∈ w150D5Samples0203) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0203.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0203, List.all_append, Bool.and_self,
      w150D5Samples0203Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0203_second {row : SampleRow 5} (h : row ∈ w150D5Samples0203) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0203.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0203, List.all_append, Bool.and_self,
      w150D5Samples0203Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0203_third {row : SampleRow 5} (h : row ∈ w150D5Samples0203) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0203.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0203, List.all_append, Bool.and_self,
      w150D5Samples0203Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0203_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0203) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0203.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0203, List.all_append, Bool.and_self,
      w150D5Samples0203Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0203_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0203) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0203.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0203, List.all_append, Bool.and_self,
      w150D5Samples0203Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0204Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7188, 9288, 9348, 9600, 14976], 14⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538436, 0⟩, ⟨0, 0⟩, ⟨5661540, 0⟩⟩⟩,
  ⟨⟨![3264, 4632, 4668, 4860, 7776], 7⟩, ⟨⟨0, 615408⟩, ⟨0, 0⟩, ⟨7076898, 0⟩, ⟨0, 0⟩, ⟨17003420, 0⟩⟩⟩,
  ⟨⟨![4236, 5976, 6012, 6108, 10068], 9⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨14153818, 0⟩, ⟨0, 0⟩, ⟨5661540, 0⟩⟩⟩]

theorem w150D5Samples0204Chunk01_first : w150D5Samples0204Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0204Chunk01_second : w150D5Samples0204Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0204Chunk01_third : w150D5Samples0204Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0204Chunk01_fourth : w150D5Samples0204Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0204Chunk01_fifth : w150D5Samples0204Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0204 : List (SampleRow 5) :=
  w150D5Samples0204Chunk01

theorem w150D5Samples0204_first {row : SampleRow 5} (h : row ∈ w150D5Samples0204) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0204.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0204, List.all_append, Bool.and_self,
      w150D5Samples0204Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0204_second {row : SampleRow 5} (h : row ∈ w150D5Samples0204) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0204.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0204, List.all_append, Bool.and_self,
      w150D5Samples0204Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0204_third {row : SampleRow 5} (h : row ∈ w150D5Samples0204) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0204.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0204, List.all_append, Bool.and_self,
      w150D5Samples0204Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0204_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0204) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0204.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0204, List.all_append, Bool.and_self,
      w150D5Samples0204Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0204_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0204) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0204.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0204, List.all_append, Bool.and_self,
      w150D5Samples0204Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
