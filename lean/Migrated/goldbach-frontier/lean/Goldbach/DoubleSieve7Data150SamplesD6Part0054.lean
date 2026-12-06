import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0200Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5832, 6768, 7200, 7416, 7968, 8016], 12⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 91077022⟩, ⟨82666714, 0⟩, ⟨101923030, 0⟩⟩⟩]

theorem w150D6Samples0200Chunk01_first : w150D6Samples0200Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0200Chunk01_second : w150D6Samples0200Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0200Chunk01_third : w150D6Samples0200Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0200Chunk01_fourth : w150D6Samples0200Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0200Chunk01_fifth : w150D6Samples0200Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0200 : List (SampleRow 6) :=
  w150D6Samples0200Chunk01

theorem w150D6Samples0200_first {row : SampleRow 6} (h : row ∈ w150D6Samples0200) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0200.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0200, List.all_append, Bool.and_self,
      w150D6Samples0200Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0200_second {row : SampleRow 6} (h : row ∈ w150D6Samples0200) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0200.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0200, List.all_append, Bool.and_self,
      w150D6Samples0200Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0200_third {row : SampleRow 6} (h : row ∈ w150D6Samples0200) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0200.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0200, List.all_append, Bool.and_self,
      w150D6Samples0200Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0200_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0200) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0200.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0200, List.all_append, Bool.and_self,
      w150D6Samples0200Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0200_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0200) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0200.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0200, List.all_append, Bool.and_self,
      w150D6Samples0200Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0201Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6234, 6432, 6828, 7722, 7968, 8016], 12⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 91077022⟩, ⟨82666714, 0⟩, ⟨101923030, 0⟩⟩⟩]

theorem w150D6Samples0201Chunk01_first : w150D6Samples0201Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0201Chunk01_second : w150D6Samples0201Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0201Chunk01_third : w150D6Samples0201Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0201Chunk01_fourth : w150D6Samples0201Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0201Chunk01_fifth : w150D6Samples0201Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0201 : List (SampleRow 6) :=
  w150D6Samples0201Chunk01

theorem w150D6Samples0201_first {row : SampleRow 6} (h : row ∈ w150D6Samples0201) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0201.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0201, List.all_append, Bool.and_self,
      w150D6Samples0201Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0201_second {row : SampleRow 6} (h : row ∈ w150D6Samples0201) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0201.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0201, List.all_append, Bool.and_self,
      w150D6Samples0201Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0201_third {row : SampleRow 6} (h : row ∈ w150D6Samples0201) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0201.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0201, List.all_append, Bool.and_self,
      w150D6Samples0201Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0201_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0201) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0201.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0201, List.all_append, Bool.and_self,
      w150D6Samples0201Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0201_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0201) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0201.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0201, List.all_append, Bool.and_self,
      w150D6Samples0201Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0202Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6528, 7530, 8574, 9168, 9264, 9336], 14⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 101538560⟩, ⟨56000048, 0⟩, ⟨111030294, 0⟩⟩⟩]

theorem w150D6Samples0202Chunk01_first : w150D6Samples0202Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0202Chunk01_second : w150D6Samples0202Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0202Chunk01_third : w150D6Samples0202Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0202Chunk01_fourth : w150D6Samples0202Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0202Chunk01_fifth : w150D6Samples0202Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0202 : List (SampleRow 6) :=
  w150D6Samples0202Chunk01

theorem w150D6Samples0202_first {row : SampleRow 6} (h : row ∈ w150D6Samples0202) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0202.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0202, List.all_append, Bool.and_self,
      w150D6Samples0202Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0202_second {row : SampleRow 6} (h : row ∈ w150D6Samples0202) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0202.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0202, List.all_append, Bool.and_self,
      w150D6Samples0202Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0202_third {row : SampleRow 6} (h : row ∈ w150D6Samples0202) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0202.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0202, List.all_append, Bool.and_self,
      w150D6Samples0202Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0202_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0202) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0202.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0202, List.all_append, Bool.and_self,
      w150D6Samples0202Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0202_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0202) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0202.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0202, List.all_append, Bool.and_self,
      w150D6Samples0202Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0203Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8904, 9852, 10740, 11328, 11952, 12024], 18⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 96307790⟩, ⟨58666714, 0⟩, ⟨106303798, 0⟩⟩⟩]

theorem w150D6Samples0203Chunk01_first : w150D6Samples0203Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0203Chunk01_second : w150D6Samples0203Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0203Chunk01_third : w150D6Samples0203Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0203Chunk01_fourth : w150D6Samples0203Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0203Chunk01_fifth : w150D6Samples0203Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0203 : List (SampleRow 6) :=
  w150D6Samples0203Chunk01

theorem w150D6Samples0203_first {row : SampleRow 6} (h : row ∈ w150D6Samples0203) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0203.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0203, List.all_append, Bool.and_self,
      w150D6Samples0203Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0203_second {row : SampleRow 6} (h : row ∈ w150D6Samples0203) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0203.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0203, List.all_append, Bool.and_self,
      w150D6Samples0203Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0203_third {row : SampleRow 6} (h : row ∈ w150D6Samples0203) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0203.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0203, List.all_append, Bool.and_self,
      w150D6Samples0203Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0203_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0203) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0203.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0203, List.all_append, Bool.and_self,
      w150D6Samples0203Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0203_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0203) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0203.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0203, List.all_append, Bool.and_self,
      w150D6Samples0203Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0204Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5988, 6504, 7104, 7620, 7956, 8028], 12⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 96307790⟩, ⟨58666714, 0⟩, ⟨106303798, 0⟩⟩⟩]

theorem w150D6Samples0204Chunk01_first : w150D6Samples0204Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0204Chunk01_second : w150D6Samples0204Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0204Chunk01_third : w150D6Samples0204Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0204Chunk01_fourth : w150D6Samples0204Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0204Chunk01_fifth : w150D6Samples0204Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0204 : List (SampleRow 6) :=
  w150D6Samples0204Chunk01

theorem w150D6Samples0204_first {row : SampleRow 6} (h : row ∈ w150D6Samples0204) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0204.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0204, List.all_append, Bool.and_self,
      w150D6Samples0204Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0204_second {row : SampleRow 6} (h : row ∈ w150D6Samples0204) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0204.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0204, List.all_append, Bool.and_self,
      w150D6Samples0204Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0204_third {row : SampleRow 6} (h : row ∈ w150D6Samples0204) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0204.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0204, List.all_append, Bool.and_self,
      w150D6Samples0204Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0204_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0204) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0204.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0204, List.all_append, Bool.and_self,
      w150D6Samples0204Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0204_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0204) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0204.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0204, List.all_append, Bool.and_self,
      w150D6Samples0204Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0205Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9132, 9696, 10536, 11460, 11952, 12024], 18⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 96307790⟩, ⟨58666714, 0⟩, ⟨106303798, 0⟩⟩⟩]

theorem w150D6Samples0205Chunk01_first : w150D6Samples0205Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0205Chunk01_second : w150D6Samples0205Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0205Chunk01_third : w150D6Samples0205Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0205Chunk01_fourth : w150D6Samples0205Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0205Chunk01_fifth : w150D6Samples0205Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0205 : List (SampleRow 6) :=
  w150D6Samples0205Chunk01

theorem w150D6Samples0205_first {row : SampleRow 6} (h : row ∈ w150D6Samples0205) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0205.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0205, List.all_append, Bool.and_self,
      w150D6Samples0205Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0205_second {row : SampleRow 6} (h : row ∈ w150D6Samples0205) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0205.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0205, List.all_append, Bool.and_self,
      w150D6Samples0205Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0205_third {row : SampleRow 6} (h : row ∈ w150D6Samples0205) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0205.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0205, List.all_append, Bool.and_self,
      w150D6Samples0205Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0205_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0205) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0205.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0205, List.all_append, Bool.and_self,
      w150D6Samples0205Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0205_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0205) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0205.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0205, List.all_append, Bool.and_self,
      w150D6Samples0205Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
