import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0337Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10884, 11522, 12606, 13788, 14832, 15568], 22⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 86769320⟩, ⟨73555680, 0⟩, ⟨97040100, 0⟩⟩⟩]

theorem w150D6Samples0337Chunk01_first : w150D6Samples0337Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0337Chunk01_second : w150D6Samples0337Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0337Chunk01_third : w150D6Samples0337Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0337Chunk01_fourth : w150D6Samples0337Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0337Chunk01_fifth : w150D6Samples0337Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0337 : List (SampleRow 6) :=
  w150D6Samples0337Chunk01

theorem w150D6Samples0337_first {row : SampleRow 6} (h : row ∈ w150D6Samples0337) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0337.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0337, List.all_append, Bool.and_self,
      w150D6Samples0337Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0337_second {row : SampleRow 6} (h : row ∈ w150D6Samples0337) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0337.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0337, List.all_append, Bool.and_self,
      w150D6Samples0337Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0337_third {row : SampleRow 6} (h : row ∈ w150D6Samples0337) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0337.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0337, List.all_append, Bool.and_self,
      w150D6Samples0337Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0337_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0337) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0337.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0337, List.all_append, Bool.and_self,
      w150D6Samples0337Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0337_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0337) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0337.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0337, List.all_append, Bool.and_self,
      w150D6Samples0337Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0338Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13132, 13658, 14710, 16692, 17524, 17884], 26⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 87615474⟩, ⟨80000124, 0⟩, ⟨99335400, 0⟩⟩⟩]

theorem w150D6Samples0338Chunk01_first : w150D6Samples0338Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0338Chunk01_second : w150D6Samples0338Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0338Chunk01_third : w150D6Samples0338Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0338Chunk01_fourth : w150D6Samples0338Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0338Chunk01_fifth : w150D6Samples0338Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0338 : List (SampleRow 6) :=
  w150D6Samples0338Chunk01

theorem w150D6Samples0338_first {row : SampleRow 6} (h : row ∈ w150D6Samples0338) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0338.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0338, List.all_append, Bool.and_self,
      w150D6Samples0338Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0338_second {row : SampleRow 6} (h : row ∈ w150D6Samples0338) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0338.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0338, List.all_append, Bool.and_self,
      w150D6Samples0338Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0338_third {row : SampleRow 6} (h : row ∈ w150D6Samples0338) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0338.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0338, List.all_append, Bool.and_self,
      w150D6Samples0338Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0338_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0338) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0338.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0338, List.all_append, Bool.and_self,
      w150D6Samples0338Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0338_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0338) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0338.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0338, List.all_append, Bool.and_self,
      w150D6Samples0338Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0339Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12210, 12286, 13834, 14654, 16184, 17232], 24⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85923166⟩, ⟨67111236, 0⟩, ⟨94744800, 0⟩⟩⟩]

theorem w150D6Samples0339Chunk01_first : w150D6Samples0339Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0339Chunk01_second : w150D6Samples0339Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0339Chunk01_third : w150D6Samples0339Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0339Chunk01_fourth : w150D6Samples0339Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0339Chunk01_fifth : w150D6Samples0339Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0339 : List (SampleRow 6) :=
  w150D6Samples0339Chunk01

theorem w150D6Samples0339_first {row : SampleRow 6} (h : row ∈ w150D6Samples0339) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0339.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0339, List.all_append, Bool.and_self,
      w150D6Samples0339Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0339_second {row : SampleRow 6} (h : row ∈ w150D6Samples0339) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0339.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0339, List.all_append, Bool.and_self,
      w150D6Samples0339Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0339_third {row : SampleRow 6} (h : row ∈ w150D6Samples0339) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0339.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0339, List.all_append, Bool.and_self,
      w150D6Samples0339Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0339_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0339) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0339.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0339, List.all_append, Bool.and_self,
      w150D6Samples0339Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0339_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0339) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0339.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0339, List.all_append, Bool.and_self,
      w150D6Samples0339Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0340Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10686, 10742, 10798, 11674, 13488, 14612], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85077012⟩, ⟨60666792, 0⟩, ⟨92449500, 0⟩⟩⟩]

theorem w150D6Samples0340Chunk01_first : w150D6Samples0340Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0340Chunk01_second : w150D6Samples0340Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0340Chunk01_third : w150D6Samples0340Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0340Chunk01_fourth : w150D6Samples0340Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0340Chunk01_fifth : w150D6Samples0340Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0340 : List (SampleRow 6) :=
  w150D6Samples0340Chunk01

theorem w150D6Samples0340_first {row : SampleRow 6} (h : row ∈ w150D6Samples0340) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0340.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0340, List.all_append, Bool.and_self,
      w150D6Samples0340Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0340_second {row : SampleRow 6} (h : row ∈ w150D6Samples0340) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0340.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0340, List.all_append, Bool.and_self,
      w150D6Samples0340Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0340_third {row : SampleRow 6} (h : row ∈ w150D6Samples0340) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0340.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0340, List.all_append, Bool.and_self,
      w150D6Samples0340Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0340_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0340) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0340.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0340, List.all_append, Bool.and_self,
      w150D6Samples0340Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0340_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0340) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0340.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0340, List.all_append, Bool.and_self,
      w150D6Samples0340Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0341Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8814, 9600, 10716, 11322, 12132, 12216], 18⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 90230858⟩, ⟨63333458, 0⟩, ⟨102335828, 0⟩⟩⟩]

theorem w150D6Samples0341Chunk01_first : w150D6Samples0341Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0341Chunk01_second : w150D6Samples0341Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0341Chunk01_third : w150D6Samples0341Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0341Chunk01_fourth : w150D6Samples0341Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0341Chunk01_fifth : w150D6Samples0341Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0341 : List (SampleRow 6) :=
  w150D6Samples0341Chunk01

theorem w150D6Samples0341_first {row : SampleRow 6} (h : row ∈ w150D6Samples0341) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0341.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0341, List.all_append, Bool.and_self,
      w150D6Samples0341Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0341_second {row : SampleRow 6} (h : row ∈ w150D6Samples0341) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0341.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0341, List.all_append, Bool.and_self,
      w150D6Samples0341Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0341_third {row : SampleRow 6} (h : row ∈ w150D6Samples0341) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0341.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0341, List.all_append, Bool.and_self,
      w150D6Samples0341Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0341_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0341) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0341.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0341, List.all_append, Bool.and_self,
      w150D6Samples0341Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0341_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0341) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0341.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0341, List.all_append, Bool.and_self,
      w150D6Samples0341Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0342Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13282, 14312, 15964, 16994, 18192, 18456], 27⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 89384704⟩, ⟨56889014, 0⟩, ⟨100040528, 0⟩⟩⟩]

theorem w150D6Samples0342Chunk01_first : w150D6Samples0342Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0342Chunk01_second : w150D6Samples0342Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0342Chunk01_third : w150D6Samples0342Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0342Chunk01_fourth : w150D6Samples0342Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0342Chunk01_fifth : w150D6Samples0342Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0342 : List (SampleRow 6) :=
  w150D6Samples0342Chunk01

theorem w150D6Samples0342_first {row : SampleRow 6} (h : row ∈ w150D6Samples0342) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0342.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0342, List.all_append, Bool.and_self,
      w150D6Samples0342Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0342_second {row : SampleRow 6} (h : row ∈ w150D6Samples0342) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0342.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0342, List.all_append, Bool.and_self,
      w150D6Samples0342Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0342_third {row : SampleRow 6} (h : row ∈ w150D6Samples0342) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0342.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0342, List.all_append, Bool.and_self,
      w150D6Samples0342Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0342_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0342) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0342.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0342, List.all_append, Bool.and_self,
      w150D6Samples0342Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0342_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0342) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0342.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0342, List.all_append, Bool.and_self,
      w150D6Samples0342Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
