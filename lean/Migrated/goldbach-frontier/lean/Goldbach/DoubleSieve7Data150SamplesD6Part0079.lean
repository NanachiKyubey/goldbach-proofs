import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0343Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8964, 9540, 10596, 11352, 12132, 12216], 18⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 90230858⟩, ⟨63333458, 0⟩, ⟨102335828, 0⟩⟩⟩]

theorem w150D6Samples0343Chunk01_first : w150D6Samples0343Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0343Chunk01_second : w150D6Samples0343Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0343Chunk01_third : w150D6Samples0343Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0343Chunk01_fourth : w150D6Samples0343Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0343Chunk01_fifth : w150D6Samples0343Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0343 : List (SampleRow 6) :=
  w150D6Samples0343Chunk01

theorem w150D6Samples0343_first {row : SampleRow 6} (h : row ∈ w150D6Samples0343) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0343.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0343, List.all_append, Bool.and_self,
      w150D6Samples0343Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0343_second {row : SampleRow 6} (h : row ∈ w150D6Samples0343) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0343.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0343, List.all_append, Bool.and_self,
      w150D6Samples0343Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0343_third {row : SampleRow 6} (h : row ∈ w150D6Samples0343) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0343.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0343, List.all_append, Bool.and_self,
      w150D6Samples0343Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0343_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0343) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0343.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0343, List.all_append, Bool.and_self,
      w150D6Samples0343Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0343_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0343) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0343.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0343, List.all_append, Bool.and_self,
      w150D6Samples0343Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0344Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8092, 8172, 9724, 9804, 10784, 11024], 16⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 88538550⟩, ⟨50444570, 0⟩, ⟨97745228, 0⟩⟩⟩]

theorem w150D6Samples0344Chunk01_first : w150D6Samples0344Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0344Chunk01_second : w150D6Samples0344Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0344Chunk01_third : w150D6Samples0344Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0344Chunk01_fourth : w150D6Samples0344Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0344Chunk01_fifth : w150D6Samples0344Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0344 : List (SampleRow 6) :=
  w150D6Samples0344Chunk01

theorem w150D6Samples0344_first {row : SampleRow 6} (h : row ∈ w150D6Samples0344) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0344.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0344, List.all_append, Bool.and_self,
      w150D6Samples0344Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0344_second {row : SampleRow 6} (h : row ∈ w150D6Samples0344) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0344.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0344, List.all_append, Bool.and_self,
      w150D6Samples0344Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0344_third {row : SampleRow 6} (h : row ∈ w150D6Samples0344) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0344.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0344, List.all_append, Bool.and_self,
      w150D6Samples0344Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0344_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0344) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0344.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0344, List.all_append, Bool.and_self,
      w150D6Samples0344Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0344_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0344) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0344.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0344, List.all_append, Bool.and_self,
      w150D6Samples0344Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0345Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5540, 5580, 5600, 5640, 6740, 6900], 10⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 87692396⟩, ⟨44000126, 0⟩, ⟨95449928, 0⟩⟩⟩]

theorem w150D6Samples0345Chunk01_first : w150D6Samples0345Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0345Chunk01_second : w150D6Samples0345Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0345Chunk01_third : w150D6Samples0345Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0345Chunk01_fourth : w150D6Samples0345Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0345Chunk01_fifth : w150D6Samples0345Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0345 : List (SampleRow 6) :=
  w150D6Samples0345Chunk01

theorem w150D6Samples0345_first {row : SampleRow 6} (h : row ∈ w150D6Samples0345) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0345.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0345, List.all_append, Bool.and_self,
      w150D6Samples0345Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0345_second {row : SampleRow 6} (h : row ∈ w150D6Samples0345) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0345.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0345, List.all_append, Bool.and_self,
      w150D6Samples0345Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0345_third {row : SampleRow 6} (h : row ∈ w150D6Samples0345) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0345.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0345, List.all_append, Bool.and_self,
      w150D6Samples0345Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0345_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0345) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0345.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0345, List.all_append, Bool.and_self,
      w150D6Samples0345Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0345_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0345) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0345.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0345, List.all_append, Bool.and_self,
      w150D6Samples0345Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0346Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8104, 8264, 9784, 9816, 10784, 10848], 16⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92846242⟩, ⟨46666792, 0⟩, ⟨105336256, 0⟩⟩⟩]

theorem w150D6Samples0346Chunk01_first : w150D6Samples0346Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0346Chunk01_second : w150D6Samples0346Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0346Chunk01_third : w150D6Samples0346Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0346Chunk01_fourth : w150D6Samples0346Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0346Chunk01_fifth : w150D6Samples0346Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0346 : List (SampleRow 6) :=
  w150D6Samples0346Chunk01

theorem w150D6Samples0346_first {row : SampleRow 6} (h : row ∈ w150D6Samples0346) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0346.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0346, List.all_append, Bool.and_self,
      w150D6Samples0346Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0346_second {row : SampleRow 6} (h : row ∈ w150D6Samples0346) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0346.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0346, List.all_append, Bool.and_self,
      w150D6Samples0346Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0346_third {row : SampleRow 6} (h : row ∈ w150D6Samples0346) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0346.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0346, List.all_append, Bool.and_self,
      w150D6Samples0346Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0346_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0346) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0346.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0346, List.all_append, Bool.and_self,
      w150D6Samples0346Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0346_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0346) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0346.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0346, List.all_append, Bool.and_self,
      w150D6Samples0346Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0347Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10190, 10294, 12178, 12282, 13472, 13584], 20⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92000088⟩, ⟨40222348, 0⟩, ⟨103040956, 0⟩⟩⟩]

theorem w150D6Samples0347Chunk01_first : w150D6Samples0347Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0347Chunk01_second : w150D6Samples0347Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0347Chunk01_third : w150D6Samples0347Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0347Chunk01_fourth : w150D6Samples0347Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0347Chunk01_fifth : w150D6Samples0347Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0347 : List (SampleRow 6) :=
  w150D6Samples0347Chunk01

theorem w150D6Samples0347_first {row : SampleRow 6} (h : row ∈ w150D6Samples0347) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0347.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0347, List.all_append, Bool.and_self,
      w150D6Samples0347Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0347_second {row : SampleRow 6} (h : row ∈ w150D6Samples0347) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0347.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0347, List.all_append, Bool.and_self,
      w150D6Samples0347Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0347_third {row : SampleRow 6} (h : row ∈ w150D6Samples0347) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0347.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0347, List.all_append, Bool.and_self,
      w150D6Samples0347Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0347_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0347) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0347.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0347, List.all_append, Bool.and_self,
      w150D6Samples0347Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0347_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0347) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0347.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0347, List.all_append, Bool.and_self,
      w150D6Samples0347Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0348Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8200, 8232, 9688, 9848, 10784, 10848], 16⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92846242⟩, ⟨46666792, 0⟩, ⟨105336256, 0⟩⟩⟩]

theorem w150D6Samples0348Chunk01_first : w150D6Samples0348Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0348Chunk01_second : w150D6Samples0348Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0348Chunk01_third : w150D6Samples0348Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0348Chunk01_fourth : w150D6Samples0348Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0348Chunk01_fifth : w150D6Samples0348Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0348 : List (SampleRow 6) :=
  w150D6Samples0348Chunk01

theorem w150D6Samples0348_first {row : SampleRow 6} (h : row ∈ w150D6Samples0348) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0348.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0348, List.all_append, Bool.and_self,
      w150D6Samples0348Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0348_second {row : SampleRow 6} (h : row ∈ w150D6Samples0348) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0348.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0348, List.all_append, Bool.and_self,
      w150D6Samples0348Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0348_third {row : SampleRow 6} (h : row ∈ w150D6Samples0348) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0348.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0348, List.all_append, Bool.and_self,
      w150D6Samples0348Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0348_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0348) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0348.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0348, List.all_append, Bool.and_self,
      w150D6Samples0348Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0348_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0348) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0348.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0348, List.all_append, Bool.and_self,
      w150D6Samples0348Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
