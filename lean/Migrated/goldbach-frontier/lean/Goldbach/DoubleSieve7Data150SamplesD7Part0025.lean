import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0059Chunk01 : List (SampleRow 7) := [
  ⟨⟨![17773, 17977, 18147, 18402, 19405, 20119, 21377], 37⟩, ⟨⟨0, 367154168⟩, ⟨0, 528000000⟩, ⟨0, 204923332⟩, ⟨766666986, 0⟩, ⟨280261316, 0⟩⟩⟩]

theorem w150D7Samples0059Chunk01_first : w150D7Samples0059Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0059Chunk01_second : w150D7Samples0059Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0059Chunk01_third : w150D7Samples0059Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0059Chunk01_fourth : w150D7Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0059Chunk01_fifth : w150D7Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0059 : List (SampleRow 7) :=
  w150D7Samples0059Chunk01

theorem w150D7Samples0059_first {row : SampleRow 7} (h : row ∈ w150D7Samples0059) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0059.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0059, List.all_append, Bool.and_self,
      w150D7Samples0059Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0059_second {row : SampleRow 7} (h : row ∈ w150D7Samples0059) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0059.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0059, List.all_append, Bool.and_self,
      w150D7Samples0059Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0059_third {row : SampleRow 7} (h : row ∈ w150D7Samples0059) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0059.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0059, List.all_append, Bool.and_self,
      w150D7Samples0059Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0059_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0059) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0059.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0059, List.all_append, Bool.and_self,
      w150D7Samples0059Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0059_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0059) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0059.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0059, List.all_append, Bool.and_self,
      w150D7Samples0059Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0060Chunk01 : List (SampleRow 7) := [
  ⟨⟨![15255, 15459, 15629, 15986, 16955, 17465, 18451], 32⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

theorem w150D7Samples0060Chunk01_first : w150D7Samples0060Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0060Chunk01_second : w150D7Samples0060Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0060Chunk01_third : w150D7Samples0060Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0060Chunk01_fourth : w150D7Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0060Chunk01_fifth : w150D7Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0060 : List (SampleRow 7) :=
  w150D7Samples0060Chunk01

theorem w150D7Samples0060_first {row : SampleRow 7} (h : row ∈ w150D7Samples0060) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0060.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0060, List.all_append, Bool.and_self,
      w150D7Samples0060Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0060_second {row : SampleRow 7} (h : row ∈ w150D7Samples0060) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0060.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0060, List.all_append, Bool.and_self,
      w150D7Samples0060Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0060_third {row : SampleRow 7} (h : row ∈ w150D7Samples0060) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0060.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0060, List.all_append, Bool.and_self,
      w150D7Samples0060Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0060_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0060) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0060.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0060, List.all_append, Bool.and_self,
      w150D7Samples0060Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0060_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0060) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0060.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0060, List.all_append, Bool.and_self,
      w150D7Samples0060Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0061Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11352, 11556, 11777, 11879, 12848, 13154, 13834], 24⟩, ⟨⟨0, 317461860⟩, ⟨0, 432000000⟩, ⟨0, 150974612⟩, ⟨740000318, 0⟩, ⟨234674140, 0⟩⟩⟩]

theorem w150D7Samples0061Chunk01_first : w150D7Samples0061Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0061Chunk01_second : w150D7Samples0061Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0061Chunk01_third : w150D7Samples0061Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0061Chunk01_fourth : w150D7Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0061Chunk01_fifth : w150D7Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0061 : List (SampleRow 7) :=
  w150D7Samples0061Chunk01

theorem w150D7Samples0061_first {row : SampleRow 7} (h : row ∈ w150D7Samples0061) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0061.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0061, List.all_append, Bool.and_self,
      w150D7Samples0061Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0061_second {row : SampleRow 7} (h : row ∈ w150D7Samples0061) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0061.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0061, List.all_append, Bool.and_self,
      w150D7Samples0061Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0061_third {row : SampleRow 7} (h : row ∈ w150D7Samples0061) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0061.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0061, List.all_append, Bool.and_self,
      w150D7Samples0061Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0061_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0061) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0061.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0061, List.all_append, Bool.and_self,
      w150D7Samples0061Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0061_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0061) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0061.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0061, List.all_append, Bool.and_self,
      w150D7Samples0061Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0062Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14343, 14547, 14785, 15040, 15601, 16281, 17403], 30⟩, ⟨⟨0, 342308014⟩, ⟨0, 480000000⟩, ⟨0, 177948972⟩, ⟨753333652, 0⟩, ⟨257467728, 0⟩⟩⟩]

theorem w150D7Samples0062Chunk01_first : w150D7Samples0062Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0062Chunk01_second : w150D7Samples0062Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0062Chunk01_third : w150D7Samples0062Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0062Chunk01_fourth : w150D7Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0062Chunk01_fifth : w150D7Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0062 : List (SampleRow 7) :=
  w150D7Samples0062Chunk01

theorem w150D7Samples0062_first {row : SampleRow 7} (h : row ∈ w150D7Samples0062) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0062.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0062, List.all_append, Bool.and_self,
      w150D7Samples0062Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0062_second {row : SampleRow 7} (h : row ∈ w150D7Samples0062) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0062.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0062, List.all_append, Bool.and_self,
      w150D7Samples0062Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0062_third {row : SampleRow 7} (h : row ∈ w150D7Samples0062) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0062.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0062, List.all_append, Bool.and_self,
      w150D7Samples0062Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0062_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0062) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0062.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0062, List.all_append, Bool.and_self,
      w150D7Samples0062Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0062_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0062) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0062.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0062, List.all_append, Bool.and_self,
      w150D7Samples0062Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
