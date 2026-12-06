import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0397Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8479, 8855, 9598, 9878, 11591, 12799], 17⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨96000130, 0⟩, ⟨85923884, 0⟩⟩⟩]

theorem w150D6Samples0397Chunk01_first : w150D6Samples0397Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0397Chunk01_second : w150D6Samples0397Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0397Chunk01_third : w150D6Samples0397Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0397Chunk01_fourth : w150D6Samples0397Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0397Chunk01_fifth : w150D6Samples0397Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0397 : List (SampleRow 6) :=
  w150D6Samples0397Chunk01

theorem w150D6Samples0397_first {row : SampleRow 6} (h : row ∈ w150D6Samples0397) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0397.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0397, List.all_append, Bool.and_self,
      w150D6Samples0397Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0397_second {row : SampleRow 6} (h : row ∈ w150D6Samples0397) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0397.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0397, List.all_append, Bool.and_self,
      w150D6Samples0397Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0397_third {row : SampleRow 6} (h : row ∈ w150D6Samples0397) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0397.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0397, List.all_append, Bool.and_self,
      w150D6Samples0397Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0397_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0397) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0397.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0397, List.all_append, Bool.and_self,
      w150D6Samples0397Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0397_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0397) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0397.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0397, List.all_append, Bool.and_self,
      w150D6Samples0397Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0398Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9141, 9595, 9886, 10266, 12200, 13712], 18⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨96000130, 0⟩, ⟨85923884, 0⟩⟩⟩]

theorem w150D6Samples0398Chunk01_first : w150D6Samples0398Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0398Chunk01_second : w150D6Samples0398Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0398Chunk01_third : w150D6Samples0398Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0398Chunk01_fourth : w150D6Samples0398Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0398Chunk01_fifth : w150D6Samples0398Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0398 : List (SampleRow 6) :=
  w150D6Samples0398Chunk01

theorem w150D6Samples0398_first {row : SampleRow 6} (h : row ∈ w150D6Samples0398) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0398.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0398, List.all_append, Bool.and_self,
      w150D6Samples0398Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0398_second {row : SampleRow 6} (h : row ∈ w150D6Samples0398) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0398.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0398, List.all_append, Bool.and_self,
      w150D6Samples0398Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0398_third {row : SampleRow 6} (h : row ∈ w150D6Samples0398) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0398.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0398, List.all_append, Bool.and_self,
      w150D6Samples0398Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0398_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0398) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0398.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0398, List.all_append, Bool.and_self,
      w150D6Samples0398Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0398_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0398) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0398.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0398, List.all_append, Bool.and_self,
      w150D6Samples0398Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0399Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4764, 5342, 5546, 5920, 7163, 7265], 10⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨101333466, 0⟩, ⟨97424738, 0⟩⟩⟩]

theorem w150D6Samples0399Chunk01_first : w150D6Samples0399Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0399Chunk01_second : w150D6Samples0399Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0399Chunk01_third : w150D6Samples0399Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0399Chunk01_fourth : w150D6Samples0399Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0399Chunk01_fifth : w150D6Samples0399Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0399 : List (SampleRow 6) :=
  w150D6Samples0399Chunk01

theorem w150D6Samples0399_first {row : SampleRow 6} (h : row ∈ w150D6Samples0399) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0399.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0399, List.all_append, Bool.and_self,
      w150D6Samples0399Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0399_second {row : SampleRow 6} (h : row ∈ w150D6Samples0399) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0399.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0399, List.all_append, Bool.and_self,
      w150D6Samples0399Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0399_third {row : SampleRow 6} (h : row ∈ w150D6Samples0399) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0399.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0399, List.all_append, Bool.and_self,
      w150D6Samples0399Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0399_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0399) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0399.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0399, List.all_append, Bool.and_self,
      w150D6Samples0399Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0399_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0399) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0399.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0399, List.all_append, Bool.and_self,
      w150D6Samples0399Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0400Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11046, 11931, 12519, 14103, 15983, 17218], 23⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨101333466, 0⟩, ⟨97424738, 0⟩⟩⟩]

theorem w150D6Samples0400Chunk01_first : w150D6Samples0400Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0400Chunk01_second : w150D6Samples0400Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0400Chunk01_third : w150D6Samples0400Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0400Chunk01_fourth : w150D6Samples0400Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0400Chunk01_fifth : w150D6Samples0400Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0400 : List (SampleRow 6) :=
  w150D6Samples0400Chunk01

theorem w150D6Samples0400_first {row : SampleRow 6} (h : row ∈ w150D6Samples0400) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0400.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0400, List.all_append, Bool.and_self,
      w150D6Samples0400Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0400_second {row : SampleRow 6} (h : row ∈ w150D6Samples0400) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0400.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0400, List.all_append, Bool.and_self,
      w150D6Samples0400Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0400_third {row : SampleRow 6} (h : row ∈ w150D6Samples0400) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0400.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0400, List.all_append, Bool.and_self,
      w150D6Samples0400Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0400_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0400) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0400.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0400, List.all_append, Bool.and_self,
      w150D6Samples0400Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0400_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0400) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0400.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0400, List.all_append, Bool.and_self,
      w150D6Samples0400Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0401Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7231, 7707, 8013, 9186, 10719, 11144], 15⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨101333466, 0⟩, ⟨97424738, 0⟩⟩⟩]

theorem w150D6Samples0401Chunk01_first : w150D6Samples0401Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0401Chunk01_second : w150D6Samples0401Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0401Chunk01_third : w150D6Samples0401Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0401Chunk01_fourth : w150D6Samples0401Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0401Chunk01_fifth : w150D6Samples0401Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0401 : List (SampleRow 6) :=
  w150D6Samples0401Chunk01

theorem w150D6Samples0401_first {row : SampleRow 6} (h : row ∈ w150D6Samples0401) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0401.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0401, List.all_append, Bool.and_self,
      w150D6Samples0401Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0401_second {row : SampleRow 6} (h : row ∈ w150D6Samples0401) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0401.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0401, List.all_append, Bool.and_self,
      w150D6Samples0401Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0401_third {row : SampleRow 6} (h : row ∈ w150D6Samples0401) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0401.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0401, List.all_append, Bool.and_self,
      w150D6Samples0401Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0401_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0401) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0401.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0401, List.all_append, Bool.and_self,
      w150D6Samples0401Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0401_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0401) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0401.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0401, List.all_append, Bool.and_self,
      w150D6Samples0401Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0402Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9729, 10161, 11119, 12215, 13560, 15216], 20⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨101333466, 0⟩, ⟨97424738, 0⟩⟩⟩]

theorem w150D6Samples0402Chunk01_first : w150D6Samples0402Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0402Chunk01_second : w150D6Samples0402Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0402Chunk01_third : w150D6Samples0402Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0402Chunk01_fourth : w150D6Samples0402Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0402Chunk01_fifth : w150D6Samples0402Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0402 : List (SampleRow 6) :=
  w150D6Samples0402Chunk01

theorem w150D6Samples0402_first {row : SampleRow 6} (h : row ∈ w150D6Samples0402) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0402.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0402, List.all_append, Bool.and_self,
      w150D6Samples0402Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0402_second {row : SampleRow 6} (h : row ∈ w150D6Samples0402) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0402.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0402, List.all_append, Bool.and_self,
      w150D6Samples0402Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0402_third {row : SampleRow 6} (h : row ∈ w150D6Samples0402) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0402.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0402, List.all_append, Bool.and_self,
      w150D6Samples0402Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0402_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0402) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0402.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0402, List.all_append, Bool.and_self,
      w150D6Samples0402Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0402_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0402) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0402.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0402, List.all_append, Bool.and_self,
      w150D6Samples0402Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
