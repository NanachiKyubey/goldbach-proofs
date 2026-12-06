import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0217Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10368, 10664, 11256, 12904, 13320, 13488], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 91077022⟩, ⟨82666744, 0⟩, ⟨98647364, 0⟩⟩⟩]

theorem w150D6Samples0217Chunk01_first : w150D6Samples0217Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0217Chunk01_second : w150D6Samples0217Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0217Chunk01_third : w150D6Samples0217Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0217Chunk01_fourth : w150D6Samples0217Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0217Chunk01_fifth : w150D6Samples0217Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0217 : List (SampleRow 6) :=
  w150D6Samples0217Chunk01

theorem w150D6Samples0217_first {row : SampleRow 6} (h : row ∈ w150D6Samples0217) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0217.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0217, List.all_append, Bool.and_self,
      w150D6Samples0217Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0217_second {row : SampleRow 6} (h : row ∈ w150D6Samples0217) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0217.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0217, List.all_append, Bool.and_self,
      w150D6Samples0217Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0217_third {row : SampleRow 6} (h : row ∈ w150D6Samples0217) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0217.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0217, List.all_append, Bool.and_self,
      w150D6Samples0217Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0217_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0217) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0217.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0217, List.all_append, Bool.and_self,
      w150D6Samples0217Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0217_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0217) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0217.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0217, List.all_append, Bool.and_self,
      w150D6Samples0217Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0218Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7376, 8500, 9820, 10520, 10600, 10784], 16⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 101538560⟩, ⟨192000078, 0⟩, ⟨262678134, 0⟩⟩⟩]

theorem w150D6Samples0218Chunk01_first : w150D6Samples0218Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0218Chunk01_second : w150D6Samples0218Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0218Chunk01_third : w150D6Samples0218Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0218Chunk01_fourth : w150D6Samples0218Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0218Chunk01_fifth : w150D6Samples0218Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0218 : List (SampleRow 6) :=
  w150D6Samples0218Chunk01

theorem w150D6Samples0218_first {row : SampleRow 6} (h : row ∈ w150D6Samples0218) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0218.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0218, List.all_append, Bool.and_self,
      w150D6Samples0218Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0218_second {row : SampleRow 6} (h : row ∈ w150D6Samples0218) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0218.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0218, List.all_append, Bool.and_self,
      w150D6Samples0218Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0218_third {row : SampleRow 6} (h : row ∈ w150D6Samples0218) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0218.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0218, List.all_append, Bool.and_self,
      w150D6Samples0218Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0218_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0218) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0218.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0218, List.all_append, Bool.and_self,
      w150D6Samples0218Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0218_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0218) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0218.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0218, List.all_append, Bool.and_self,
      w150D6Samples0218Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0219Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12700, 14054, 15562, 16436, 17320, 17528], 26⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 96307790⟩, ⟨58666744, 0⟩, ⟨103122364, 0⟩⟩⟩]

theorem w150D6Samples0219Chunk01_first : w150D6Samples0219Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0219Chunk01_second : w150D6Samples0219Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0219Chunk01_third : w150D6Samples0219Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0219Chunk01_fourth : w150D6Samples0219Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0219Chunk01_fifth : w150D6Samples0219Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0219 : List (SampleRow 6) :=
  w150D6Samples0219Chunk01

theorem w150D6Samples0219_first {row : SampleRow 6} (h : row ∈ w150D6Samples0219) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0219.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0219, List.all_append, Bool.and_self,
      w150D6Samples0219Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0219_second {row : SampleRow 6} (h : row ∈ w150D6Samples0219) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0219.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0219, List.all_append, Bool.and_self,
      w150D6Samples0219Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0219_third {row : SampleRow 6} (h : row ∈ w150D6Samples0219) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0219.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0219, List.all_append, Bool.and_self,
      w150D6Samples0219Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0219_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0219) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0219.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0219, List.all_append, Bool.and_self,
      w150D6Samples0219Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0219_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0219) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0219.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0219, List.all_append, Bool.and_self,
      w150D6Samples0219Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0220Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10440, 11304, 12432, 13296, 13968, 14160], 21⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 96307790⟩, ⟨58666744, 0⟩, ⟨101936254, 0⟩⟩⟩]

theorem w150D6Samples0220Chunk01_first : w150D6Samples0220Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0220Chunk01_second : w150D6Samples0220Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0220Chunk01_third : w150D6Samples0220Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0220Chunk01_fourth : w150D6Samples0220Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0220Chunk01_fifth : w150D6Samples0220Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0220 : List (SampleRow 6) :=
  w150D6Samples0220Chunk01

theorem w150D6Samples0220_first {row : SampleRow 6} (h : row ∈ w150D6Samples0220) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0220.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0220, List.all_append, Bool.and_self,
      w150D6Samples0220Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0220_second {row : SampleRow 6} (h : row ∈ w150D6Samples0220) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0220.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0220, List.all_append, Bool.and_self,
      w150D6Samples0220Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0220_third {row : SampleRow 6} (h : row ∈ w150D6Samples0220) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0220.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0220, List.all_append, Bool.and_self,
      w150D6Samples0220Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0220_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0220) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0220.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0220, List.all_append, Bool.and_self,
      w150D6Samples0220Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0220_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0220) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0220.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0220, List.all_append, Bool.and_self,
      w150D6Samples0220Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0221Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12108, 12840, 14064, 15228, 15984, 16176], 24⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 96307790⟩, ⟨58666744, 0⟩, ⟨103122364, 0⟩⟩⟩]

theorem w150D6Samples0221Chunk01_first : w150D6Samples0221Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0221Chunk01_second : w150D6Samples0221Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0221Chunk01_third : w150D6Samples0221Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0221Chunk01_fourth : w150D6Samples0221Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0221Chunk01_fifth : w150D6Samples0221Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0221 : List (SampleRow 6) :=
  w150D6Samples0221Chunk01

theorem w150D6Samples0221_first {row : SampleRow 6} (h : row ∈ w150D6Samples0221) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0221.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0221, List.all_append, Bool.and_self,
      w150D6Samples0221Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0221_second {row : SampleRow 6} (h : row ∈ w150D6Samples0221) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0221.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0221, List.all_append, Bool.and_self,
      w150D6Samples0221Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0221_third {row : SampleRow 6} (h : row ∈ w150D6Samples0221) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0221.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0221, List.all_append, Bool.and_self,
      w150D6Samples0221Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0221_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0221) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0221.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0221, List.all_append, Bool.and_self,
      w150D6Samples0221Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0221_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0221) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0221.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0221, List.all_append, Bool.and_self,
      w150D6Samples0221Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0222Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4620, 4880, 6560, 6580, 6620, 6740], 10⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 106769328⟩, ⟨168000078, 0⟩, ⟨267153134, 0⟩⟩⟩]

theorem w150D6Samples0222Chunk01_first : w150D6Samples0222Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0222Chunk01_second : w150D6Samples0222Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0222Chunk01_third : w150D6Samples0222Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0222Chunk01_fourth : w150D6Samples0222Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0222Chunk01_fifth : w150D6Samples0222Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0222 : List (SampleRow 6) :=
  w150D6Samples0222Chunk01

theorem w150D6Samples0222_first {row : SampleRow 6} (h : row ∈ w150D6Samples0222) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0222.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0222, List.all_append, Bool.and_self,
      w150D6Samples0222Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0222_second {row : SampleRow 6} (h : row ∈ w150D6Samples0222) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0222.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0222, List.all_append, Bool.and_self,
      w150D6Samples0222Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0222_third {row : SampleRow 6} (h : row ∈ w150D6Samples0222) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0222.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0222, List.all_append, Bool.and_self,
      w150D6Samples0222Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0222_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0222) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0222.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0222, List.all_append, Bool.and_self,
      w150D6Samples0222Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0222_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0222) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0222.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0222, List.all_append, Bool.and_self,
      w150D6Samples0222Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
