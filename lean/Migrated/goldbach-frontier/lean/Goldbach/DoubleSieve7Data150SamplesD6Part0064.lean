import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0259Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9718, 10754, 11986, 12650, 13324, 13568], 20⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 90230858⟩, ⟨63333428, 0⟩, ⟨99299738, 0⟩⟩⟩]

theorem w150D6Samples0259Chunk01_first : w150D6Samples0259Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0259Chunk01_second : w150D6Samples0259Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0259Chunk01_third : w150D6Samples0259Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0259Chunk01_fourth : w150D6Samples0259Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0259Chunk01_fifth : w150D6Samples0259Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0259 : List (SampleRow 6) :=
  w150D6Samples0259Chunk01

theorem w150D6Samples0259_first {row : SampleRow 6} (h : row ∈ w150D6Samples0259) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0259.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0259, List.all_append, Bool.and_self,
      w150D6Samples0259Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0259_second {row : SampleRow 6} (h : row ∈ w150D6Samples0259) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0259.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0259, List.all_append, Bool.and_self,
      w150D6Samples0259Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0259_third {row : SampleRow 6} (h : row ∈ w150D6Samples0259) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0259.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0259, List.all_append, Bool.and_self,
      w150D6Samples0259Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0259_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0259) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0259.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0259, List.all_append, Bool.and_self,
      w150D6Samples0259Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0259_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0259) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0259.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0259, List.all_append, Bool.and_self,
      w150D6Samples0259Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0260Chunk01 : List (SampleRow 6) := [
  ⟨⟨![14796, 16020, 17724, 18948, 19980, 20532], 30⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 89384704⟩, ⟨56888984, 0⟩, ⟨95818328, 0⟩⟩⟩]

theorem w150D6Samples0260Chunk01_first : w150D6Samples0260Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0260Chunk01_second : w150D6Samples0260Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0260Chunk01_third : w150D6Samples0260Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0260Chunk01_fourth : w150D6Samples0260Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0260Chunk01_fifth : w150D6Samples0260Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0260 : List (SampleRow 6) :=
  w150D6Samples0260Chunk01

theorem w150D6Samples0260_first {row : SampleRow 6} (h : row ∈ w150D6Samples0260) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0260.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0260, List.all_append, Bool.and_self,
      w150D6Samples0260Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0260_second {row : SampleRow 6} (h : row ∈ w150D6Samples0260) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0260.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0260, List.all_append, Bool.and_self,
      w150D6Samples0260Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0260_third {row : SampleRow 6} (h : row ∈ w150D6Samples0260) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0260.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0260, List.all_append, Bool.and_self,
      w150D6Samples0260Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0260_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0260) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0260.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0260, List.all_append, Bool.and_self,
      w150D6Samples0260Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0260_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0260) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0260.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0260, List.all_append, Bool.and_self,
      w150D6Samples0260Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0261Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9060, 9588, 10548, 11400, 11988, 12216], 18⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 90230858⟩, ⟨63333428, 0⟩, ⟨99299738, 0⟩⟩⟩]

theorem w150D6Samples0261Chunk01_first : w150D6Samples0261Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0261Chunk01_second : w150D6Samples0261Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0261Chunk01_third : w150D6Samples0261Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0261Chunk01_fourth : w150D6Samples0261Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0261Chunk01_fifth : w150D6Samples0261Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0261 : List (SampleRow 6) :=
  w150D6Samples0261Chunk01

theorem w150D6Samples0261_first {row : SampleRow 6} (h : row ∈ w150D6Samples0261) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0261.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0261, List.all_append, Bool.and_self,
      w150D6Samples0261Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0261_second {row : SampleRow 6} (h : row ∈ w150D6Samples0261) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0261.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0261, List.all_append, Bool.and_self,
      w150D6Samples0261Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0261_third {row : SampleRow 6} (h : row ∈ w150D6Samples0261) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0261.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0261, List.all_append, Bool.and_self,
      w150D6Samples0261Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0261_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0261) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0261.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0261, List.all_append, Bool.and_self,
      w150D6Samples0261Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0261_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0261) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0261.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0261, List.all_append, Bool.and_self,
      w150D6Samples0261Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0262Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8076, 8220, 9708, 9852, 10656, 11088], 16⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 88538550⟩, ⟨50444540, 0⟩, ⟨92336918, 0⟩⟩⟩]

theorem w150D6Samples0262Chunk01_first : w150D6Samples0262Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0262Chunk01_second : w150D6Samples0262Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0262Chunk01_third : w150D6Samples0262Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0262Chunk01_fourth : w150D6Samples0262Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0262Chunk01_fifth : w150D6Samples0262Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0262 : List (SampleRow 6) :=
  w150D6Samples0262Chunk01

theorem w150D6Samples0262_first {row : SampleRow 6} (h : row ∈ w150D6Samples0262) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0262.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0262, List.all_append, Bool.and_self,
      w150D6Samples0262Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0262_second {row : SampleRow 6} (h : row ∈ w150D6Samples0262) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0262.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0262, List.all_append, Bool.and_self,
      w150D6Samples0262Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0262_third {row : SampleRow 6} (h : row ∈ w150D6Samples0262) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0262.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0262, List.all_append, Bool.and_self,
      w150D6Samples0262Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0262_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0262) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0262.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0262, List.all_append, Bool.and_self,
      w150D6Samples0262Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0262_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0262) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0262.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0262, List.all_append, Bool.and_self,
      w150D6Samples0262Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0263Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5508, 5580, 5616, 5688, 6660, 6948], 10⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 87692396⟩, ⟨44000096, 0⟩, ⟨88855508, 0⟩⟩⟩]

theorem w150D6Samples0263Chunk01_first : w150D6Samples0263Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0263Chunk01_second : w150D6Samples0263Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0263Chunk01_third : w150D6Samples0263Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0263Chunk01_fourth : w150D6Samples0263Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0263Chunk01_fifth : w150D6Samples0263Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0263Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2760, 2912, 3944, 3952, 3968, 4064], 6⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 236846242⟩, ⟨182666762, 0⟩, ⟨260723242, 0⟩⟩⟩]

theorem w150D6Samples0263Chunk02_first : w150D6Samples0263Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0263Chunk02_second : w150D6Samples0263Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0263Chunk02_third : w150D6Samples0263Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0263Chunk02_fourth : w150D6Samples0263Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0263Chunk02_fifth : w150D6Samples0263Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0263 : List (SampleRow 6) :=
  w150D6Samples0263Chunk01 ++ w150D6Samples0263Chunk02

theorem w150D6Samples0263_first {row : SampleRow 6} (h : row ∈ w150D6Samples0263) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0263.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0263, List.all_append, Bool.and_self,
      w150D6Samples0263Chunk01_first, w150D6Samples0263Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0263_second {row : SampleRow 6} (h : row ∈ w150D6Samples0263) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0263.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0263, List.all_append, Bool.and_self,
      w150D6Samples0263Chunk01_second, w150D6Samples0263Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0263_third {row : SampleRow 6} (h : row ∈ w150D6Samples0263) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0263.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0263, List.all_append, Bool.and_self,
      w150D6Samples0263Chunk01_third, w150D6Samples0263Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0263_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0263) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0263.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0263, List.all_append, Bool.and_self,
      w150D6Samples0263Chunk01_fourth, w150D6Samples0263Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0263_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0263) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0263.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0263, List.all_append, Bool.and_self,
      w150D6Samples0263Chunk01_fifth, w150D6Samples0263Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
