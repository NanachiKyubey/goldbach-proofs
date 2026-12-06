import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0029Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8432, 9504, 10120, 10784, 18760], 16⟩, ⟨⟨0, 1230798⟩, ⟨0, 0⟩, ⟨615354, 0⟩, ⟨2666702, 0⟩, ⟨23231170, 0⟩⟩⟩]

theorem w150D5Samples0029Chunk01_first : w150D5Samples0029Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0029Chunk01_second : w150D5Samples0029Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0029Chunk01_third : w150D5Samples0029Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0029Chunk01_fourth : w150D5Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0029Chunk01_fifth : w150D5Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0029 : List (SampleRow 5) :=
  w150D5Samples0029Chunk01

theorem w150D5Samples0029_first {row : SampleRow 5} (h : row ∈ w150D5Samples0029) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0029.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0029, List.all_append, Bool.and_self,
      w150D5Samples0029Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0029_second {row : SampleRow 5} (h : row ∈ w150D5Samples0029) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0029.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0029, List.all_append, Bool.and_self,
      w150D5Samples0029Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0029_third {row : SampleRow 5} (h : row ∈ w150D5Samples0029) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0029.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0029, List.all_append, Bool.and_self,
      w150D5Samples0029Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0029_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0029) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0029.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0029, List.all_append, Bool.and_self,
      w150D5Samples0029Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0029_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0029) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0029.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0029, List.all_append, Bool.and_self,
      w150D5Samples0029Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0030Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5872, 7560, 7600, 8088, 14080], 12⟩, ⟨⟨2769202, 0⟩, ⟨0, 0⟩, ⟨2769200, 0⟩, ⟨2666702, 0⟩, ⟨30616210, 0⟩⟩⟩,
  ⟨⟨![5766, 6894, 7382, 8088, 15070], 12⟩, ⟨⟨7999970, 0⟩, ⟨0, 0⟩, ⟨7999968, 0⟩, ⟨18666702, 0⟩, ⟨26046978, 0⟩⟩⟩]

theorem w150D5Samples0030Chunk01_first : w150D5Samples0030Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0030Chunk01_second : w150D5Samples0030Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0030Chunk01_third : w150D5Samples0030Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0030Chunk01_fourth : w150D5Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0030Chunk01_fifth : w150D5Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0030 : List (SampleRow 5) :=
  w150D5Samples0030Chunk01

theorem w150D5Samples0030_first {row : SampleRow 5} (h : row ∈ w150D5Samples0030) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0030.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0030, List.all_append, Bool.and_self,
      w150D5Samples0030Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0030_second {row : SampleRow 5} (h : row ∈ w150D5Samples0030) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0030.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0030, List.all_append, Bool.and_self,
      w150D5Samples0030Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0030_third {row : SampleRow 5} (h : row ∈ w150D5Samples0030) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0030.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0030, List.all_append, Bool.and_self,
      w150D5Samples0030Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0030_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0030) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0030.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0030, List.all_append, Bool.and_self,
      w150D5Samples0030Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0030_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0030) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0030.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0030, List.all_append, Bool.and_self,
      w150D5Samples0030Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0031Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5056, 5252, 5644, 6744, 13304], 10⟩, ⟨⟨14615354, 0⟩, ⟨0, 0⟩, ⟨12769198, 0⟩, ⟨30666702, 0⟩, ⟨31147402, 0⟩⟩⟩,
  ⟨⟨![7710, 8376, 9556, 10784, 21174], 16⟩, ⟨⟨11999970, 0⟩, ⟨0, 0⟩, ⟨10153814, 0⟩, ⟨18666702, 0⟩, ⟨33432018, 0⟩⟩⟩]

theorem w150D5Samples0031Chunk01_first : w150D5Samples0031Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0031Chunk01_second : w150D5Samples0031Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0031Chunk01_third : w150D5Samples0031Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0031Chunk01_fourth : w150D5Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0031Chunk01_fifth : w150D5Samples0031Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0031 : List (SampleRow 5) :=
  w150D5Samples0031Chunk01

theorem w150D5Samples0031_first {row : SampleRow 5} (h : row ∈ w150D5Samples0031) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0031.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0031, List.all_append, Bool.and_self,
      w150D5Samples0031Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0031_second {row : SampleRow 5} (h : row ∈ w150D5Samples0031) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0031.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0031, List.all_append, Bool.and_self,
      w150D5Samples0031Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0031_third {row : SampleRow 5} (h : row ∈ w150D5Samples0031) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0031.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0031, List.all_append, Bool.and_self,
      w150D5Samples0031Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0031_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0031) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0031.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0031, List.all_append, Bool.and_self,
      w150D5Samples0031Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0031_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0031) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0031.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0031, List.all_append, Bool.and_self,
      w150D5Samples0031Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0032Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6194, 6630, 7536, 8088, 14752], 12⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨3230738, 0⟩, ⟨6666702, 0⟩, ⟨20946554, 0⟩⟩⟩]

theorem w150D5Samples0032Chunk01_first : w150D5Samples0032Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0032Chunk01_second : w150D5Samples0032Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0032Chunk01_third : w150D5Samples0032Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0032Chunk01_fourth : w150D5Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0032Chunk01_fifth : w150D5Samples0032Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0032 : List (SampleRow 5) :=
  w150D5Samples0032Chunk01

theorem w150D5Samples0032_first {row : SampleRow 5} (h : row ∈ w150D5Samples0032) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0032.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0032, List.all_append, Bool.and_self,
      w150D5Samples0032Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0032_second {row : SampleRow 5} (h : row ∈ w150D5Samples0032) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0032.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0032, List.all_append, Bool.and_self,
      w150D5Samples0032Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0032_third {row : SampleRow 5} (h : row ∈ w150D5Samples0032) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0032.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0032, List.all_append, Bool.and_self,
      w150D5Samples0032Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0032_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0032) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0032.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0032, List.all_append, Bool.and_self,
      w150D5Samples0032Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0032_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0032) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0032.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0032, List.all_append, Bool.and_self,
      w150D5Samples0032Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0033Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7954, 8946, 9982, 10784, 19934], 16⟩, ⟨⟨5384586, 0⟩, ⟨0, 0⟩, ⟨5384584, 0⟩, ⟨6666702, 0⟩, ⟨28331594, 0⟩⟩⟩]

theorem w150D5Samples0033Chunk01_first : w150D5Samples0033Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0033Chunk01_second : w150D5Samples0033Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0033Chunk01_third : w150D5Samples0033Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0033Chunk01_fourth : w150D5Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0033Chunk01_fifth : w150D5Samples0033Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0033 : List (SampleRow 5) :=
  w150D5Samples0033Chunk01

theorem w150D5Samples0033_first {row : SampleRow 5} (h : row ∈ w150D5Samples0033) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0033.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0033, List.all_append, Bool.and_self,
      w150D5Samples0033Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0033_second {row : SampleRow 5} (h : row ∈ w150D5Samples0033) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0033.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0033, List.all_append, Bool.and_self,
      w150D5Samples0033Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0033_third {row : SampleRow 5} (h : row ∈ w150D5Samples0033) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0033.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0033, List.all_append, Bool.and_self,
      w150D5Samples0033Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0033_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0033) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0033.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0033, List.all_append, Bool.and_self,
      w150D5Samples0033Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0033_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0033) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0033.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0033, List.all_append, Bool.and_self,
      w150D5Samples0033Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0034Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7930, 7978, 9970, 10784, 20938], 16⟩, ⟨⟨9384586, 0⟩, ⟨0, 0⟩, ⟨7538430, 0⟩, ⟨6666702, 0⟩, ⟨35716634, 0⟩⟩⟩,
  ⟨⟨![5604, 5752, 5826, 6744, 12074], 10⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨0, 1538492⟩, ⟨0, 5333298⟩, ⟨15846130, 0⟩⟩⟩]

theorem w150D5Samples0034Chunk01_first : w150D5Samples0034Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0034Chunk01_second : w150D5Samples0034Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0034Chunk01_third : w150D5Samples0034Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0034Chunk01_fourth : w150D5Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0034Chunk01_fifth : w150D5Samples0034Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0034 : List (SampleRow 5) :=
  w150D5Samples0034Chunk01

theorem w150D5Samples0034_first {row : SampleRow 5} (h : row ∈ w150D5Samples0034) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0034.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0034, List.all_append, Bool.and_self,
      w150D5Samples0034Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0034_second {row : SampleRow 5} (h : row ∈ w150D5Samples0034) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0034.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0034, List.all_append, Bool.and_self,
      w150D5Samples0034Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0034_third {row : SampleRow 5} (h : row ∈ w150D5Samples0034) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0034.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0034, List.all_append, Bool.and_self,
      w150D5Samples0034Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0034_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0034) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0034.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0034, List.all_append, Bool.and_self,
      w150D5Samples0034Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0034_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0034) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0034.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0034, List.all_append, Bool.and_self,
      w150D5Samples0034Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0035Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6568, 6884, 7102, 8088, 14558], 12⟩, ⟨⟨0, 1230798⟩, ⟨0, 0⟩, ⟨615354, 0⟩, ⟨0, 5333298⟩, ⟨23231170, 0⟩⟩⟩,
  ⟨⟨![6444, 6988, 7028, 8088, 14652], 12⟩, ⟨⟨2769202, 0⟩, ⟨0, 0⟩, ⟨2769200, 0⟩, ⟨0, 5333298⟩, ⟨30616210, 0⟩⟩⟩]

theorem w150D5Samples0035Chunk01_first : w150D5Samples0035Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0035Chunk01_second : w150D5Samples0035Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0035Chunk01_third : w150D5Samples0035Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0035Chunk01_fourth : w150D5Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0035Chunk01_fifth : w150D5Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0035 : List (SampleRow 5) :=
  w150D5Samples0035Chunk01

theorem w150D5Samples0035_first {row : SampleRow 5} (h : row ∈ w150D5Samples0035) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0035.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0035, List.all_append, Bool.and_self,
      w150D5Samples0035Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0035_second {row : SampleRow 5} (h : row ∈ w150D5Samples0035) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0035.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0035, List.all_append, Bool.and_self,
      w150D5Samples0035Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0035_third {row : SampleRow 5} (h : row ∈ w150D5Samples0035) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0035.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0035, List.all_append, Bool.and_self,
      w150D5Samples0035Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0035_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0035) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0035.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0035, List.all_append, Bool.and_self,
      w150D5Samples0035Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0035_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0035) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0035.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0035, List.all_append, Bool.and_self,
      w150D5Samples0035Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0036Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4464, 4484, 4504, 5392, 9956], 8⟩, ⟨⟨6769202, 0⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨0, 5333298⟩, ⟨38001250, 0⟩⟩⟩,
  ⟨⟨![6812, 7212, 8012, 9440, 18924], 14⟩, ⟨⟨0, 14000032⟩, ⟨0, 48000000⟩, ⟨0, 15846180⟩, ⟨38666702, 0⟩, ⟨31147402, 0⟩⟩⟩]

theorem w150D5Samples0036Chunk01_first : w150D5Samples0036Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0036Chunk01_second : w150D5Samples0036Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0036Chunk01_third : w150D5Samples0036Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0036Chunk01_fourth : w150D5Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0036Chunk01_fifth : w150D5Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0036 : List (SampleRow 5) :=
  w150D5Samples0036Chunk01

theorem w150D5Samples0036_first {row : SampleRow 5} (h : row ∈ w150D5Samples0036) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0036.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0036, List.all_append, Bool.and_self,
      w150D5Samples0036Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0036_second {row : SampleRow 5} (h : row ∈ w150D5Samples0036) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0036.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0036, List.all_append, Bool.and_self,
      w150D5Samples0036Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0036_third {row : SampleRow 5} (h : row ∈ w150D5Samples0036) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0036.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0036, List.all_append, Bool.and_self,
      w150D5Samples0036Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0036_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0036) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0036.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0036, List.all_append, Bool.and_self,
      w150D5Samples0036Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0036_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0036) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0036.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0036, List.all_append, Bool.and_self,
      w150D5Samples0036Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
