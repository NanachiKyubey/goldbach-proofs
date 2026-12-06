import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0407Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7134, 8234, 8822, 9116, 10231, 10463], 15⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨77333466, 0⟩, ⟨88787132, 0⟩⟩⟩]

theorem w150D6Samples0407Chunk01_first : w150D6Samples0407Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0407Chunk01_second : w150D6Samples0407Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0407Chunk01_third : w150D6Samples0407Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0407Chunk01_fourth : w150D6Samples0407Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0407Chunk01_fifth : w150D6Samples0407Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0407 : List (SampleRow 6) :=
  w150D6Samples0407Chunk01

theorem w150D6Samples0407_first {row : SampleRow 6} (h : row ∈ w150D6Samples0407) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0407.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0407, List.all_append, Bool.and_self,
      w150D6Samples0407Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0407_second {row : SampleRow 6} (h : row ∈ w150D6Samples0407) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0407.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0407, List.all_append, Bool.and_self,
      w150D6Samples0407Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0407_third {row : SampleRow 6} (h : row ∈ w150D6Samples0407) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0407.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0407, List.all_append, Bool.and_self,
      w150D6Samples0407Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0407_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0407) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0407.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0407, List.all_append, Bool.and_self,
      w150D6Samples0407Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0407_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0407) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0407.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0407, List.all_append, Bool.and_self,
      w150D6Samples0407Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0408Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5766, 6418, 7006, 7332, 8144, 8534], 12⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨77333466, 0⟩, ⟨88787132, 0⟩⟩⟩]

theorem w150D6Samples0408Chunk01_first : w150D6Samples0408Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0408Chunk01_second : w150D6Samples0408Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0408Chunk01_third : w150D6Samples0408Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0408Chunk01_fourth : w150D6Samples0408Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0408Chunk01_fifth : w150D6Samples0408Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0408 : List (SampleRow 6) :=
  w150D6Samples0408Chunk01

theorem w150D6Samples0408_first {row : SampleRow 6} (h : row ∈ w150D6Samples0408) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0408.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0408, List.all_append, Bool.and_self,
      w150D6Samples0408Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0408_second {row : SampleRow 6} (h : row ∈ w150D6Samples0408) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0408.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0408, List.all_append, Bool.and_self,
      w150D6Samples0408Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0408_third {row : SampleRow 6} (h : row ∈ w150D6Samples0408) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0408.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0408, List.all_append, Bool.and_self,
      w150D6Samples0408Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0408_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0408) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0408.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0408, List.all_append, Bool.and_self,
      w150D6Samples0408Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0408_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0408) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0408.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0408, List.all_append, Bool.and_self,
      w150D6Samples0408Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0409Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6780, 7412, 8240, 8264, 9488, 10216], 14⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨77333466, 0⟩, ⟨88787132, 0⟩⟩⟩]

theorem w150D6Samples0409Chunk01_first : w150D6Samples0409Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0409Chunk01_second : w150D6Samples0409Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0409Chunk01_third : w150D6Samples0409Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0409Chunk01_fourth : w150D6Samples0409Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0409Chunk01_fifth : w150D6Samples0409Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0409 : List (SampleRow 6) :=
  w150D6Samples0409Chunk01

theorem w150D6Samples0409_first {row : SampleRow 6} (h : row ∈ w150D6Samples0409) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0409.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0409, List.all_append, Bool.and_self,
      w150D6Samples0409Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0409_second {row : SampleRow 6} (h : row ∈ w150D6Samples0409) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0409.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0409, List.all_append, Bool.and_self,
      w150D6Samples0409Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0409_third {row : SampleRow 6} (h : row ∈ w150D6Samples0409) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0409.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0409, List.all_append, Bool.and_self,
      w150D6Samples0409Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0409_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0409) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0409.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0409, List.all_append, Bool.and_self,
      w150D6Samples0409Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0409_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0409) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0409.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0409, List.all_append, Bool.and_self,
      w150D6Samples0409Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0410Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6890, 7820, 7840, 7856, 9480, 10514], 14⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨77333466, 0⟩, ⟨88787132, 0⟩⟩⟩]

theorem w150D6Samples0410Chunk01_first : w150D6Samples0410Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0410Chunk01_second : w150D6Samples0410Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0410Chunk01_third : w150D6Samples0410Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0410Chunk01_fourth : w150D6Samples0410Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0410Chunk01_fifth : w150D6Samples0410Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0410 : List (SampleRow 6) :=
  w150D6Samples0410Chunk01

theorem w150D6Samples0410_first {row : SampleRow 6} (h : row ∈ w150D6Samples0410) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0410.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0410, List.all_append, Bool.and_self,
      w150D6Samples0410Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0410_second {row : SampleRow 6} (h : row ∈ w150D6Samples0410) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0410.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0410, List.all_append, Bool.and_self,
      w150D6Samples0410Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0410_third {row : SampleRow 6} (h : row ∈ w150D6Samples0410) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0410.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0410, List.all_append, Bool.and_self,
      w150D6Samples0410Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0410_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0410) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0410.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0410, List.all_append, Bool.and_self,
      w150D6Samples0410Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0410_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0410) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0410.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0410, List.all_append, Bool.and_self,
      w150D6Samples0410Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0411Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9625, 10116, 10970, 12743, 13568, 14978], 20⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨92000134, 0⟩, ⟨98856362, 0⟩⟩⟩]

theorem w150D6Samples0411Chunk01_first : w150D6Samples0411Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0411Chunk01_second : w150D6Samples0411Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0411Chunk01_third : w150D6Samples0411Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0411Chunk01_fourth : w150D6Samples0411Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0411Chunk01_fifth : w150D6Samples0411Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0411 : List (SampleRow 6) :=
  w150D6Samples0411Chunk01

theorem w150D6Samples0411_first {row : SampleRow 6} (h : row ∈ w150D6Samples0411) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0411.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0411, List.all_append, Bool.and_self,
      w150D6Samples0411Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0411_second {row : SampleRow 6} (h : row ∈ w150D6Samples0411) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0411.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0411, List.all_append, Bool.and_self,
      w150D6Samples0411Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0411_third {row : SampleRow 6} (h : row ∈ w150D6Samples0411) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0411.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0411, List.all_append, Bool.and_self,
      w150D6Samples0411Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0411_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0411) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0411.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0411, List.all_append, Bool.and_self,
      w150D6Samples0411Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0411_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0411) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0411.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0411, List.all_append, Bool.and_self,
      w150D6Samples0411Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0412Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9248, 9534, 10106, 12250, 13052, 14210], 19⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨92000134, 0⟩, ⟨98856362, 0⟩⟩⟩]

theorem w150D6Samples0412Chunk01_first : w150D6Samples0412Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0412Chunk01_second : w150D6Samples0412Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0412Chunk01_third : w150D6Samples0412Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0412Chunk01_fourth : w150D6Samples0412Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0412Chunk01_fifth : w150D6Samples0412Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0412 : List (SampleRow 6) :=
  w150D6Samples0412Chunk01

theorem w150D6Samples0412_first {row : SampleRow 6} (h : row ∈ w150D6Samples0412) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0412.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0412, List.all_append, Bool.and_self,
      w150D6Samples0412Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0412_second {row : SampleRow 6} (h : row ∈ w150D6Samples0412) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0412.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0412, List.all_append, Bool.and_self,
      w150D6Samples0412Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0412_third {row : SampleRow 6} (h : row ∈ w150D6Samples0412) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0412.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0412, List.all_append, Bool.and_self,
      w150D6Samples0412Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0412_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0412) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0412.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0412, List.all_append, Bool.and_self,
      w150D6Samples0412Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0412_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0412) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0412.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0412, List.all_append, Bool.and_self,
      w150D6Samples0412Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
