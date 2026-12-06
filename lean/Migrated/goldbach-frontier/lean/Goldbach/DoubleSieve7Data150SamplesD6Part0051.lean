import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0194Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2804, 2855, 2957, 3212, 3586, 6186], 6⟩, ⟨⟨0, 65769338⟩, ⟨0, 144000000⟩, ⟨0, 29179580⟩, ⟨214000110, 0⟩, ⟨89811466, 0⟩⟩⟩]

theorem w150D6Samples0194Chunk01_first : w150D6Samples0194Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk01_second : w150D6Samples0194Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk01_third : w150D6Samples0194Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk01_fourth : w150D6Samples0194Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk01_fifth : w150D6Samples0194Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0194Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3277, 3328, 3481, 3617, 4297, 7200], 7⟩, ⟨⟨0, 64846258⟩, ⟨0, 144000000⟩, ⟨0, 8871888⟩, ⟨195333442, 0⟩, ⟨70762750, 0⟩⟩⟩]

theorem w150D6Samples0194Chunk02_first : w150D6Samples0194Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk02_second : w150D6Samples0194Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk02_third : w150D6Samples0194Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk02_fourth : w150D6Samples0194Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk02_fifth : w150D6Samples0194Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0194Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3311, 3362, 3413, 3549, 4365, 7200], 7⟩, ⟨⟨0, 64384718⟩, ⟨0, 144000000⟩, ⟨1281958, 0⟩, ⟨186000108, 0⟩, ⟨61238392, 0⟩⟩⟩]

theorem w150D6Samples0194Chunk03_first : w150D6Samples0194Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk03_second : w150D6Samples0194Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk03_third : w150D6Samples0194Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk03_fourth : w150D6Samples0194Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0194Chunk03_fifth : w150D6Samples0194Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0194 : List (SampleRow 6) :=
  w150D6Samples0194Chunk01 ++ w150D6Samples0194Chunk02 ++ w150D6Samples0194Chunk03

theorem w150D6Samples0194_first {row : SampleRow 6} (h : row ∈ w150D6Samples0194) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0194.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0194, List.all_append, Bool.and_self,
      w150D6Samples0194Chunk01_first, w150D6Samples0194Chunk02_first, w150D6Samples0194Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0194_second {row : SampleRow 6} (h : row ∈ w150D6Samples0194) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0194.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0194, List.all_append, Bool.and_self,
      w150D6Samples0194Chunk01_second, w150D6Samples0194Chunk02_second, w150D6Samples0194Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0194_third {row : SampleRow 6} (h : row ∈ w150D6Samples0194) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0194.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0194, List.all_append, Bool.and_self,
      w150D6Samples0194Chunk01_third, w150D6Samples0194Chunk02_third, w150D6Samples0194Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0194_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0194) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0194.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0194, List.all_append, Bool.and_self,
      w150D6Samples0194Chunk01_fourth, w150D6Samples0194Chunk02_fourth, w150D6Samples0194Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0194_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0194) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0194.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0194, List.all_append, Bool.and_self,
      w150D6Samples0194Chunk01_fifth, w150D6Samples0194Chunk02_fifth, w150D6Samples0194Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0195Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3226, 3277, 3379, 3855, 4161, 7302], 7⟩, ⟨⟨0, 46000108⟩, ⟨0, 96000000⟩, ⟨0, 2820604⟩, ⟨210000110, 0⟩, ⟨66990954, 0⟩⟩⟩]

theorem w150D6Samples0195Chunk01_first : w150D6Samples0195Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk01_second : w150D6Samples0195Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk01_third : w150D6Samples0195Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk01_fourth : w150D6Samples0195Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk01_fifth : w150D6Samples0195Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0195Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2770, 2838, 3042, 3144, 3348, 6458], 6⟩, ⟨⟨0, 19307806⟩, ⟨0, 48000000⟩, ⟨10153756, 0⟩, ⟨238666776, 0⟩, ⟨58411466, 0⟩⟩⟩]

theorem w150D6Samples0195Chunk02_first : w150D6Samples0195Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk02_second : w150D6Samples0195Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk02_third : w150D6Samples0195Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk02_fourth : w150D6Samples0195Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk02_fifth : w150D6Samples0195Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0195Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2821, 2889, 2991, 3093, 3297, 6509], 6⟩, ⟨⟨0, 19769346⟩, ⟨0, 48000000⟩, ⟨0, 90⟩, ⟨248000110, 0⟩, ⟨67935824, 0⟩⟩⟩]

theorem w150D6Samples0195Chunk03_first : w150D6Samples0195Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk03_second : w150D6Samples0195Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk03_third : w150D6Samples0195Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk03_fourth : w150D6Samples0195Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0195Chunk03_fifth : w150D6Samples0195Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0195 : List (SampleRow 6) :=
  w150D6Samples0195Chunk01 ++ w150D6Samples0195Chunk02 ++ w150D6Samples0195Chunk03

theorem w150D6Samples0195_first {row : SampleRow 6} (h : row ∈ w150D6Samples0195) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0195.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0195, List.all_append, Bool.and_self,
      w150D6Samples0195Chunk01_first, w150D6Samples0195Chunk02_first, w150D6Samples0195Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0195_second {row : SampleRow 6} (h : row ∈ w150D6Samples0195) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0195.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0195, List.all_append, Bool.and_self,
      w150D6Samples0195Chunk01_second, w150D6Samples0195Chunk02_second, w150D6Samples0195Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0195_third {row : SampleRow 6} (h : row ∈ w150D6Samples0195) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0195.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0195, List.all_append, Bool.and_self,
      w150D6Samples0195Chunk01_third, w150D6Samples0195Chunk02_third, w150D6Samples0195Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0195_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0195) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0195.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0195, List.all_append, Bool.and_self,
      w150D6Samples0195Chunk01_fourth, w150D6Samples0195Chunk02_fourth, w150D6Samples0195Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0195_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0195) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0195.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0195, List.all_append, Bool.and_self,
      w150D6Samples0195Chunk01_fifth, w150D6Samples0195Chunk02_fifth, w150D6Samples0195Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
