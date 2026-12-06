import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0314Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6696, 6724, 6752, 6852, 8080, 8096], 12⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨25333440, 0⟩, ⟨115824696, 0⟩⟩⟩]

theorem w150D6Samples0314Chunk01_first : w150D6Samples0314Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0314Chunk01_second : w150D6Samples0314Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0314Chunk01_third : w150D6Samples0314Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0314Chunk01_fourth : w150D6Samples0314Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0314Chunk01_fifth : w150D6Samples0314Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0314 : List (SampleRow 6) :=
  w150D6Samples0314Chunk01

theorem w150D6Samples0314_first {row : SampleRow 6} (h : row ∈ w150D6Samples0314) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0314.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0314, List.all_append, Bool.and_self,
      w150D6Samples0314Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0314_second {row : SampleRow 6} (h : row ∈ w150D6Samples0314) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0314.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0314, List.all_append, Bool.and_self,
      w150D6Samples0314Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0314_third {row : SampleRow 6} (h : row ∈ w150D6Samples0314) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0314.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0314, List.all_append, Bool.and_self,
      w150D6Samples0314Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0314_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0314) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0314.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0314, List.all_append, Bool.and_self,
      w150D6Samples0314Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0314_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0314) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0314.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0314, List.all_append, Bool.and_self,
      w150D6Samples0314Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0315Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5598, 5606, 5654, 5662, 6728, 6752], 10⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨25333440, 0⟩, ⟨115824696, 0⟩⟩⟩]

theorem w150D6Samples0315Chunk01_first : w150D6Samples0315Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0315Chunk01_second : w150D6Samples0315Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0315Chunk01_third : w150D6Samples0315Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0315Chunk01_fourth : w150D6Samples0315Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0315Chunk01_fifth : w150D6Samples0315Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0315Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3373, 3377, 3379, 3383, 4036, 4052], 6⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨25333440, 0⟩, ⟨115824696, 0⟩⟩⟩]

theorem w150D6Samples0315Chunk02_first : w150D6Samples0315Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0315Chunk02_second : w150D6Samples0315Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0315Chunk02_third : w150D6Samples0315Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0315Chunk02_fourth : w150D6Samples0315Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0315Chunk02_fifth : w150D6Samples0315Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0315 : List (SampleRow 6) :=
  w150D6Samples0315Chunk01 ++ w150D6Samples0315Chunk02

theorem w150D6Samples0315_first {row : SampleRow 6} (h : row ∈ w150D6Samples0315) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0315.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0315, List.all_append, Bool.and_self,
      w150D6Samples0315Chunk01_first, w150D6Samples0315Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0315_second {row : SampleRow 6} (h : row ∈ w150D6Samples0315) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0315.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0315, List.all_append, Bool.and_self,
      w150D6Samples0315Chunk01_second, w150D6Samples0315Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0315_third {row : SampleRow 6} (h : row ∈ w150D6Samples0315) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0315.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0315, List.all_append, Bool.and_self,
      w150D6Samples0315Chunk01_third, w150D6Samples0315Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0315_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0315) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0315.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0315, List.all_append, Bool.and_self,
      w150D6Samples0315Chunk01_fourth, w150D6Samples0315Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0315_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0315) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0315.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0315, List.all_append, Bool.and_self,
      w150D6Samples0315Chunk01_fifth, w150D6Samples0315Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0316Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5096, 5240, 5312, 5800, 6740, 7812], 10⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 87384706⟩, ⟨122666790, 0⟩, ⟨93863600, 0⟩⟩⟩]

theorem w150D6Samples0316Chunk01_first : w150D6Samples0316Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0316Chunk01_second : w150D6Samples0316Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0316Chunk01_third : w150D6Samples0316Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0316Chunk01_fourth : w150D6Samples0316Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0316Chunk01_fifth : w150D6Samples0316Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0316 : List (SampleRow 6) :=
  w150D6Samples0316Chunk01

theorem w150D6Samples0316_first {row : SampleRow 6} (h : row ∈ w150D6Samples0316) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0316.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0316, List.all_append, Bool.and_self,
      w150D6Samples0316Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0316_second {row : SampleRow 6} (h : row ∈ w150D6Samples0316) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0316.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0316, List.all_append, Bool.and_self,
      w150D6Samples0316Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0316_third {row : SampleRow 6} (h : row ∈ w150D6Samples0316) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0316.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0316, List.all_append, Bool.and_self,
      w150D6Samples0316Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0316_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0316) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0316.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0316, List.all_append, Bool.and_self,
      w150D6Samples0316Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0316_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0316) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0316.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0316, List.all_append, Bool.and_self,
      w150D6Samples0316Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0317Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9284, 9612, 9776, 10080, 12132, 13916], 18⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 77230860⟩, ⟨110666790, 0⟩, ⟨83448216, 0⟩⟩⟩]

theorem w150D6Samples0317Chunk01_first : w150D6Samples0317Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0317Chunk01_second : w150D6Samples0317Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0317Chunk01_third : w150D6Samples0317Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0317Chunk01_fourth : w150D6Samples0317Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0317Chunk01_fifth : w150D6Samples0317Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0317 : List (SampleRow 6) :=
  w150D6Samples0317Chunk01

theorem w150D6Samples0317_first {row : SampleRow 6} (h : row ∈ w150D6Samples0317) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0317.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0317, List.all_append, Bool.and_self,
      w150D6Samples0317Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0317_second {row : SampleRow 6} (h : row ∈ w150D6Samples0317) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0317.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0317, List.all_append, Bool.and_self,
      w150D6Samples0317Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0317_third {row : SampleRow 6} (h : row ∈ w150D6Samples0317) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0317.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0317, List.all_append, Bool.and_self,
      w150D6Samples0317Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0317_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0317) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0317.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0317, List.all_append, Bool.and_self,
      w150D6Samples0317Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0317_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0317) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0317.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0317, List.all_append, Bool.and_self,
      w150D6Samples0317Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0318Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4652, 4836, 5956, 6140, 6740, 7676], 10⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 101000090⟩, ⟨124444568, 0⟩, ⟨109574712, 0⟩⟩⟩]

theorem w150D6Samples0318Chunk01_first : w150D6Samples0318Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0318Chunk01_second : w150D6Samples0318Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0318Chunk01_third : w150D6Samples0318Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0318Chunk01_fourth : w150D6Samples0318Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0318Chunk01_fifth : w150D6Samples0318Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0318 : List (SampleRow 6) :=
  w150D6Samples0318Chunk01

theorem w150D6Samples0318_first {row : SampleRow 6} (h : row ∈ w150D6Samples0318) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0318.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0318, List.all_append, Bool.and_self,
      w150D6Samples0318Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0318_second {row : SampleRow 6} (h : row ∈ w150D6Samples0318) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0318.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0318, List.all_append, Bool.and_self,
      w150D6Samples0318Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0318_third {row : SampleRow 6} (h : row ∈ w150D6Samples0318) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0318.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0318, List.all_append, Bool.and_self,
      w150D6Samples0318Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0318_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0318) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0318.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0318, List.all_append, Bool.and_self,
      w150D6Samples0318Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0318_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0318) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0318.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0318, List.all_append, Bool.and_self,
      w150D6Samples0318Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
