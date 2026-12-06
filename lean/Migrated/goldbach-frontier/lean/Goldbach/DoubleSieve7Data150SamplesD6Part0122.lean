import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0527Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9192, 10206, 12154, 13328, 13540, 13580], 20⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 90000080⟩, ⟨0, 65333244⟩, ⟨99973266, 0⟩⟩⟩]

theorem w150D6Samples0527Chunk01_first : w150D6Samples0527Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0527Chunk01_second : w150D6Samples0527Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0527Chunk01_third : w150D6Samples0527Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0527Chunk01_fourth : w150D6Samples0527Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0527Chunk01_fifth : w150D6Samples0527Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0527 : List (SampleRow 6) :=
  w150D6Samples0527Chunk01

theorem w150D6Samples0527_first {row : SampleRow 6} (h : row ∈ w150D6Samples0527) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0527.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0527, List.all_append, Bool.and_self,
      w150D6Samples0527Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0527_second {row : SampleRow 6} (h : row ∈ w150D6Samples0527) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0527.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0527, List.all_append, Bool.and_self,
      w150D6Samples0527Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0527_third {row : SampleRow 6} (h : row ∈ w150D6Samples0527) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0527.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0527, List.all_append, Bool.and_self,
      w150D6Samples0527Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0527_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0527) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0527.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0527, List.all_append, Bool.and_self,
      w150D6Samples0527Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0527_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0527) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0527.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0527, List.all_append, Bool.and_self,
      w150D6Samples0527Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0528Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2744, 2760, 3944, 3968, 4064, 4120], 6⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 375077004⟩, ⟨199111200, 0⟩, ⟨410877966, 0⟩⟩⟩]

theorem w150D6Samples0528Chunk01_first : w150D6Samples0528Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk01_second : w150D6Samples0528Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk01_third : w150D6Samples0528Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk01_fourth : w150D6Samples0528Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk01_fifth : w150D6Samples0528Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0528Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2752, 2792, 3952, 3968, 4064, 4072], 6⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 373077004⟩, ⟨187111200, 0⟩, ⟨411294846, 0⟩⟩⟩]

theorem w150D6Samples0528Chunk02_first : w150D6Samples0528Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk02_second : w150D6Samples0528Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk02_third : w150D6Samples0528Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk02_fourth : w150D6Samples0528Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk02_fifth : w150D6Samples0528Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0528Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3216, 3240, 4604, 4636, 4740, 4764], 7⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 230538542⟩, ⟨54888978, 0⟩, ⟨255842496, 0⟩⟩⟩]

theorem w150D6Samples0528Chunk03_first : w150D6Samples0528Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk03_second : w150D6Samples0528Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk03_third : w150D6Samples0528Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk03_fourth : w150D6Samples0528Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0528Chunk03_fifth : w150D6Samples0528Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0528 : List (SampleRow 6) :=
  w150D6Samples0528Chunk01 ++ w150D6Samples0528Chunk02 ++ w150D6Samples0528Chunk03

theorem w150D6Samples0528_first {row : SampleRow 6} (h : row ∈ w150D6Samples0528) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0528.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0528, List.all_append, Bool.and_self,
      w150D6Samples0528Chunk01_first, w150D6Samples0528Chunk02_first, w150D6Samples0528Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0528_second {row : SampleRow 6} (h : row ∈ w150D6Samples0528) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0528.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0528, List.all_append, Bool.and_self,
      w150D6Samples0528Chunk01_second, w150D6Samples0528Chunk02_second, w150D6Samples0528Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0528_third {row : SampleRow 6} (h : row ∈ w150D6Samples0528) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0528.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0528, List.all_append, Bool.and_self,
      w150D6Samples0528Chunk01_third, w150D6Samples0528Chunk02_third, w150D6Samples0528Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0528_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0528) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0528.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0528, List.all_append, Bool.and_self,
      w150D6Samples0528Chunk01_fourth, w150D6Samples0528Chunk02_fourth, w150D6Samples0528Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0528_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0528) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0528.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0528, List.all_append, Bool.and_self,
      w150D6Samples0528Chunk01_fifth, w150D6Samples0528Chunk02_fifth, w150D6Samples0528Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0529Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5518, 5538, 7884, 7996, 8122, 8142], 12⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 88000080⟩, ⟨0, 77333244⟩, ⟨100390146, 0⟩⟩⟩]

theorem w150D6Samples0529Chunk01_first : w150D6Samples0529Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0529Chunk01_second : w150D6Samples0529Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0529Chunk01_third : w150D6Samples0529Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0529Chunk01_fourth : w150D6Samples0529Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0529Chunk01_fifth : w150D6Samples0529Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0529Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2752, 2760, 3952, 3968, 4064, 4104], 6⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 373077004⟩, ⟨187111200, 0⟩, ⟨411294846, 0⟩⟩⟩]

theorem w150D6Samples0529Chunk02_first : w150D6Samples0529Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0529Chunk02_second : w150D6Samples0529Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0529Chunk02_third : w150D6Samples0529Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0529Chunk02_fourth : w150D6Samples0529Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0529Chunk02_fifth : w150D6Samples0529Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0529 : List (SampleRow 6) :=
  w150D6Samples0529Chunk01 ++ w150D6Samples0529Chunk02

theorem w150D6Samples0529_first {row : SampleRow 6} (h : row ∈ w150D6Samples0529) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0529.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0529, List.all_append, Bool.and_self,
      w150D6Samples0529Chunk01_first, w150D6Samples0529Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0529_second {row : SampleRow 6} (h : row ∈ w150D6Samples0529) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0529.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0529, List.all_append, Bool.and_self,
      w150D6Samples0529Chunk01_second, w150D6Samples0529Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0529_third {row : SampleRow 6} (h : row ∈ w150D6Samples0529) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0529.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0529, List.all_append, Bool.and_self,
      w150D6Samples0529Chunk01_third, w150D6Samples0529Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0529_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0529) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0529.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0529, List.all_append, Bool.and_self,
      w150D6Samples0529Chunk01_fourth, w150D6Samples0529Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0529_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0529) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0529.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0529, List.all_append, Bool.and_self,
      w150D6Samples0529Chunk01_fifth, w150D6Samples0529Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
