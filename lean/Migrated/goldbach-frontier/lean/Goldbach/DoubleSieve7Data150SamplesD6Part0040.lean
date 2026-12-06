import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0176Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5002, 5104, 5359, 5410, 5682, 9443], 10⟩, ⟨⟨0, 75384716⟩, ⟨0, 192000000⟩, ⟨2153750, 0⟩, ⟨185333438, 0⟩, ⟨60202496, 0⟩⟩⟩]

theorem w150D6Samples0176Chunk01_first : w150D6Samples0176Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk01_second : w150D6Samples0176Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk01_third : w150D6Samples0176Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk01_fourth : w150D6Samples0176Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk01_fifth : w150D6Samples0176Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0176Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3042, 3144, 3195, 3280, 3348, 5591], 6⟩, ⟨⟨0, 74923176⟩, ⟨0, 192000000⟩, ⟨12307596, 0⟩, ⟨176000104, 0⟩, ⟨50678138, 0⟩⟩⟩]

theorem w150D6Samples0176Chunk02_first : w150D6Samples0176Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk02_second : w150D6Samples0176Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk02_third : w150D6Samples0176Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk02_fourth : w150D6Samples0176Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk02_fifth : w150D6Samples0176Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0176Chunk03 : List (SampleRow 6) := [
  ⟨⟨![5223, 5325, 5376, 5410, 5478, 9188], 10⟩, ⟨⟨0, 74461636⟩, ⟨0, 192000000⟩, ⟨22461442, 0⟩, ⟨166666770, 0⟩, ⟨41153780, 0⟩⟩⟩]

theorem w150D6Samples0176Chunk03_first : w150D6Samples0176Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk03_second : w150D6Samples0176Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk03_third : w150D6Samples0176Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk03_fourth : w150D6Samples0176Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk03_fifth : w150D6Samples0176Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0176Chunk04 : List (SampleRow 6) := [
  ⟨⟨![2787, 3025, 3127, 3178, 3433, 6050], 6⟩, ⟨⟨0, 57923186⟩, ⟨0, 144000000⟩, ⟨0, 22256504⟩, ⟨228000108, 0⟩, ⟨85003774, 0⟩⟩⟩]

theorem w150D6Samples0176Chunk04_first : w150D6Samples0176Chunk04.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk04_second : w150D6Samples0176Chunk04.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk04_third : w150D6Samples0176Chunk04.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk04_fourth : w150D6Samples0176Chunk04.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0176Chunk04_fifth : w150D6Samples0176Chunk04.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0176 : List (SampleRow 6) :=
  w150D6Samples0176Chunk01 ++ w150D6Samples0176Chunk02 ++ w150D6Samples0176Chunk03 ++ w150D6Samples0176Chunk04

theorem w150D6Samples0176_first {row : SampleRow 6} (h : row ∈ w150D6Samples0176) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0176.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0176, List.all_append, Bool.and_self,
      w150D6Samples0176Chunk01_first, w150D6Samples0176Chunk02_first, w150D6Samples0176Chunk03_first, w150D6Samples0176Chunk04_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0176_second {row : SampleRow 6} (h : row ∈ w150D6Samples0176) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0176.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0176, List.all_append, Bool.and_self,
      w150D6Samples0176Chunk01_second, w150D6Samples0176Chunk02_second, w150D6Samples0176Chunk03_second, w150D6Samples0176Chunk04_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0176_third {row : SampleRow 6} (h : row ∈ w150D6Samples0176) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0176.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0176, List.all_append, Bool.and_self,
      w150D6Samples0176Chunk01_third, w150D6Samples0176Chunk02_third, w150D6Samples0176Chunk03_third, w150D6Samples0176Chunk04_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0176_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0176) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0176.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0176, List.all_append, Bool.and_self,
      w150D6Samples0176Chunk01_fourth, w150D6Samples0176Chunk02_fourth, w150D6Samples0176Chunk03_fourth, w150D6Samples0176Chunk04_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0176_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0176) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0176.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0176, List.all_append, Bool.and_self,
      w150D6Samples0176Chunk01_fifth, w150D6Samples0176Chunk02_fifth, w150D6Samples0176Chunk03_fifth, w150D6Samples0176Chunk04_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
