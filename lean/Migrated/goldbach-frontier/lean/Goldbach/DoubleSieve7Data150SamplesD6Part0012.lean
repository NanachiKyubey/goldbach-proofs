import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0053Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2801, 2918, 3635, 3752, 3856, 4638], 6⟩, ⟨⟨0, 148769338⟩, ⟨0, 240000000⟩, ⟨0, 73153940⟩, ⟨126444576, 0⟩, ⟨80781556, 0⟩⟩⟩]

theorem w150D6Samples0053Chunk01_first : w150D6Samples0053Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk01_second : w150D6Samples0053Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk01_third : w150D6Samples0053Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk01_fourth : w150D6Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk01_fifth : w150D6Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0053Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5360, 5549, 6608, 6674, 6859, 8550], 11⟩, ⟨⟨0, 148307798⟩, ⟨0, 240000000⟩, ⟨0, 63000094⟩, ⟨114444576, 0⟩, ⟨68770018, 0⟩⟩⟩]

theorem w150D6Samples0053Chunk02_first : w150D6Samples0053Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk02_second : w150D6Samples0053Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk02_third : w150D6Samples0053Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk02_fourth : w150D6Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk02_fifth : w150D6Samples0053Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0053Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3549, 3621, 4137, 4164, 4245, 5484], 7⟩, ⟨⟨0, 148307798⟩, ⟨0, 240000000⟩, ⟨0, 61538556⟩, ⟨110666798, 0⟩, ⟨65705060, 0⟩⟩⟩]

theorem w150D6Samples0053Chunk03_first : w150D6Samples0053Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk03_second : w150D6Samples0053Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk03_third : w150D6Samples0053Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk03_fourth : w150D6Samples0053Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0053Chunk03_fifth : w150D6Samples0053Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0053 : List (SampleRow 6) :=
  w150D6Samples0053Chunk01 ++ w150D6Samples0053Chunk02 ++ w150D6Samples0053Chunk03

theorem w150D6Samples0053_first {row : SampleRow 6} (h : row ∈ w150D6Samples0053) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0053.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0053, List.all_append, Bool.and_self,
      w150D6Samples0053Chunk01_first, w150D6Samples0053Chunk02_first, w150D6Samples0053Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0053_second {row : SampleRow 6} (h : row ∈ w150D6Samples0053) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0053.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0053, List.all_append, Bool.and_self,
      w150D6Samples0053Chunk01_second, w150D6Samples0053Chunk02_second, w150D6Samples0053Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0053_third {row : SampleRow 6} (h : row ∈ w150D6Samples0053) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0053.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0053, List.all_append, Bool.and_self,
      w150D6Samples0053Chunk01_third, w150D6Samples0053Chunk02_third, w150D6Samples0053Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0053_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0053) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0053.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0053, List.all_append, Bool.and_self,
      w150D6Samples0053Chunk01_fourth, w150D6Samples0053Chunk02_fourth, w150D6Samples0053Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0053_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0053) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0053.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0053, List.all_append, Bool.and_self,
      w150D6Samples0053Chunk01_fifth, w150D6Samples0053Chunk02_fifth, w150D6Samples0053Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0054Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5654, 6397, 6631, 7621, 7699, 9198], 12⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 79230862⟩, ⟨116222356, 0⟩, ⟨87767454, 0⟩⟩⟩]

theorem w150D6Samples0054Chunk01_first : w150D6Samples0054Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0054Chunk01_second : w150D6Samples0054Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0054Chunk01_third : w150D6Samples0054Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0054Chunk01_fourth : w150D6Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0054Chunk01_fifth : w150D6Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0054Chunk02 : List (SampleRow 6) := [
  ⟨⟨![7556, 8275, 9139, 10066, 10222, 12342], 16⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 77769324⟩, ⟨112444578, 0⟩, ⟨84702496, 0⟩⟩⟩]

theorem w150D6Samples0054Chunk02_first : w150D6Samples0054Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0054Chunk02_second : w150D6Samples0054Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0054Chunk02_third : w150D6Samples0054Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0054Chunk02_fourth : w150D6Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0054Chunk02_fifth : w150D6Samples0054Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0054 : List (SampleRow 6) :=
  w150D6Samples0054Chunk01 ++ w150D6Samples0054Chunk02

theorem w150D6Samples0054_first {row : SampleRow 6} (h : row ∈ w150D6Samples0054) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0054.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0054, List.all_append, Bool.and_self,
      w150D6Samples0054Chunk01_first, w150D6Samples0054Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0054_second {row : SampleRow 6} (h : row ∈ w150D6Samples0054) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0054.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0054, List.all_append, Bool.and_self,
      w150D6Samples0054Chunk01_second, w150D6Samples0054Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0054_third {row : SampleRow 6} (h : row ∈ w150D6Samples0054) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0054.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0054, List.all_append, Bool.and_self,
      w150D6Samples0054Chunk01_third, w150D6Samples0054Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0054_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0054) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0054.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0054, List.all_append, Bool.and_self,
      w150D6Samples0054Chunk01_fourth, w150D6Samples0054Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0054_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0054) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0054.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0054, List.all_append, Bool.and_self,
      w150D6Samples0054Chunk01_fifth, w150D6Samples0054Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
