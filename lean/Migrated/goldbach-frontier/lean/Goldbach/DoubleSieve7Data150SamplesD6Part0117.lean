import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0502Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9288, 9348, 13080, 13320, 13468, 13496], 20⟩, ⟨⟨0, 192769312⟩, ⟨0, 116000000⟩, ⟨29538366, 0⟩, ⟨0, 91999940⟩, ⟨105884536, 0⟩⟩⟩]

theorem w150D6Samples0502Chunk01_first : w150D6Samples0502Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0502Chunk01_second : w150D6Samples0502Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0502Chunk01_third : w150D6Samples0502Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0502Chunk01_fourth : w150D6Samples0502Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0502Chunk01_fifth : w150D6Samples0502Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0502 : List (SampleRow 6) :=
  w150D6Samples0502Chunk01

theorem w150D6Samples0502_first {row : SampleRow 6} (h : row ∈ w150D6Samples0502) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0502.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0502, List.all_append, Bool.and_self,
      w150D6Samples0502Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0502_second {row : SampleRow 6} (h : row ∈ w150D6Samples0502) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0502.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0502, List.all_append, Bool.and_self,
      w150D6Samples0502Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0502_third {row : SampleRow 6} (h : row ∈ w150D6Samples0502) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0502.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0502, List.all_append, Bool.and_self,
      w150D6Samples0502Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0502_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0502) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0502.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0502, List.all_append, Bool.and_self,
      w150D6Samples0502Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0502_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0502) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0502.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0502, List.all_append, Bool.and_self,
      w150D6Samples0502Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0503Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2794, 2798, 3956, 3964, 4036, 4052], 6⟩, ⟨⟨0, 192769312⟩, ⟨0, 116000000⟩, ⟨20307594, 0⟩, ⟨180000060, 0⟩, ⟨423456760, 0⟩⟩⟩]

theorem w150D6Samples0503Chunk01_first : w150D6Samples0503Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0503Chunk01_second : w150D6Samples0503Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0503Chunk01_third : w150D6Samples0503Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0503Chunk01_fourth : w150D6Samples0503Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0503Chunk01_fifth : w150D6Samples0503Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0503 : List (SampleRow 6) :=
  w150D6Samples0503Chunk01

theorem w150D6Samples0503_first {row : SampleRow 6} (h : row ∈ w150D6Samples0503) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0503.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0503, List.all_append, Bool.and_self,
      w150D6Samples0503Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0503_second {row : SampleRow 6} (h : row ∈ w150D6Samples0503) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0503.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0503, List.all_append, Bool.and_self,
      w150D6Samples0503Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0503_third {row : SampleRow 6} (h : row ∈ w150D6Samples0503) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0503.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0503, List.all_append, Bool.and_self,
      w150D6Samples0503Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0503_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0503) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0503.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0503, List.all_append, Bool.and_self,
      w150D6Samples0503Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0503_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0503) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0503.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0503, List.all_append, Bool.and_self,
      w150D6Samples0503Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0504Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11024, 11942, 13618, 15920, 16176, 17720], 24⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102461628⟩, ⟨221555636, 0⟩, ⟨268585844, 0⟩⟩⟩]

theorem w150D6Samples0504Chunk01_first : w150D6Samples0504Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0504Chunk01_second : w150D6Samples0504Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0504Chunk01_third : w150D6Samples0504Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0504Chunk01_fourth : w150D6Samples0504Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0504Chunk01_fifth : w150D6Samples0504Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0504 : List (SampleRow 6) :=
  w150D6Samples0504Chunk01

theorem w150D6Samples0504_first {row : SampleRow 6} (h : row ∈ w150D6Samples0504) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0504.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0504, List.all_append, Bool.and_self,
      w150D6Samples0504Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0504_second {row : SampleRow 6} (h : row ∈ w150D6Samples0504) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0504.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0504, List.all_append, Bool.and_self,
      w150D6Samples0504Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0504_third {row : SampleRow 6} (h : row ∈ w150D6Samples0504) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0504.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0504, List.all_append, Bool.and_self,
      w150D6Samples0504Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0504_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0504) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0504.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0504, List.all_append, Bool.and_self,
      w150D6Samples0504Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0504_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0504) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0504.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0504, List.all_append, Bool.and_self,
      w150D6Samples0504Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0505Chunk01 : List (SampleRow 6) := [
  ⟨⟨![15224, 15937, 17363, 21320, 21584, 23772], 32⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 98692396⟩, ⟨92000080, 0⟩, ⟨112095032, 0⟩⟩⟩]

theorem w150D6Samples0505Chunk01_first : w150D6Samples0505Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0505Chunk01_second : w150D6Samples0505Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0505Chunk01_third : w150D6Samples0505Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0505Chunk01_fourth : w150D6Samples0505Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0505Chunk01_fifth : w150D6Samples0505Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0505 : List (SampleRow 6) :=
  w150D6Samples0505Chunk01

theorem w150D6Samples0505_first {row : SampleRow 6} (h : row ∈ w150D6Samples0505) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0505.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0505, List.all_append, Bool.and_self,
      w150D6Samples0505Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0505_second {row : SampleRow 6} (h : row ∈ w150D6Samples0505) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0505.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0505, List.all_append, Bool.and_self,
      w150D6Samples0505Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0505_third {row : SampleRow 6} (h : row ∈ w150D6Samples0505) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0505.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0505, List.all_append, Bool.and_self,
      w150D6Samples0505Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0505_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0505) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0505.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0505, List.all_append, Bool.and_self,
      w150D6Samples0505Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0505_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0505) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0505.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0505, List.all_append, Bool.and_self,
      w150D6Samples0505Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0506Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7336, 7376, 9684, 10600, 10784, 11820], 16⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 106230860⟩, ⟨351111192, 0⟩, ⟨425076656, 0⟩⟩⟩]

theorem w150D6Samples0506Chunk01_first : w150D6Samples0506Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0506Chunk01_second : w150D6Samples0506Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0506Chunk01_third : w150D6Samples0506Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0506Chunk01_fourth : w150D6Samples0506Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0506Chunk01_fifth : w150D6Samples0506Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0506 : List (SampleRow 6) :=
  w150D6Samples0506Chunk01

theorem w150D6Samples0506_first {row : SampleRow 6} (h : row ∈ w150D6Samples0506) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0506.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0506, List.all_append, Bool.and_self,
      w150D6Samples0506Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0506_second {row : SampleRow 6} (h : row ∈ w150D6Samples0506) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0506.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0506, List.all_append, Bool.and_self,
      w150D6Samples0506Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0506_third {row : SampleRow 6} (h : row ∈ w150D6Samples0506) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0506.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0506, List.all_append, Bool.and_self,
      w150D6Samples0506Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0506_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0506) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0506.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0506, List.all_append, Bool.and_self,
      w150D6Samples0506Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0506_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0506) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0506.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0506, List.all_append, Bool.and_self,
      w150D6Samples0506Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0507Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7376, 8162, 9654, 10600, 10784, 11024], 16⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨0, 92307782⟩, ⟨209555636, 0⟩, ⟨259672384, 0⟩⟩⟩]

theorem w150D6Samples0507Chunk01_first : w150D6Samples0507Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0507Chunk01_second : w150D6Samples0507Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0507Chunk01_third : w150D6Samples0507Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0507Chunk01_fourth : w150D6Samples0507Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0507Chunk01_fifth : w150D6Samples0507Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0507 : List (SampleRow 6) :=
  w150D6Samples0507Chunk01

theorem w150D6Samples0507_first {row : SampleRow 6} (h : row ∈ w150D6Samples0507) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0507.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0507, List.all_append, Bool.and_self,
      w150D6Samples0507Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0507_second {row : SampleRow 6} (h : row ∈ w150D6Samples0507) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0507.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0507, List.all_append, Bool.and_self,
      w150D6Samples0507Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0507_third {row : SampleRow 6} (h : row ∈ w150D6Samples0507) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0507.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0507, List.all_append, Bool.and_self,
      w150D6Samples0507Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0507_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0507) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0507.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0507, List.all_append, Bool.and_self,
      w150D6Samples0507Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0507_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0507) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0507.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0507, List.all_append, Bool.and_self,
      w150D6Samples0507Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
