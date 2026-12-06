import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0118Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3657, 3667, 5290, 5418, 10768], 8⟩, ⟨⟨6769206, 0⟩, ⟨0, 0⟩, ⟨0, 278384642⟩, ⟨283111132, 0⟩, ⟨351408964, 0⟩⟩⟩,
  ⟨⟨![2281, 2283, 3302, 3382, 6752], 5⟩, ⟨⟨0, 21846180⟩, ⟨0, 48000000⟩, ⟨0, 307000020⟩, ⟨291111132, 0⟩, ⟨351408964, 0⟩⟩⟩,
  ⟨⟨![7146, 7662, 7992, 9930, 10470], 12⟩, ⟨⟨9230734, 0⟩, ⟨0, 0⟩, ⟨0, 21384654⟩, ⟨48000012, 0⟩, ⟨30615376, 0⟩⟩⟩]

theorem w150D5Samples0118Chunk01_first : w150D5Samples0118Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0118Chunk01_second : w150D5Samples0118Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0118Chunk01_third : w150D5Samples0118Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0118Chunk01_fourth : w150D5Samples0118Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0118Chunk01_fifth : w150D5Samples0118Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0118 : List (SampleRow 5) :=
  w150D5Samples0118Chunk01

theorem w150D5Samples0118_first {row : SampleRow 5} (h : row ∈ w150D5Samples0118) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0118.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0118, List.all_append, Bool.and_self,
      w150D5Samples0118Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0118_second {row : SampleRow 5} (h : row ∈ w150D5Samples0118) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0118.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0118, List.all_append, Bool.and_self,
      w150D5Samples0118Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0118_third {row : SampleRow 5} (h : row ∈ w150D5Samples0118) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0118.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0118, List.all_append, Bool.and_self,
      w150D5Samples0118Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0118_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0118) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0118.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0118, List.all_append, Bool.and_self,
      w150D5Samples0118Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0118_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0118) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0118.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0118, List.all_append, Bool.and_self,
      w150D5Samples0118Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0119Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6759, 7533, 7968, 10092, 10848], 12⟩, ⟨⟨9230742, 0⟩, ⟨0, 0⟩, ⟨0, 21384648⟩, ⟨24000012, 0⟩, ⟨34302556, 0⟩⟩⟩,
  ⟨⟨![4164, 4908, 5304, 7176, 7248], 8⟩, ⟨⟨13230742, 0⟩, ⟨0, 0⟩, ⟨0, 19230800⟩, ⟨24000012, 0⟩, ⟨40501488, 0⟩⟩⟩]

theorem w150D5Samples0119Chunk01_first : w150D5Samples0119Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0119Chunk01_second : w150D5Samples0119Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0119Chunk01_third : w150D5Samples0119Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0119Chunk01_fourth : w150D5Samples0119Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0119Chunk01_fifth : w150D5Samples0119Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0119 : List (SampleRow 5) :=
  w150D5Samples0119Chunk01

theorem w150D5Samples0119_first {row : SampleRow 5} (h : row ∈ w150D5Samples0119) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0119.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0119, List.all_append, Bool.and_self,
      w150D5Samples0119Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0119_second {row : SampleRow 5} (h : row ∈ w150D5Samples0119) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0119.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0119, List.all_append, Bool.and_self,
      w150D5Samples0119Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0119_third {row : SampleRow 5} (h : row ∈ w150D5Samples0119) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0119.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0119, List.all_append, Bool.and_self,
      w150D5Samples0119Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0119_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0119) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0119.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0119, List.all_append, Bool.and_self,
      w150D5Samples0119Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0119_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0119) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0119.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0119, List.all_append, Bool.and_self,
      w150D5Samples0119Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0120Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6705, 7515, 8016, 10068, 10896], 12⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846186⟩, ⟨16000012, 0⟩, ⟨21064094, 0⟩⟩⟩,
  ⟨⟨![5160, 6120, 6672, 8952, 9096], 10⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 9692338⟩, ⟨16000012, 0⟩, ⟨27263026, 0⟩⟩⟩]

theorem w150D5Samples0120Chunk01_first : w150D5Samples0120Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0120Chunk01_second : w150D5Samples0120Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0120Chunk01_third : w150D5Samples0120Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0120Chunk01_fourth : w150D5Samples0120Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0120Chunk01_fifth : w150D5Samples0120Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0120 : List (SampleRow 5) :=
  w150D5Samples0120Chunk01

theorem w150D5Samples0120_first {row : SampleRow 5} (h : row ∈ w150D5Samples0120) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0120.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0120, List.all_append, Bool.and_self,
      w150D5Samples0120Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0120_second {row : SampleRow 5} (h : row ∈ w150D5Samples0120) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0120.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0120, List.all_append, Bool.and_self,
      w150D5Samples0120Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0120_third {row : SampleRow 5} (h : row ∈ w150D5Samples0120) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0120.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0120, List.all_append, Bool.and_self,
      w150D5Samples0120Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0120_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0120) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0120.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0120, List.all_append, Bool.and_self,
      w150D5Samples0120Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0120_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0120) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0120.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0120, List.all_append, Bool.and_self,
      w150D5Samples0120Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0121Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5100, 5676, 6660, 8808, 9756], 10⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 9384646⟩, ⟨23333346, 0⟩, ⟨26675206, 0⟩⟩⟩,
  ⟨⟨![4788, 6090, 6648, 8616, 9858], 10⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨153816, 0⟩, ⟨15333346, 0⟩, ⟨17624564, 0⟩⟩⟩]

theorem w150D5Samples0121Chunk01_first : w150D5Samples0121Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0121Chunk01_second : w150D5Samples0121Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0121Chunk01_third : w150D5Samples0121Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0121Chunk01_fourth : w150D5Samples0121Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0121Chunk01_fifth : w150D5Samples0121Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0121 : List (SampleRow 5) :=
  w150D5Samples0121Chunk01

theorem w150D5Samples0121_first {row : SampleRow 5} (h : row ∈ w150D5Samples0121) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0121.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0121, List.all_append, Bool.and_self,
      w150D5Samples0121Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0121_second {row : SampleRow 5} (h : row ∈ w150D5Samples0121) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0121.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0121, List.all_append, Bool.and_self,
      w150D5Samples0121Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0121_third {row : SampleRow 5} (h : row ∈ w150D5Samples0121) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0121.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0121, List.all_append, Bool.and_self,
      w150D5Samples0121Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0121_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0121) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0121.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0121, List.all_append, Bool.and_self,
      w150D5Samples0121Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0121_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0121) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0121.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0121, List.all_append, Bool.and_self,
      w150D5Samples0121Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0122Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6756, 7296, 7992, 9858, 11298], 12⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846186⟩, ⟨16000012, 0⟩, ⟨21064094, 0⟩⟩⟩,
  ⟨⟨![7404, 8352, 9312, 12150, 13182], 14⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 9692338⟩, ⟨16000012, 0⟩, ⟨27263026, 0⟩⟩⟩]

theorem w150D5Samples0122Chunk01_first : w150D5Samples0122Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0122Chunk01_second : w150D5Samples0122Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0122Chunk01_third : w150D5Samples0122Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0122Chunk01_fourth : w150D5Samples0122Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0122Chunk01_fifth : w150D5Samples0122Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0122 : List (SampleRow 5) :=
  w150D5Samples0122Chunk01

theorem w150D5Samples0122_first {row : SampleRow 5} (h : row ∈ w150D5Samples0122) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0122.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0122, List.all_append, Bool.and_self,
      w150D5Samples0122Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0122_second {row : SampleRow 5} (h : row ∈ w150D5Samples0122) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0122.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0122, List.all_append, Bool.and_self,
      w150D5Samples0122Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0122_third {row : SampleRow 5} (h : row ∈ w150D5Samples0122) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0122.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0122, List.all_append, Bool.and_self,
      w150D5Samples0122Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0122_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0122) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0122.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0122, List.all_append, Bool.and_self,
      w150D5Samples0122Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0122_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0122) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0122.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0122, List.all_append, Bool.and_self,
      w150D5Samples0122Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0123Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6450, 7398, 7992, 9654, 11706], 12⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307724⟩, ⟨8000012, 0⟩, ⟨12013452, 0⟩⟩⟩]

theorem w150D5Samples0123Chunk01_first : w150D5Samples0123Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0123Chunk01_second : w150D5Samples0123Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0123Chunk01_third : w150D5Samples0123Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0123Chunk01_fourth : w150D5Samples0123Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0123Chunk01_fifth : w150D5Samples0123Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0123 : List (SampleRow 5) :=
  w150D5Samples0123Chunk01

theorem w150D5Samples0123_first {row : SampleRow 5} (h : row ∈ w150D5Samples0123) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0123.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0123, List.all_append, Bool.and_self,
      w150D5Samples0123Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0123_second {row : SampleRow 5} (h : row ∈ w150D5Samples0123) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0123.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0123, List.all_append, Bool.and_self,
      w150D5Samples0123Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0123_third {row : SampleRow 5} (h : row ∈ w150D5Samples0123) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0123.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0123, List.all_append, Bool.and_self,
      w150D5Samples0123Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0123_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0123) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0123.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0123, List.all_append, Bool.and_self,
      w150D5Samples0123Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0123_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0123) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0123.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0123, List.all_append, Bool.and_self,
      w150D5Samples0123Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0124Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8022, 9990, 10644, 13326, 15618], 16⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 153876⟩, ⟨8000012, 0⟩, ⟨18212384, 0⟩⟩⟩,
  ⟨⟨![4536, 4572, 5328, 6306, 8058], 8⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨7230738, 0⟩, ⟨12, 0⟩, ⟨2962810, 0⟩⟩⟩]

theorem w150D5Samples0124Chunk01_first : w150D5Samples0124Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0124Chunk01_second : w150D5Samples0124Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0124Chunk01_third : w150D5Samples0124Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0124Chunk01_fourth : w150D5Samples0124Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0124Chunk01_fifth : w150D5Samples0124Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0124 : List (SampleRow 5) :=
  w150D5Samples0124Chunk01

theorem w150D5Samples0124_first {row : SampleRow 5} (h : row ∈ w150D5Samples0124) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0124.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0124, List.all_append, Bool.and_self,
      w150D5Samples0124Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0124_second {row : SampleRow 5} (h : row ∈ w150D5Samples0124) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0124.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0124, List.all_append, Bool.and_self,
      w150D5Samples0124Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0124_third {row : SampleRow 5} (h : row ∈ w150D5Samples0124) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0124.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0124, List.all_append, Bool.and_self,
      w150D5Samples0124Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0124_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0124) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0124.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0124, List.all_append, Bool.and_self,
      w150D5Samples0124Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0124_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0124) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0124.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0124, List.all_append, Bool.and_self,
      w150D5Samples0124Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
