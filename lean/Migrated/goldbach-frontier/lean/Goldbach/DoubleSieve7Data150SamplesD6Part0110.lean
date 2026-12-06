import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0464Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3720, 3900, 5244, 5292, 5304, 5340], 8⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨15692208, 0⟩, ⟨0, 106666666⟩, ⟨121007026, 0⟩⟩⟩]

theorem w150D6Samples0464Chunk01_first : w150D6Samples0464Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0464Chunk01_second : w150D6Samples0464Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0464Chunk01_third : w150D6Samples0464Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0464Chunk01_fourth : w150D6Samples0464Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0464Chunk01_fifth : w150D6Samples0464Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0464Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3744, 3852, 5232, 5292, 5328, 5352], 8⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨20307594, 0⟩, ⟨0, 106666666⟩, ⟨115864078, 0⟩⟩⟩]

theorem w150D6Samples0464Chunk02_first : w150D6Samples0464Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0464Chunk02_second : w150D6Samples0464Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0464Chunk02_third : w150D6Samples0464Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0464Chunk02_fourth : w150D6Samples0464Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0464Chunk02_fifth : w150D6Samples0464Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0464 : List (SampleRow 6) :=
  w150D6Samples0464Chunk01 ++ w150D6Samples0464Chunk02

theorem w150D6Samples0464_first {row : SampleRow 6} (h : row ∈ w150D6Samples0464) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0464.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0464, List.all_append, Bool.and_self,
      w150D6Samples0464Chunk01_first, w150D6Samples0464Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0464_second {row : SampleRow 6} (h : row ∈ w150D6Samples0464) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0464.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0464, List.all_append, Bool.and_self,
      w150D6Samples0464Chunk01_second, w150D6Samples0464Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0464_third {row : SampleRow 6} (h : row ∈ w150D6Samples0464) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0464.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0464, List.all_append, Bool.and_self,
      w150D6Samples0464Chunk01_third, w150D6Samples0464Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0464_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0464) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0464.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0464, List.all_append, Bool.and_self,
      w150D6Samples0464Chunk01_fourth, w150D6Samples0464Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0464_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0464) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0464.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0464, List.all_append, Bool.and_self,
      w150D6Samples0464Chunk01_fifth, w150D6Samples0464Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0465Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4716, 4812, 6516, 6618, 6642, 6696], 10⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨24922980, 0⟩, ⟨0, 106666666⟩, ⟨110721130, 0⟩⟩⟩]

theorem w150D6Samples0465Chunk01_first : w150D6Samples0465Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0465Chunk01_second : w150D6Samples0465Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0465Chunk01_third : w150D6Samples0465Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0465Chunk01_fourth : w150D6Samples0465Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0465Chunk01_fifth : w150D6Samples0465Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0465 : List (SampleRow 6) :=
  w150D6Samples0465Chunk01

theorem w150D6Samples0465_first {row : SampleRow 6} (h : row ∈ w150D6Samples0465) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0465.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0465, List.all_append, Bool.and_self,
      w150D6Samples0465Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0465_second {row : SampleRow 6} (h : row ∈ w150D6Samples0465) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0465.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0465, List.all_append, Bool.and_self,
      w150D6Samples0465Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0465_third {row : SampleRow 6} (h : row ∈ w150D6Samples0465) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0465.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0465, List.all_append, Bool.and_self,
      w150D6Samples0465Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0465_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0465) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0465.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0465, List.all_append, Bool.and_self,
      w150D6Samples0465Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0465_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0465) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0465.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0465, List.all_append, Bool.and_self,
      w150D6Samples0465Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0466Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6186, 6246, 8388, 8622, 8658, 8700], 13⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨29538366, 0⟩, ⟨0, 106666666⟩, ⟨105578182, 0⟩⟩⟩]

theorem w150D6Samples0466Chunk01_first : w150D6Samples0466Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0466Chunk01_second : w150D6Samples0466Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0466Chunk01_third : w150D6Samples0466Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0466Chunk01_fourth : w150D6Samples0466Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0466Chunk01_fifth : w150D6Samples0466Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0466 : List (SampleRow 6) :=
  w150D6Samples0466Chunk01

theorem w150D6Samples0466_first {row : SampleRow 6} (h : row ∈ w150D6Samples0466) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0466.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0466, List.all_append, Bool.and_self,
      w150D6Samples0466Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0466_second {row : SampleRow 6} (h : row ∈ w150D6Samples0466) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0466.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0466, List.all_append, Bool.and_self,
      w150D6Samples0466Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0466_third {row : SampleRow 6} (h : row ∈ w150D6Samples0466) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0466.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0466, List.all_append, Bool.and_self,
      w150D6Samples0466Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0466_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0466) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0466.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0466, List.all_append, Bool.and_self,
      w150D6Samples0466Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0466_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0466) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0466.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0466, List.all_append, Bool.and_self,
      w150D6Samples0466Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0467Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2838, 2850, 3948, 3966, 3978, 4020], 6⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨20307594, 0⟩, ⟨0, 106666666⟩, ⟨115864078, 0⟩⟩⟩]

theorem w150D6Samples0467Chunk01_first : w150D6Samples0467Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0467Chunk01_second : w150D6Samples0467Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0467Chunk01_third : w150D6Samples0467Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0467Chunk01_fourth : w150D6Samples0467Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0467Chunk01_fifth : w150D6Samples0467Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0467 : List (SampleRow 6) :=
  w150D6Samples0467Chunk01

theorem w150D6Samples0467_first {row : SampleRow 6} (h : row ∈ w150D6Samples0467) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0467.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0467, List.all_append, Bool.and_self,
      w150D6Samples0467Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0467_second {row : SampleRow 6} (h : row ∈ w150D6Samples0467) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0467.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0467, List.all_append, Bool.and_self,
      w150D6Samples0467Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0467_third {row : SampleRow 6} (h : row ∈ w150D6Samples0467) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0467.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0467, List.all_append, Bool.and_self,
      w150D6Samples0467Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0467_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0467) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0467.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0467, List.all_append, Bool.and_self,
      w150D6Samples0467Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0467_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0467) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0467.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0467, List.all_append, Bool.and_self,
      w150D6Samples0467Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0468Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12108, 12588, 13548, 15936, 16032, 16188], 24⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨35999902, 0⟩, ⟨0, 53333300⟩, ⟨95570460, 0⟩⟩⟩]

theorem w150D6Samples0468Chunk01_first : w150D6Samples0468Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0468Chunk01_second : w150D6Samples0468Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0468Chunk01_third : w150D6Samples0468Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0468Chunk01_fourth : w150D6Samples0468Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0468Chunk01_fifth : w150D6Samples0468Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0468 : List (SampleRow 6) :=
  w150D6Samples0468Chunk01

theorem w150D6Samples0468_first {row : SampleRow 6} (h : row ∈ w150D6Samples0468) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0468.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0468, List.all_append, Bool.and_self,
      w150D6Samples0468Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0468_second {row : SampleRow 6} (h : row ∈ w150D6Samples0468) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0468.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0468, List.all_append, Bool.and_self,
      w150D6Samples0468Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0468_third {row : SampleRow 6} (h : row ∈ w150D6Samples0468) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0468.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0468, List.all_append, Bool.and_self,
      w150D6Samples0468Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0468_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0468) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0468.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0468, List.all_append, Bool.and_self,
      w150D6Samples0468Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0468_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0468) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0468.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0468, List.all_append, Bool.and_self,
      w150D6Samples0468Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
