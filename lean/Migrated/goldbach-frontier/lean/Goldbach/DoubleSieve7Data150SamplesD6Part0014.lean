import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0059Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4659, 5532, 5868, 6234, 6402, 7305], 10⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 73692400⟩, ⟨90222358, 0⟩, ⟨79676856, 0⟩⟩⟩]

theorem w150D6Samples0059Chunk01_first : w150D6Samples0059Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0059Chunk01_second : w150D6Samples0059Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0059Chunk01_third : w150D6Samples0059Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0059Chunk01_fourth : w150D6Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0059Chunk01_fifth : w150D6Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0059 : List (SampleRow 6) :=
  w150D6Samples0059Chunk01

theorem w150D6Samples0059_first {row : SampleRow 6} (h : row ∈ w150D6Samples0059) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0059.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0059, List.all_append, Bool.and_self,
      w150D6Samples0059Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0059_second {row : SampleRow 6} (h : row ∈ w150D6Samples0059) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0059.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0059, List.all_append, Bool.and_self,
      w150D6Samples0059Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0059_third {row : SampleRow 6} (h : row ∈ w150D6Samples0059) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0059.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0059, List.all_append, Bool.and_self,
      w150D6Samples0059Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0059_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0059) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0059.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0059, List.all_append, Bool.and_self,
      w150D6Samples0059Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0059_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0059) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0059.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0059, List.all_append, Bool.and_self,
      w150D6Samples0059Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0060Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7521, 8571, 9555, 9729, 10119, 12105], 16⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 72230862⟩, ⟨86444580, 0⟩, ⟨76611898, 0⟩⟩⟩]

theorem w150D6Samples0060Chunk01_first : w150D6Samples0060Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0060Chunk01_second : w150D6Samples0060Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0060Chunk01_third : w150D6Samples0060Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0060Chunk01_fourth : w150D6Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0060Chunk01_fifth : w150D6Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0060 : List (SampleRow 6) :=
  w150D6Samples0060Chunk01

theorem w150D6Samples0060_first {row : SampleRow 6} (h : row ∈ w150D6Samples0060) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0060.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0060, List.all_append, Bool.and_self,
      w150D6Samples0060Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0060_second {row : SampleRow 6} (h : row ∈ w150D6Samples0060) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0060.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0060, List.all_append, Bool.and_self,
      w150D6Samples0060Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0060_third {row : SampleRow 6} (h : row ∈ w150D6Samples0060) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0060.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0060, List.all_append, Bool.and_self,
      w150D6Samples0060Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0060_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0060) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0060.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0060, List.all_append, Bool.and_self,
      w150D6Samples0060Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0060_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0060) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0060.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0060, List.all_append, Bool.and_self,
      w150D6Samples0060Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0061Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8227, 9529, 9847, 10021, 10427, 13149], 17⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 70769324⟩, ⟨82666802, 0⟩, ⟨73546940, 0⟩⟩⟩]

theorem w150D6Samples0061Chunk01_first : w150D6Samples0061Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0061Chunk01_second : w150D6Samples0061Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0061Chunk01_third : w150D6Samples0061Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0061Chunk01_fourth : w150D6Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0061Chunk01_fifth : w150D6Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0061 : List (SampleRow 6) :=
  w150D6Samples0061Chunk01

theorem w150D6Samples0061_first {row : SampleRow 6} (h : row ∈ w150D6Samples0061) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0061.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0061, List.all_append, Bool.and_self,
      w150D6Samples0061Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0061_second {row : SampleRow 6} (h : row ∈ w150D6Samples0061) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0061.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0061, List.all_append, Bool.and_self,
      w150D6Samples0061Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0061_third {row : SampleRow 6} (h : row ∈ w150D6Samples0061) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0061.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0061, List.all_append, Bool.and_self,
      w150D6Samples0061Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0061_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0061) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0061.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0061, List.all_append, Bool.and_self,
      w150D6Samples0061Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0061_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0061) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0061.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0061, List.all_append, Bool.and_self,
      w150D6Samples0061Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0062Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3114, 3144, 3159, 3527, 3950, 4706], 6⟩, ⟨⟨0, 148769338⟩, ⟨0, 240000000⟩, ⟨0, 71692402⟩, ⟨122666798, 0⟩, ⟨77716598, 0⟩⟩⟩]

theorem w150D6Samples0062Chunk01_first : w150D6Samples0062Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk01_second : w150D6Samples0062Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk01_third : w150D6Samples0062Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk01_fourth : w150D6Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk01_fifth : w150D6Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0062Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5787, 5895, 5949, 6239, 7172, 8558], 11⟩, ⟨⟨0, 148307798⟩, ⟨0, 240000000⟩, ⟨0, 61538556⟩, ⟨110666798, 0⟩, ⟨65705060, 0⟩⟩⟩]

theorem w150D6Samples0062Chunk02_first : w150D6Samples0062Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk02_second : w150D6Samples0062Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk02_third : w150D6Samples0062Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk02_fourth : w150D6Samples0062Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk02_fifth : w150D6Samples0062Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0062Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2801, 2879, 3635, 3713, 3934, 4638], 6⟩, ⟨⟨0, 157077030⟩, ⟨0, 240000000⟩, ⟨0, 87923170⟩, ⟨124444578, 0⟩, ⟨96714034, 0⟩⟩⟩]

theorem w150D6Samples0062Chunk03_first : w150D6Samples0062Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk03_second : w150D6Samples0062Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk03_third : w150D6Samples0062Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk03_fourth : w150D6Samples0062Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0062Chunk03_fifth : w150D6Samples0062Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0062 : List (SampleRow 6) :=
  w150D6Samples0062Chunk01 ++ w150D6Samples0062Chunk02 ++ w150D6Samples0062Chunk03

theorem w150D6Samples0062_first {row : SampleRow 6} (h : row ∈ w150D6Samples0062) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0062.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0062, List.all_append, Bool.and_self,
      w150D6Samples0062Chunk01_first, w150D6Samples0062Chunk02_first, w150D6Samples0062Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0062_second {row : SampleRow 6} (h : row ∈ w150D6Samples0062) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0062.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0062, List.all_append, Bool.and_self,
      w150D6Samples0062Chunk01_second, w150D6Samples0062Chunk02_second, w150D6Samples0062Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0062_third {row : SampleRow 6} (h : row ∈ w150D6Samples0062) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0062.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0062, List.all_append, Bool.and_self,
      w150D6Samples0062Chunk01_third, w150D6Samples0062Chunk02_third, w150D6Samples0062Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0062_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0062) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0062.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0062, List.all_append, Bool.and_self,
      w150D6Samples0062Chunk01_fourth, w150D6Samples0062Chunk02_fourth, w150D6Samples0062Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0062_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0062) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0062.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0062, List.all_append, Bool.and_self,
      w150D6Samples0062Chunk01_fifth, w150D6Samples0062Chunk02_fifth, w150D6Samples0062Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
