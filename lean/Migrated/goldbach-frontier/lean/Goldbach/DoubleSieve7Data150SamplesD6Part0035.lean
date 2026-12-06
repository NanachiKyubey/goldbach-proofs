import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0165Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4584, 5088, 5112, 6084, 6108, 9024], 10⟩, ⟨⟨0, 114153936⟩, ⟨0, 192000000⟩, ⟨0, 22307784⟩, ⟨106000114, 0⟩, ⟨74716598, 0⟩⟩⟩]

theorem w150D6Samples0165Chunk01_first : w150D6Samples0165Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk01_second : w150D6Samples0165Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk01_third : w150D6Samples0165Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk01_fourth : w150D6Samples0165Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk01_fifth : w150D6Samples0165Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0165Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2760, 3336, 3348, 3366, 3378, 5412], 6⟩, ⟨⟨0, 113692396⟩, ⟨0, 192000000⟩, ⟨0, 12153938⟩, ⟨96666780, 0⟩, ⟨65192240, 0⟩⟩⟩]

theorem w150D6Samples0165Chunk02_first : w150D6Samples0165Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk02_second : w150D6Samples0165Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk02_third : w150D6Samples0165Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk02_fourth : w150D6Samples0165Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk02_fifth : w150D6Samples0165Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0165Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2748, 3345, 3357, 3363, 3375, 5412], 6⟩, ⟨⟨0, 121538548⟩, ⟨0, 192000000⟩, ⟨0, 19077014⟩, ⟨82666782, 0⟩, ⟨69999932, 0⟩⟩⟩]

theorem w150D6Samples0165Chunk03_first : w150D6Samples0165Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk03_second : w150D6Samples0165Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk03_third : w150D6Samples0165Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk03_fourth : w150D6Samples0165Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0165Chunk03_fifth : w150D6Samples0165Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0165 : List (SampleRow 6) :=
  w150D6Samples0165Chunk01 ++ w150D6Samples0165Chunk02 ++ w150D6Samples0165Chunk03

theorem w150D6Samples0165_first {row : SampleRow 6} (h : row ∈ w150D6Samples0165) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0165.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0165, List.all_append, Bool.and_self,
      w150D6Samples0165Chunk01_first, w150D6Samples0165Chunk02_first, w150D6Samples0165Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0165_second {row : SampleRow 6} (h : row ∈ w150D6Samples0165) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0165.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0165, List.all_append, Bool.and_self,
      w150D6Samples0165Chunk01_second, w150D6Samples0165Chunk02_second, w150D6Samples0165Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0165_third {row : SampleRow 6} (h : row ∈ w150D6Samples0165) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0165.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0165, List.all_append, Bool.and_self,
      w150D6Samples0165Chunk01_third, w150D6Samples0165Chunk02_third, w150D6Samples0165Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0165_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0165) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0165.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0165, List.all_append, Bool.and_self,
      w150D6Samples0165Chunk01_fourth, w150D6Samples0165Chunk02_fourth, w150D6Samples0165Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0165_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0165) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0165.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0165, List.all_append, Bool.and_self,
      w150D6Samples0165Chunk01_fifth, w150D6Samples0165Chunk02_fifth, w150D6Samples0165Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0166Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5704, 5936, 6212, 6764, 7736, 10848], 12⟩, ⟨⟨0, 107230864⟩, ⟨0, 192000000⟩, ⟨0, 35692400⟩, ⟨138666780, 0⟩, ⟨88957622, 0⟩⟩⟩]

theorem w150D6Samples0166Chunk01_first : w150D6Samples0166Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0166Chunk01_second : w150D6Samples0166Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0166Chunk01_third : w150D6Samples0166Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0166Chunk01_fourth : w150D6Samples0166Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0166Chunk01_fifth : w150D6Samples0166Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0166 : List (SampleRow 6) :=
  w150D6Samples0166Chunk01

theorem w150D6Samples0166_first {row : SampleRow 6} (h : row ∈ w150D6Samples0166) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0166.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0166, List.all_append, Bool.and_self,
      w150D6Samples0166Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0166_second {row : SampleRow 6} (h : row ∈ w150D6Samples0166) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0166.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0166, List.all_append, Bool.and_self,
      w150D6Samples0166Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0166_third {row : SampleRow 6} (h : row ∈ w150D6Samples0166) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0166.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0166, List.all_append, Bool.and_self,
      w150D6Samples0166Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0166_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0166) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0166.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0166, List.all_append, Bool.and_self,
      w150D6Samples0166Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0166_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0166) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0166.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0166, List.all_append, Bool.and_self,
      w150D6Samples0166Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0167Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4837, 4961, 5147, 5519, 6476, 9060], 10⟩, ⟨⟨0, 107692404⟩, ⟨0, 192000000⟩, ⟨0, 45846246⟩, ⟨148000114, 0⟩, ⟨98481980, 0⟩⟩⟩]

theorem w150D6Samples0167Chunk01_first : w150D6Samples0167Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0167Chunk01_second : w150D6Samples0167Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0167Chunk01_third : w150D6Samples0167Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0167Chunk01_fourth : w150D6Samples0167Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0167Chunk01_fifth : w150D6Samples0167Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0167 : List (SampleRow 6) :=
  w150D6Samples0167Chunk01

theorem w150D6Samples0167_first {row : SampleRow 6} (h : row ∈ w150D6Samples0167) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0167.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0167, List.all_append, Bool.and_self,
      w150D6Samples0167Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0167_second {row : SampleRow 6} (h : row ∈ w150D6Samples0167) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0167.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0167, List.all_append, Bool.and_self,
      w150D6Samples0167Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0167_third {row : SampleRow 6} (h : row ∈ w150D6Samples0167) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0167.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0167, List.all_append, Bool.and_self,
      w150D6Samples0167Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0167_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0167) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0167.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0167, List.all_append, Bool.and_self,
      w150D6Samples0167Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0167_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0167) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0167.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0167, List.all_append, Bool.and_self,
      w150D6Samples0167Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0168Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6704, 6740, 7232, 8120, 8968, 12636], 14⟩, ⟨⟨0, 106769324⟩, ⟨0, 192000000⟩, ⟨0, 25538554⟩, ⟨129333446, 0⟩, ⟨79433264, 0⟩⟩⟩]

theorem w150D6Samples0168Chunk01_first : w150D6Samples0168Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0168Chunk01_second : w150D6Samples0168Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0168Chunk01_third : w150D6Samples0168Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0168Chunk01_fourth : w150D6Samples0168Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0168Chunk01_fifth : w150D6Samples0168Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0168 : List (SampleRow 6) :=
  w150D6Samples0168Chunk01

theorem w150D6Samples0168_first {row : SampleRow 6} (h : row ∈ w150D6Samples0168) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0168.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0168, List.all_append, Bool.and_self,
      w150D6Samples0168Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0168_second {row : SampleRow 6} (h : row ∈ w150D6Samples0168) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0168.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0168, List.all_append, Bool.and_self,
      w150D6Samples0168Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0168_third {row : SampleRow 6} (h : row ∈ w150D6Samples0168) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0168.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0168, List.all_append, Bool.and_self,
      w150D6Samples0168Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0168_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0168) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0168.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0168, List.all_append, Bool.and_self,
      w150D6Samples0168Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0168_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0168) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0168.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0168, List.all_append, Bool.and_self,
      w150D6Samples0168Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
