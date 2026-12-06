import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0069Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7619, 7653, 7721, 8248, 8299, 8707, 9353], 16⟩, ⟨⟨0, 267769552⟩, ⟨0, 336000000⟩, ⟨0, 97025892⟩, ⟨713333650, 0⟩, ⟨189086964, 0⟩⟩⟩]

theorem w150D7Samples0069Chunk01_first : w150D7Samples0069Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0069Chunk01_second : w150D7Samples0069Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0069Chunk01_third : w150D7Samples0069Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0069Chunk01_fourth : w150D7Samples0069Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0069Chunk01_fifth : w150D7Samples0069Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0069Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8194, 8279, 8347, 8585, 8619, 9027, 10149], 17⟩, ⟨⟨0, 267769552⟩, ⟨0, 336000000⟩, ⟨0, 97025892⟩, ⟨713333650, 0⟩, ⟨189086964, 0⟩⟩⟩]

theorem w150D7Samples0069Chunk02_first : w150D7Samples0069Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0069Chunk02_second : w150D7Samples0069Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0069Chunk02_third : w150D7Samples0069Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0069Chunk02_fourth : w150D7Samples0069Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0069Chunk02_fifth : w150D7Samples0069Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0069 : List (SampleRow 7) :=
  w150D7Samples0069Chunk01 ++ w150D7Samples0069Chunk02

theorem w150D7Samples0069_first {row : SampleRow 7} (h : row ∈ w150D7Samples0069) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0069.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0069, List.all_append, Bool.and_self,
      w150D7Samples0069Chunk01_first, w150D7Samples0069Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0069_second {row : SampleRow 7} (h : row ∈ w150D7Samples0069) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0069.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0069, List.all_append, Bool.and_self,
      w150D7Samples0069Chunk01_second, w150D7Samples0069Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0069_third {row : SampleRow 7} (h : row ∈ w150D7Samples0069) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0069.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0069, List.all_append, Bool.and_self,
      w150D7Samples0069Chunk01_third, w150D7Samples0069Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0069_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0069) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0069.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0069, List.all_append, Bool.and_self,
      w150D7Samples0069Chunk01_fourth, w150D7Samples0069Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0069_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0069) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0069.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0069, List.all_append, Bool.and_self,
      w150D7Samples0069Chunk01_fifth, w150D7Samples0069Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0070Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8701, 8752, 8871, 9075, 9109, 9517, 10775], 18⟩, ⟨⟨0, 242923398⟩, ⟨0, 288000000⟩, ⟨0, 70051532⟩, ⟨700000316, 0⟩, ⟨166293376, 0⟩⟩⟩]

theorem w150D7Samples0070Chunk01_first : w150D7Samples0070Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0070Chunk01_second : w150D7Samples0070Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0070Chunk01_third : w150D7Samples0070Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0070Chunk01_fourth : w150D7Samples0070Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0070Chunk01_fifth : w150D7Samples0070Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0070Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10729, 10780, 10831, 11035, 11069, 11477, 13279], 22⟩, ⟨⟨0, 218077244⟩, ⟨0, 240000000⟩, ⟨0, 43077172⟩, ⟨686666982, 0⟩, ⟨143499788, 0⟩⟩⟩]

theorem w150D7Samples0070Chunk02_first : w150D7Samples0070Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0070Chunk02_second : w150D7Samples0070Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0070Chunk02_third : w150D7Samples0070Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0070Chunk02_fourth : w150D7Samples0070Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0070Chunk02_fifth : w150D7Samples0070Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0070 : List (SampleRow 7) :=
  w150D7Samples0070Chunk01 ++ w150D7Samples0070Chunk02

theorem w150D7Samples0070_first {row : SampleRow 7} (h : row ∈ w150D7Samples0070) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0070.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0070, List.all_append, Bool.and_self,
      w150D7Samples0070Chunk01_first, w150D7Samples0070Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0070_second {row : SampleRow 7} (h : row ∈ w150D7Samples0070) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0070.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0070, List.all_append, Bool.and_self,
      w150D7Samples0070Chunk01_second, w150D7Samples0070Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0070_third {row : SampleRow 7} (h : row ∈ w150D7Samples0070) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0070.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0070, List.all_append, Bool.and_self,
      w150D7Samples0070Chunk01_third, w150D7Samples0070Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0070_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0070) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0070.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0070, List.all_append, Bool.and_self,
      w150D7Samples0070Chunk01_fourth, w150D7Samples0070Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0070_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0070) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0070.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0070, List.all_append, Bool.and_self,
      w150D7Samples0070Chunk01_fifth, w150D7Samples0070Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
