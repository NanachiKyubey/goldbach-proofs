import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0161Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5780, 6170, 6206, 6950, 7258, 10836], 12⟩, ⟨⟨0, 98461632⟩, ⟨0, 192000000⟩, ⟨0, 8461632⟩, ⟨134000110, 0⟩, ⟨65101214, 0⟩⟩⟩]

theorem w150D6Samples0161Chunk01_first : w150D6Samples0161Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0161Chunk01_second : w150D6Samples0161Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0161Chunk01_third : w150D6Samples0161Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0161Chunk01_fourth : w150D6Samples0161Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0161Chunk01_fifth : w150D6Samples0161Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0161 : List (SampleRow 6) :=
  w150D6Samples0161Chunk01

theorem w150D6Samples0161_first {row : SampleRow 6} (h : row ∈ w150D6Samples0161) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0161.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0161, List.all_append, Bool.and_self,
      w150D6Samples0161Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0161_second {row : SampleRow 6} (h : row ∈ w150D6Samples0161) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0161.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0161, List.all_append, Bool.and_self,
      w150D6Samples0161Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0161_third {row : SampleRow 6} (h : row ∈ w150D6Samples0161) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0161.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0161, List.all_append, Bool.and_self,
      w150D6Samples0161Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0161_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0161) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0161.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0161, List.all_append, Bool.and_self,
      w150D6Samples0161Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0161_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0161) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0161.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0161, List.all_append, Bool.and_self,
      w150D6Samples0161Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0162Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4928, 5396, 5420, 5444, 5788, 9024], 10⟩, ⟨⟨0, 98000092⟩, ⟨0, 192000000⟩, ⟨1692214, 0⟩, ⟨124666776, 0⟩, ⟨55576856, 0⟩⟩⟩]

theorem w150D6Samples0162Chunk01_first : w150D6Samples0162Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0162Chunk01_second : w150D6Samples0162Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0162Chunk01_third : w150D6Samples0162Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0162Chunk01_fourth : w150D6Samples0162Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0162Chunk01_fifth : w150D6Samples0162Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0162 : List (SampleRow 6) :=
  w150D6Samples0162Chunk01

theorem w150D6Samples0162_first {row : SampleRow 6} (h : row ∈ w150D6Samples0162) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0162.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0162, List.all_append, Bool.and_self,
      w150D6Samples0162Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0162_second {row : SampleRow 6} (h : row ∈ w150D6Samples0162) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0162.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0162, List.all_append, Bool.and_self,
      w150D6Samples0162Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0162_third {row : SampleRow 6} (h : row ∈ w150D6Samples0162) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0162.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0162, List.all_append, Bool.and_self,
      w150D6Samples0162Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0162_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0162) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0162.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0162, List.all_append, Bool.and_self,
      w150D6Samples0162Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0162_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0162) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0162.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0162, List.all_append, Bool.and_self,
      w150D6Samples0162Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0163Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5508, 5910, 6348, 7080, 7518, 10836], 12⟩, ⟨⟨0, 106769324⟩, ⟨0, 192000000⟩, ⟨0, 25538554⟩, ⟨129333446, 0⟩, ⟨79433264, 0⟩⟩⟩]

theorem w150D6Samples0163Chunk01_first : w150D6Samples0163Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0163Chunk01_second : w150D6Samples0163Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0163Chunk01_third : w150D6Samples0163Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0163Chunk01_fourth : w150D6Samples0163Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0163Chunk01_fifth : w150D6Samples0163Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0163 : List (SampleRow 6) :=
  w150D6Samples0163Chunk01

theorem w150D6Samples0163_first {row : SampleRow 6} (h : row ∈ w150D6Samples0163) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0163.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0163, List.all_append, Bool.and_self,
      w150D6Samples0163Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0163_second {row : SampleRow 6} (h : row ∈ w150D6Samples0163) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0163.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0163, List.all_append, Bool.and_self,
      w150D6Samples0163Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0163_third {row : SampleRow 6} (h : row ∈ w150D6Samples0163) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0163.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0163, List.all_append, Bool.and_self,
      w150D6Samples0163Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0163_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0163) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0163.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0163, List.all_append, Bool.and_self,
      w150D6Samples0163Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0163_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0163) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0163.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0163, List.all_append, Bool.and_self,
      w150D6Samples0163Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0164Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4608, 5082, 5130, 6054, 6102, 9024], 10⟩, ⟨⟨0, 106307784⟩, ⟨0, 192000000⟩, ⟨0, 15384708⟩, ⟨120000112, 0⟩, ⟨69908906, 0⟩⟩⟩]

theorem w150D6Samples0164Chunk01_first : w150D6Samples0164Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0164Chunk01_second : w150D6Samples0164Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0164Chunk01_third : w150D6Samples0164Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0164Chunk01_fourth : w150D6Samples0164Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0164Chunk01_fifth : w150D6Samples0164Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0164Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2772, 3324, 3348, 3360, 3384, 5412], 6⟩, ⟨⟨0, 105846244⟩, ⟨0, 192000000⟩, ⟨0, 5230862⟩, ⟨110666778, 0⟩, ⟨60384548, 0⟩⟩⟩]

theorem w150D6Samples0164Chunk02_first : w150D6Samples0164Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0164Chunk02_second : w150D6Samples0164Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0164Chunk02_third : w150D6Samples0164Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0164Chunk02_fourth : w150D6Samples0164Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0164Chunk02_fifth : w150D6Samples0164Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0164 : List (SampleRow 6) :=
  w150D6Samples0164Chunk01 ++ w150D6Samples0164Chunk02

theorem w150D6Samples0164_first {row : SampleRow 6} (h : row ∈ w150D6Samples0164) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0164.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0164, List.all_append, Bool.and_self,
      w150D6Samples0164Chunk01_first, w150D6Samples0164Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0164_second {row : SampleRow 6} (h : row ∈ w150D6Samples0164) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0164.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0164, List.all_append, Bool.and_self,
      w150D6Samples0164Chunk01_second, w150D6Samples0164Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0164_third {row : SampleRow 6} (h : row ∈ w150D6Samples0164) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0164.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0164, List.all_append, Bool.and_self,
      w150D6Samples0164Chunk01_third, w150D6Samples0164Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0164_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0164) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0164.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0164, List.all_append, Bool.and_self,
      w150D6Samples0164Chunk01_fourth, w150D6Samples0164Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0164_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0164) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0164.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0164, List.all_append, Bool.and_self,
      w150D6Samples0164Chunk01_fifth, w150D6Samples0164Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
