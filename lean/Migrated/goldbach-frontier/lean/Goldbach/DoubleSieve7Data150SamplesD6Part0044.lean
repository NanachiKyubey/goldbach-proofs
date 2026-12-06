import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0183Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7248, 7367, 7452, 7996, 9050, 14887], 15⟩, ⟨⟨0, 64384718⟩, ⟨0, 144000000⟩, ⟨1281958, 0⟩, ⟨186000108, 0⟩, ⟨61238392, 0⟩⟩⟩]

theorem w150D6Samples0183Chunk01_first : w150D6Samples0183Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk01_second : w150D6Samples0183Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk01_third : w150D6Samples0183Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk01_fourth : w150D6Samples0183Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk01_fifth : w150D6Samples0183Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0183Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2770, 2821, 2923, 3501, 3603, 5982], 6⟩, ⟨⟨0, 46000108⟩, ⟨0, 96000000⟩, ⟨0, 2820604⟩, ⟨210000110, 0⟩, ⟨66990954, 0⟩⟩⟩]

theorem w150D6Samples0183Chunk02_first : w150D6Samples0183Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk02_second : w150D6Samples0183Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk02_third : w150D6Samples0183Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk02_fourth : w150D6Samples0183Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk02_fifth : w150D6Samples0183Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0183Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4764, 4934, 5342, 5546, 5920, 9494], 10⟩, ⟨⟨0, 92000100⟩, ⟨0, 192000000⟩, ⟨0, 32000094⟩, ⟨176000110, 0⟩, ⟨88866596, 0⟩⟩⟩]

theorem w150D6Samples0183Chunk03_first : w150D6Samples0183Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk03_second : w150D6Samples0183Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk03_third : w150D6Samples0183Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk03_fourth : w150D6Samples0183Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0183Chunk03_fifth : w150D6Samples0183Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0183 : List (SampleRow 6) :=
  w150D6Samples0183Chunk01 ++ w150D6Samples0183Chunk02 ++ w150D6Samples0183Chunk03

theorem w150D6Samples0183_first {row : SampleRow 6} (h : row ∈ w150D6Samples0183) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0183.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0183, List.all_append, Bool.and_self,
      w150D6Samples0183Chunk01_first, w150D6Samples0183Chunk02_first, w150D6Samples0183Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0183_second {row : SampleRow 6} (h : row ∈ w150D6Samples0183) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0183.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0183, List.all_append, Bool.and_self,
      w150D6Samples0183Chunk01_second, w150D6Samples0183Chunk02_second, w150D6Samples0183Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0183_third {row : SampleRow 6} (h : row ∈ w150D6Samples0183) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0183.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0183, List.all_append, Bool.and_self,
      w150D6Samples0183Chunk01_third, w150D6Samples0183Chunk02_third, w150D6Samples0183Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0183_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0183) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0183.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0183, List.all_append, Bool.and_self,
      w150D6Samples0183Chunk01_fourth, w150D6Samples0183Chunk02_fourth, w150D6Samples0183Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0183_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0183) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0183.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0183, List.all_append, Bool.and_self,
      w150D6Samples0183Chunk01_fifth, w150D6Samples0183Chunk02_fifth, w150D6Samples0183Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0184Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4798, 4866, 5308, 5512, 5954, 9562], 10⟩, ⟨⟨0, 92461640⟩, ⟨0, 192000000⟩, ⟨0, 42153940⟩, ⟨185333444, 0⟩, ⟨98390954, 0⟩⟩⟩]

theorem w150D6Samples0184Chunk01_first : w150D6Samples0184Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk01_second : w150D6Samples0184Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk01_third : w150D6Samples0184Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk01_fourth : w150D6Samples0184Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk01_fifth : w150D6Samples0184Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0184Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4815, 4917, 5376, 5580, 5886, 9426], 10⟩, ⟨⟨0, 91538560⟩, ⟨0, 192000000⟩, ⟨0, 21846248⟩, ⟨166666776, 0⟩, ⟨79342238, 0⟩⟩⟩]

theorem w150D6Samples0184Chunk02_first : w150D6Samples0184Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk02_second : w150D6Samples0184Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk02_third : w150D6Samples0184Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk02_fourth : w150D6Samples0184Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk02_fifth : w150D6Samples0184Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0184Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4832, 5002, 5308, 5512, 5954, 9392], 10⟩, ⟨⟨0, 91538560⟩, ⟨0, 192000000⟩, ⟨0, 21846248⟩, ⟨166666776, 0⟩, ⟨79342238, 0⟩⟩⟩]

theorem w150D6Samples0184Chunk03_first : w150D6Samples0184Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk03_second : w150D6Samples0184Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk03_third : w150D6Samples0184Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk03_fourth : w150D6Samples0184Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0184Chunk03_fifth : w150D6Samples0184Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0184 : List (SampleRow 6) :=
  w150D6Samples0184Chunk01 ++ w150D6Samples0184Chunk02 ++ w150D6Samples0184Chunk03

theorem w150D6Samples0184_first {row : SampleRow 6} (h : row ∈ w150D6Samples0184) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0184.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0184, List.all_append, Bool.and_self,
      w150D6Samples0184Chunk01_first, w150D6Samples0184Chunk02_first, w150D6Samples0184Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0184_second {row : SampleRow 6} (h : row ∈ w150D6Samples0184) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0184.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0184, List.all_append, Bool.and_self,
      w150D6Samples0184Chunk01_second, w150D6Samples0184Chunk02_second, w150D6Samples0184Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0184_third {row : SampleRow 6} (h : row ∈ w150D6Samples0184) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0184.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0184, List.all_append, Bool.and_self,
      w150D6Samples0184Chunk01_third, w150D6Samples0184Chunk02_third, w150D6Samples0184Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0184_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0184) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0184.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0184, List.all_append, Bool.and_self,
      w150D6Samples0184Chunk01_fourth, w150D6Samples0184Chunk02_fourth, w150D6Samples0184Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0184_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0184) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0184.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0184, List.all_append, Bool.and_self,
      w150D6Samples0184Chunk01_fifth, w150D6Samples0184Chunk02_fifth, w150D6Samples0184Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
