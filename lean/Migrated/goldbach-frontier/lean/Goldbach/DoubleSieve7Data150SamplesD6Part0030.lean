import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0144Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2772, 3276, 3432, 3456, 3936, 4728], 6⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 73384718⟩, ⟨66000118, 0⟩, ⟨81334120, 0⟩⟩⟩]

theorem w150D6Samples0144Chunk01_first : w150D6Samples0144Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0144Chunk01_second : w150D6Samples0144Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0144Chunk01_third : w150D6Samples0144Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0144Chunk01_fourth : w150D6Samples0144Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0144Chunk01_fifth : w150D6Samples0144Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0144Chunk02 : List (SampleRow 6) := [
  ⟨⟨![6442, 7198, 7354, 7402, 8126, 10278], 13⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 68461642⟩, ⟨68666784, 0⟩, ⟨74807624, 0⟩⟩⟩]

theorem w150D6Samples0144Chunk02_first : w150D6Samples0144Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0144Chunk02_second : w150D6Samples0144Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0144Chunk02_third : w150D6Samples0144Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0144Chunk02_fourth : w150D6Samples0144Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0144Chunk02_fifth : w150D6Samples0144Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0144 : List (SampleRow 6) :=
  w150D6Samples0144Chunk01 ++ w150D6Samples0144Chunk02

theorem w150D6Samples0144_first {row : SampleRow 6} (h : row ∈ w150D6Samples0144) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0144.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0144, List.all_append, Bool.and_self,
      w150D6Samples0144Chunk01_first, w150D6Samples0144Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0144_second {row : SampleRow 6} (h : row ∈ w150D6Samples0144) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0144.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0144, List.all_append, Bool.and_self,
      w150D6Samples0144Chunk01_second, w150D6Samples0144Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0144_third {row : SampleRow 6} (h : row ∈ w150D6Samples0144) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0144.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0144, List.all_append, Bool.and_self,
      w150D6Samples0144Chunk01_third, w150D6Samples0144Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0144_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0144) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0144.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0144, List.all_append, Bool.and_self,
      w150D6Samples0144Chunk01_fourth, w150D6Samples0144Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0144_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0144) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0144.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0144, List.all_append, Bool.and_self,
      w150D6Samples0144Chunk01_fifth, w150D6Samples0144Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0145Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5306, 5518, 5650, 7141, 7207, 8778], 11⟩, ⟨⟨0, 172307794⟩, ⟨0, 240000000⟩, ⟨0, 88461640⟩, ⟨80666786, 0⟩, ⟨97384974, 0⟩⟩⟩]

theorem w150D6Samples0145Chunk01_first : w150D6Samples0145Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0145Chunk01_second : w150D6Samples0145Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0145Chunk01_third : w150D6Samples0145Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0145Chunk01_fourth : w150D6Samples0145Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0145Chunk01_fifth : w150D6Samples0145Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0145Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3459, 3486, 3540, 4566, 4593, 5556], 7⟩, ⟨⟨0, 172307794⟩, ⟨0, 240000000⟩, ⟨0, 93384716⟩, ⟨78000120, 0⟩, ⟨103911470, 0⟩⟩⟩]

theorem w150D6Samples0145Chunk02_first : w150D6Samples0145Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0145Chunk02_second : w150D6Samples0145Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0145Chunk02_third : w150D6Samples0145Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0145Chunk02_fourth : w150D6Samples0145Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0145Chunk02_fifth : w150D6Samples0145Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0145 : List (SampleRow 6) :=
  w150D6Samples0145Chunk01 ++ w150D6Samples0145Chunk02

theorem w150D6Samples0145_first {row : SampleRow 6} (h : row ∈ w150D6Samples0145) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0145.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0145, List.all_append, Bool.and_self,
      w150D6Samples0145Chunk01_first, w150D6Samples0145Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0145_second {row : SampleRow 6} (h : row ∈ w150D6Samples0145) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0145.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0145, List.all_append, Bool.and_self,
      w150D6Samples0145Chunk01_second, w150D6Samples0145Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0145_third {row : SampleRow 6} (h : row ∈ w150D6Samples0145) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0145.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0145, List.all_append, Bool.and_self,
      w150D6Samples0145Chunk01_third, w150D6Samples0145Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0145_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0145) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0145.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0145, List.all_append, Bool.and_self,
      w150D6Samples0145Chunk01_fourth, w150D6Samples0145Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0145_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0145) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0145.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0145, List.all_append, Bool.and_self,
      w150D6Samples0145Chunk01_fifth, w150D6Samples0145Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0146Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8294, 8440, 9043, 10837, 10978, 13608], 17⟩, ⟨⟨0, 172307794⟩, ⟨0, 240000000⟩, ⟨0, 83538564⟩, ⟨83333452, 0⟩, ⟨90858478, 0⟩⟩⟩]

theorem w150D6Samples0146Chunk01_first : w150D6Samples0146Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0146Chunk01_second : w150D6Samples0146Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0146Chunk01_third : w150D6Samples0146Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0146Chunk01_fourth : w150D6Samples0146Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0146Chunk01_fifth : w150D6Samples0146Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0146 : List (SampleRow 6) :=
  w150D6Samples0146Chunk01

theorem w150D6Samples0146_first {row : SampleRow 6} (h : row ∈ w150D6Samples0146) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0146.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0146, List.all_append, Bool.and_self,
      w150D6Samples0146Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0146_second {row : SampleRow 6} (h : row ∈ w150D6Samples0146) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0146.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0146, List.all_append, Bool.and_self,
      w150D6Samples0146Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0146_third {row : SampleRow 6} (h : row ∈ w150D6Samples0146) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0146.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0146, List.all_append, Bool.and_self,
      w150D6Samples0146Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0146_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0146) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0146.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0146, List.all_append, Bool.and_self,
      w150D6Samples0146Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0146_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0146) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0146.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0146, List.all_append, Bool.and_self,
      w150D6Samples0146Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0147Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11790, 12005, 12275, 15162, 15430, 19738], 24⟩, ⟨⟨0, 172307794⟩, ⟨0, 240000000⟩, ⟨0, 78615488⟩, ⟨86000118, 0⟩, ⟨84331982, 0⟩⟩⟩]

theorem w150D6Samples0147Chunk01_first : w150D6Samples0147Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0147Chunk01_second : w150D6Samples0147Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0147Chunk01_third : w150D6Samples0147Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0147Chunk01_fourth : w150D6Samples0147Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0147Chunk01_fifth : w150D6Samples0147Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0147 : List (SampleRow 6) :=
  w150D6Samples0147Chunk01

theorem w150D6Samples0147_first {row : SampleRow 6} (h : row ∈ w150D6Samples0147) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0147.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0147, List.all_append, Bool.and_self,
      w150D6Samples0147Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0147_second {row : SampleRow 6} (h : row ∈ w150D6Samples0147) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0147.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0147, List.all_append, Bool.and_self,
      w150D6Samples0147Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0147_third {row : SampleRow 6} (h : row ∈ w150D6Samples0147) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0147.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0147, List.all_append, Bool.and_self,
      w150D6Samples0147Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0147_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0147) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0147.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0147, List.all_append, Bool.and_self,
      w150D6Samples0147Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0147_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0147) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0147.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0147, List.all_append, Bool.and_self,
      w150D6Samples0147Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
