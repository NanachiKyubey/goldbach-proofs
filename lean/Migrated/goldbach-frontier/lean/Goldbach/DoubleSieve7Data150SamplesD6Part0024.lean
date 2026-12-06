import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0111Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6845, 6962, 8384, 8495, 8584, 11130], 14⟩, ⟨⟨0, 140461646⟩, ⟨0, 240000000⟩, ⟨0, 45692414⟩, ⟨122000110, 0⟩, ⟨62103352, 0⟩⟩⟩]

theorem w150D6Samples0111Chunk01_first : w150D6Samples0111Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0111Chunk01_second : w150D6Samples0111Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0111Chunk01_third : w150D6Samples0111Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0111Chunk01_fourth : w150D6Samples0111Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0111Chunk01_fifth : w150D6Samples0111Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0111 : List (SampleRow 6) :=
  w150D6Samples0111Chunk01

theorem w150D6Samples0111_first {row : SampleRow 6} (h : row ∈ w150D6Samples0111) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0111.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0111, List.all_append, Bool.and_self,
      w150D6Samples0111Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0111_second {row : SampleRow 6} (h : row ∈ w150D6Samples0111) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0111.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0111, List.all_append, Bool.and_self,
      w150D6Samples0111Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0111_third {row : SampleRow 6} (h : row ∈ w150D6Samples0111) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0111.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0111, List.all_append, Bool.and_self,
      w150D6Samples0111Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0111_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0111) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0111.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0111, List.all_append, Bool.and_self,
      w150D6Samples0111Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0111_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0111) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0111.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0111, List.all_append, Bool.and_self,
      w150D6Samples0111Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0112Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10478, 10904, 12017, 12181, 12319, 17701], 21⟩, ⟨⟨0, 140461646⟩, ⟨0, 240000000⟩, ⟨0, 40769338⟩, ⟨124666776, 0⟩, ⟨55576856, 0⟩⟩⟩]

theorem w150D6Samples0112Chunk01_first : w150D6Samples0112Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0112Chunk01_second : w150D6Samples0112Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0112Chunk01_third : w150D6Samples0112Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0112Chunk01_fourth : w150D6Samples0112Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0112Chunk01_fifth : w150D6Samples0112Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0112 : List (SampleRow 6) :=
  w150D6Samples0112Chunk01

theorem w150D6Samples0112_first {row : SampleRow 6} (h : row ∈ w150D6Samples0112) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0112.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0112, List.all_append, Bool.and_self,
      w150D6Samples0112Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0112_second {row : SampleRow 6} (h : row ∈ w150D6Samples0112) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0112.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0112, List.all_append, Bool.and_self,
      w150D6Samples0112Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0112_third {row : SampleRow 6} (h : row ∈ w150D6Samples0112) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0112.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0112, List.all_append, Bool.and_self,
      w150D6Samples0112Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0112_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0112) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0112.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0112, List.all_append, Bool.and_self,
      w150D6Samples0112Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0112_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0112) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0112.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0112, List.all_append, Bool.and_self,
      w150D6Samples0112Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0113Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2796, 3108, 3198, 3378, 3810, 5310], 6⟩, ⟨⟨0, 141846266⟩, ⟨0, 240000000⟩, ⟨0, 71230876⟩, ⟨176666778, 0⟩, ⟨84149930, 0⟩⟩⟩]

theorem w150D6Samples0113Chunk01_first : w150D6Samples0113Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0113Chunk01_second : w150D6Samples0113Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0113Chunk01_third : w150D6Samples0113Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0113Chunk01_fourth : w150D6Samples0113Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0113Chunk01_fifth : w150D6Samples0113Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0113Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4771, 5089, 5356, 5692, 6221, 8871], 10⟩, ⟨⟨0, 141384726⟩, ⟨0, 240000000⟩, ⟨0, 61077030⟩, ⟨159333444, 0⟩, ⟨74625572, 0⟩⟩⟩]

theorem w150D6Samples0113Chunk02_first : w150D6Samples0113Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0113Chunk02_second : w150D6Samples0113Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0113Chunk02_third : w150D6Samples0113Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0113Chunk02_fourth : w150D6Samples0113Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0113Chunk02_fifth : w150D6Samples0113Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0113 : List (SampleRow 6) :=
  w150D6Samples0113Chunk01 ++ w150D6Samples0113Chunk02

theorem w150D6Samples0113_first {row : SampleRow 6} (h : row ∈ w150D6Samples0113) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0113.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0113, List.all_append, Bool.and_self,
      w150D6Samples0113Chunk01_first, w150D6Samples0113Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0113_second {row : SampleRow 6} (h : row ∈ w150D6Samples0113) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0113.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0113, List.all_append, Bool.and_self,
      w150D6Samples0113Chunk01_second, w150D6Samples0113Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0113_third {row : SampleRow 6} (h : row ∈ w150D6Samples0113) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0113.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0113, List.all_append, Bool.and_self,
      w150D6Samples0113Chunk01_third, w150D6Samples0113Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0113_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0113) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0113.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0113, List.all_append, Bool.and_self,
      w150D6Samples0113Chunk01_fourth, w150D6Samples0113Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0113_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0113) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0113.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0113, List.all_append, Bool.and_self,
      w150D6Samples0113Chunk01_fifth, w150D6Samples0113Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0114Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5831, 6221, 6308, 6916, 7309, 10615], 12⟩, ⟨⟨0, 140923186⟩, ⟨0, 240000000⟩, ⟨0, 50923184⟩, ⟨142000110, 0⟩, ⟨65101214, 0⟩⟩⟩]

theorem w150D6Samples0114Chunk01_first : w150D6Samples0114Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0114Chunk01_second : w150D6Samples0114Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0114Chunk01_third : w150D6Samples0114Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0114Chunk01_fourth : w150D6Samples0114Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0114Chunk01_fifth : w150D6Samples0114Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0114 : List (SampleRow 6) :=
  w150D6Samples0114Chunk01

theorem w150D6Samples0114_first {row : SampleRow 6} (h : row ∈ w150D6Samples0114) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0114.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0114, List.all_append, Bool.and_self,
      w150D6Samples0114Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0114_second {row : SampleRow 6} (h : row ∈ w150D6Samples0114) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0114.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0114, List.all_append, Bool.and_self,
      w150D6Samples0114Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0114_third {row : SampleRow 6} (h : row ∈ w150D6Samples0114) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0114.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0114, List.all_append, Bool.and_self,
      w150D6Samples0114Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0114_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0114) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0114.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0114, List.all_append, Bool.and_self,
      w150D6Samples0114Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0114_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0114) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0114.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0114, List.all_append, Bool.and_self,
      w150D6Samples0114Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0115Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5993, 6461, 6536, 6628, 7057, 10525], 12⟩, ⟨⟨0, 140461646⟩, ⟨0, 240000000⟩, ⟨0, 40769338⟩, ⟨124666776, 0⟩, ⟨55576856, 0⟩⟩⟩]

theorem w150D6Samples0115Chunk01_first : w150D6Samples0115Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0115Chunk01_second : w150D6Samples0115Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0115Chunk01_third : w150D6Samples0115Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0115Chunk01_fourth : w150D6Samples0115Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0115Chunk01_fifth : w150D6Samples0115Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0115 : List (SampleRow 6) :=
  w150D6Samples0115Chunk01

theorem w150D6Samples0115_first {row : SampleRow 6} (h : row ∈ w150D6Samples0115) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0115.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0115, List.all_append, Bool.and_self,
      w150D6Samples0115Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0115_second {row : SampleRow 6} (h : row ∈ w150D6Samples0115) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0115.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0115, List.all_append, Bool.and_self,
      w150D6Samples0115Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0115_third {row : SampleRow 6} (h : row ∈ w150D6Samples0115) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0115.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0115, List.all_append, Bool.and_self,
      w150D6Samples0115Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0115_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0115) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0115.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0115, List.all_append, Bool.and_self,
      w150D6Samples0115Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0115_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0115) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0115.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0115, List.all_append, Bool.and_self,
      w150D6Samples0115Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
