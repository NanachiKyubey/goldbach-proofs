import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0298Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5622, 5822, 6122, 6722, 8016, 10896], 12⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 35179574⟩, ⟨144000074, 0⟩, ⟨81179436, 0⟩⟩⟩]

theorem w150D6Samples0298Chunk01_first : w150D6Samples0298Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0298Chunk01_second : w150D6Samples0298Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0298Chunk01_third : w150D6Samples0298Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0298Chunk01_fourth : w150D6Samples0298Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0298Chunk01_fifth : w150D6Samples0298Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0298 : List (SampleRow 6) :=
  w150D6Samples0298Chunk01

theorem w150D6Samples0298_first {row : SampleRow 6} (h : row ∈ w150D6Samples0298) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0298.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0298, List.all_append, Bool.and_self,
      w150D6Samples0298Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0298_second {row : SampleRow 6} (h : row ∈ w150D6Samples0298) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0298.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0298, List.all_append, Bool.and_self,
      w150D6Samples0298Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0298_third {row : SampleRow 6} (h : row ∈ w150D6Samples0298) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0298.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0298, List.all_append, Bool.and_self,
      w150D6Samples0298Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0298_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0298) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0298.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0298, List.all_append, Bool.and_self,
      w150D6Samples0298Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0298_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0298) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0298.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0298, List.all_append, Bool.and_self,
      w150D6Samples0298Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0299Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4572, 4596, 5112, 6072, 6624, 9024], 10⟩, ⟨⟨0, 127692388⟩, ⟨0, 192000000⟩, ⟨0, 46153934⟩, ⟨112666740, 0⟩, ⟨93432640, 0⟩⟩⟩]

theorem w150D6Samples0299Chunk01_first : w150D6Samples0299Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk01_second : w150D6Samples0299Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk01_third : w150D6Samples0299Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk01_fourth : w150D6Samples0299Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk01_fifth : w150D6Samples0299Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0299Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2748, 2760, 2778, 3930, 3972, 5412], 6⟩, ⟨⟨0, 127230848⟩, ⟨0, 192000000⟩, ⟨0, 36000088⟩, ⟨103333406, 0⟩, ⟨84408922, 0⟩⟩⟩]

theorem w150D6Samples0299Chunk02_first : w150D6Samples0299Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk02_second : w150D6Samples0299Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk02_third : w150D6Samples0299Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk02_fourth : w150D6Samples0299Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk02_fifth : w150D6Samples0299Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0299Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2742, 2760, 2772, 3942, 3972, 5412], 6⟩, ⟨⟨0, 132461616⟩, ⟨0, 192000000⟩, ⟨0, 40923164⟩, ⟨86666740, 0⟩, ⟨88201870, 0⟩⟩⟩]

theorem w150D6Samples0299Chunk03_first : w150D6Samples0299Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk03_second : w150D6Samples0299Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk03_third : w150D6Samples0299Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk03_fourth : w150D6Samples0299Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0299Chunk03_fifth : w150D6Samples0299Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0299 : List (SampleRow 6) :=
  w150D6Samples0299Chunk01 ++ w150D6Samples0299Chunk02 ++ w150D6Samples0299Chunk03

theorem w150D6Samples0299_first {row : SampleRow 6} (h : row ∈ w150D6Samples0299) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0299.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0299, List.all_append, Bool.and_self,
      w150D6Samples0299Chunk01_first, w150D6Samples0299Chunk02_first, w150D6Samples0299Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0299_second {row : SampleRow 6} (h : row ∈ w150D6Samples0299) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0299.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0299, List.all_append, Bool.and_self,
      w150D6Samples0299Chunk01_second, w150D6Samples0299Chunk02_second, w150D6Samples0299Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0299_third {row : SampleRow 6} (h : row ∈ w150D6Samples0299) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0299.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0299, List.all_append, Bool.and_self,
      w150D6Samples0299Chunk01_third, w150D6Samples0299Chunk02_third, w150D6Samples0299Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0299_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0299) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0299.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0299, List.all_append, Bool.and_self,
      w150D6Samples0299Chunk01_fourth, w150D6Samples0299Chunk02_fourth, w150D6Samples0299Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0299_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0299) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0299.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0299, List.all_append, Bool.and_self,
      w150D6Samples0299Chunk01_fifth, w150D6Samples0299Chunk02_fifth, w150D6Samples0299Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0300Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2746, 2752, 2764, 3954, 3972, 5412], 6⟩, ⟨⟨0, 137692384⟩, ⟨0, 192000000⟩, ⟨0, 45846240⟩, ⟨70000074, 0⟩, ⟨91994818, 0⟩⟩⟩]

theorem w150D6Samples0300Chunk01_first : w150D6Samples0300Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0300Chunk01_second : w150D6Samples0300Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0300Chunk01_third : w150D6Samples0300Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0300Chunk01_fourth : w150D6Samples0300Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0300Chunk01_fifth : w150D6Samples0300Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0300 : List (SampleRow 6) :=
  w150D6Samples0300Chunk01

theorem w150D6Samples0300_first {row : SampleRow 6} (h : row ∈ w150D6Samples0300) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0300.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0300, List.all_append, Bool.and_self,
      w150D6Samples0300Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0300_second {row : SampleRow 6} (h : row ∈ w150D6Samples0300) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0300.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0300, List.all_append, Bool.and_self,
      w150D6Samples0300Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0300_third {row : SampleRow 6} (h : row ∈ w150D6Samples0300) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0300.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0300, List.all_append, Bool.and_self,
      w150D6Samples0300Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0300_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0300) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0300.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0300, List.all_append, Bool.and_self,
      w150D6Samples0300Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0300_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0300) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0300.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0300, List.all_append, Bool.and_self,
      w150D6Samples0300Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0301Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8403, 8599, 8893, 9481, 11988, 17436], 18⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 35179574⟩, ⟨144000074, 0⟩, ⟨81179436, 0⟩⟩⟩]

theorem w150D6Samples0301Chunk01_first : w150D6Samples0301Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0301Chunk01_second : w150D6Samples0301Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0301Chunk01_third : w150D6Samples0301Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0301Chunk01_fourth : w150D6Samples0301Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0301Chunk01_fifth : w150D6Samples0301Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0301 : List (SampleRow 6) :=
  w150D6Samples0301Chunk01

theorem w150D6Samples0301_first {row : SampleRow 6} (h : row ∈ w150D6Samples0301) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0301.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0301, List.all_append, Bool.and_self,
      w150D6Samples0301Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0301_second {row : SampleRow 6} (h : row ∈ w150D6Samples0301) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0301.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0301, List.all_append, Bool.and_self,
      w150D6Samples0301Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0301_third {row : SampleRow 6} (h : row ∈ w150D6Samples0301) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0301.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0301, List.all_append, Bool.and_self,
      w150D6Samples0301Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0301_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0301) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0301.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0301, List.all_append, Bool.and_self,
      w150D6Samples0301Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0301_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0301) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0301.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0301, List.all_append, Bool.and_self,
      w150D6Samples0301Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
