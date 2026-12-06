import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0387Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6091, 6271, 6361, 6818, 8321, 9338], 12⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨120000130, 0⟩, ⟨94561490, 0⟩⟩⟩]

theorem w150D6Samples0387Chunk01_first : w150D6Samples0387Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0387Chunk01_second : w150D6Samples0387Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0387Chunk01_third : w150D6Samples0387Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0387Chunk01_fourth : w150D6Samples0387Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0387Chunk01_fifth : w150D6Samples0387Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0387Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4985, 5393, 5444, 5648, 7214, 7316], 10⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨105333462, 0⟩, ⟨84492260, 0⟩⟩⟩]

theorem w150D6Samples0387Chunk02_first : w150D6Samples0387Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0387Chunk02_second : w150D6Samples0387Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0387Chunk02_third : w150D6Samples0387Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0387Chunk02_fourth : w150D6Samples0387Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0387Chunk02_fifth : w150D6Samples0387Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0387 : List (SampleRow 6) :=
  w150D6Samples0387Chunk01 ++ w150D6Samples0387Chunk02

theorem w150D6Samples0387_first {row : SampleRow 6} (h : row ∈ w150D6Samples0387) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0387.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0387, List.all_append, Bool.and_self,
      w150D6Samples0387Chunk01_first, w150D6Samples0387Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0387_second {row : SampleRow 6} (h : row ∈ w150D6Samples0387) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0387.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0387, List.all_append, Bool.and_self,
      w150D6Samples0387Chunk01_second, w150D6Samples0387Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0387_third {row : SampleRow 6} (h : row ∈ w150D6Samples0387) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0387.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0387, List.all_append, Bool.and_self,
      w150D6Samples0387Chunk01_third, w150D6Samples0387Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0387_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0387) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0387.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0387, List.all_append, Bool.and_self,
      w150D6Samples0387Chunk01_fourth, w150D6Samples0387Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0387_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0387) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0387.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0387, List.all_append, Bool.and_self,
      w150D6Samples0387Chunk01_fifth, w150D6Samples0387Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0388Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5053, 5359, 5410, 5682, 7163, 7333], 10⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨105333462, 0⟩, ⟨84492260, 0⟩⟩⟩]

theorem w150D6Samples0388Chunk01_first : w150D6Samples0388Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk01_second : w150D6Samples0388Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk01_third : w150D6Samples0388Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk01_fourth : w150D6Samples0388Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk01_fifth : w150D6Samples0388Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0388Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5121, 5325, 5376, 5716, 7197, 7265], 10⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨105333462, 0⟩, ⟨84492260, 0⟩⟩⟩]

theorem w150D6Samples0388Chunk02_first : w150D6Samples0388Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk02_second : w150D6Samples0388Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk02_third : w150D6Samples0388Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk02_fourth : w150D6Samples0388Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk02_fifth : w150D6Samples0388Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0388Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3076, 3178, 3280, 3348, 4223, 4495], 6⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨105333462, 0⟩, ⟨84492260, 0⟩⟩⟩]

theorem w150D6Samples0388Chunk03_first : w150D6Samples0388Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk03_second : w150D6Samples0388Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk03_third : w150D6Samples0388Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk03_fourth : w150D6Samples0388Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0388Chunk03_fifth : w150D6Samples0388Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0388 : List (SampleRow 6) :=
  w150D6Samples0388Chunk01 ++ w150D6Samples0388Chunk02 ++ w150D6Samples0388Chunk03

theorem w150D6Samples0388_first {row : SampleRow 6} (h : row ∈ w150D6Samples0388) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0388.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0388, List.all_append, Bool.and_self,
      w150D6Samples0388Chunk01_first, w150D6Samples0388Chunk02_first, w150D6Samples0388Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0388_second {row : SampleRow 6} (h : row ∈ w150D6Samples0388) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0388.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0388, List.all_append, Bool.and_self,
      w150D6Samples0388Chunk01_second, w150D6Samples0388Chunk02_second, w150D6Samples0388Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0388_third {row : SampleRow 6} (h : row ∈ w150D6Samples0388) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0388.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0388, List.all_append, Bool.and_self,
      w150D6Samples0388Chunk01_third, w150D6Samples0388Chunk02_third, w150D6Samples0388Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0388_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0388) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0388.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0388, List.all_append, Bool.and_self,
      w150D6Samples0388Chunk01_fourth, w150D6Samples0388Chunk02_fourth, w150D6Samples0388Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0388_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0388) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0388.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0388, List.all_append, Bool.and_self,
      w150D6Samples0388Chunk01_fifth, w150D6Samples0388Chunk02_fifth, w150D6Samples0388Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0389Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7726, 8000, 8137, 8347, 10290, 11500], 15⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨105333462, 0⟩, ⟨84492260, 0⟩⟩⟩]

theorem w150D6Samples0389Chunk01_first : w150D6Samples0389Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0389Chunk01_second : w150D6Samples0389Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0389Chunk01_third : w150D6Samples0389Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0389Chunk01_fourth : w150D6Samples0389Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0389Chunk01_fifth : w150D6Samples0389Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0389 : List (SampleRow 6) :=
  w150D6Samples0389Chunk01

theorem w150D6Samples0389_first {row : SampleRow 6} (h : row ∈ w150D6Samples0389) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0389.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0389, List.all_append, Bool.and_self,
      w150D6Samples0389Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0389_second {row : SampleRow 6} (h : row ∈ w150D6Samples0389) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0389.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0389, List.all_append, Bool.and_self,
      w150D6Samples0389Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0389_third {row : SampleRow 6} (h : row ∈ w150D6Samples0389) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0389.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0389, List.all_append, Bool.and_self,
      w150D6Samples0389Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0389_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0389) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0389.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0389, List.all_append, Bool.and_self,
      w150D6Samples0389Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0389_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0389) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0389.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0389, List.all_append, Bool.and_self,
      w150D6Samples0389Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
