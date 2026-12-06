import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0171Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2754, 2772, 2784, 3930, 3948, 5412], 6⟩, ⟨⟨0, 122000088⟩, ⟨0, 192000000⟩, ⟨0, 29230860⟩, ⟨92000116, 0⟩, ⟨79524290, 0⟩⟩⟩]

theorem w150D6Samples0171Chunk01_first : w150D6Samples0171Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk01_second : w150D6Samples0171Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk01_third : w150D6Samples0171Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk01_fourth : w150D6Samples0171Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk01_fifth : w150D6Samples0171Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0171Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2758, 2764, 2776, 3942, 3948, 5412], 6⟩, ⟨⟨0, 129846240⟩, ⟨0, 192000000⟩, ⟨0, 36153936⟩, ⟨78000118, 0⟩, ⟨84331982, 0⟩⟩⟩]

theorem w150D6Samples0171Chunk02_first : w150D6Samples0171Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk02_second : w150D6Samples0171Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk02_third : w150D6Samples0171Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk02_fourth : w150D6Samples0171Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk02_fifth : w150D6Samples0171Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0171Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4206, 4682, 4784, 4835, 4937, 8956], 9⟩, ⟨⟨0, 77230876⟩, ⟨0, 192000000⟩, ⟨0, 38461634⟩, ⟨222666774, 0⟩, ⟨98299928, 0⟩⟩⟩]

theorem w150D6Samples0171Chunk03_first : w150D6Samples0171Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk03_second : w150D6Samples0171Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk03_third : w150D6Samples0171Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk03_fourth : w150D6Samples0171Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0171Chunk03_fifth : w150D6Samples0171Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0171 : List (SampleRow 6) :=
  w150D6Samples0171Chunk01 ++ w150D6Samples0171Chunk02 ++ w150D6Samples0171Chunk03

theorem w150D6Samples0171_first {row : SampleRow 6} (h : row ∈ w150D6Samples0171) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0171.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0171, List.all_append, Bool.and_self,
      w150D6Samples0171Chunk01_first, w150D6Samples0171Chunk02_first, w150D6Samples0171Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0171_second {row : SampleRow 6} (h : row ∈ w150D6Samples0171) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0171.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0171, List.all_append, Bool.and_self,
      w150D6Samples0171Chunk01_second, w150D6Samples0171Chunk02_second, w150D6Samples0171Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0171_third {row : SampleRow 6} (h : row ∈ w150D6Samples0171) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0171.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0171, List.all_append, Bool.and_self,
      w150D6Samples0171Chunk01_third, w150D6Samples0171Chunk02_third, w150D6Samples0171Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0171_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0171) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0171.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0171, List.all_append, Bool.and_self,
      w150D6Samples0171Chunk01_fourth, w150D6Samples0171Chunk02_fourth, w150D6Samples0171Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0171_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0171) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0171.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0171, List.all_append, Bool.and_self,
      w150D6Samples0171Chunk01_fifth, w150D6Samples0171Chunk02_fifth, w150D6Samples0171Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0172Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3345, 3566, 3668, 3719, 3872, 7030], 7⟩, ⟨⟨0, 77692416⟩, ⟨0, 192000000⟩, ⟨0, 48615480⟩, ⟨232000108, 0⟩, ⟨107824286, 0⟩⟩⟩]

theorem w150D6Samples0172Chunk01_first : w150D6Samples0172Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk01_second : w150D6Samples0172Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk01_third : w150D6Samples0172Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk01_fourth : w150D6Samples0172Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk01_fifth : w150D6Samples0172Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0172Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3447, 3532, 3634, 3736, 3787, 7064], 7⟩, ⟨⟨0, 78153956⟩, ⟨0, 192000000⟩, ⟨0, 58769326⟩, ⟨241333442, 0⟩, ⟨117348644, 0⟩⟩⟩]

theorem w150D6Samples0172Chunk02_first : w150D6Samples0172Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk02_second : w150D6Samples0172Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk02_third : w150D6Samples0172Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk02_fourth : w150D6Samples0172Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk02_fifth : w150D6Samples0172Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0172Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2855, 3076, 3178, 3280, 3348, 5863], 6⟩, ⟨⟨0, 76769336⟩, ⟨0, 192000000⟩, ⟨0, 28307788⟩, ⟨213333440, 0⟩, ⟨88775570, 0⟩⟩⟩]

theorem w150D6Samples0172Chunk03_first : w150D6Samples0172Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk03_second : w150D6Samples0172Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk03_third : w150D6Samples0172Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk03_fourth : w150D6Samples0172Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0172Chunk03_fifth : w150D6Samples0172Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0172 : List (SampleRow 6) :=
  w150D6Samples0172Chunk01 ++ w150D6Samples0172Chunk02 ++ w150D6Samples0172Chunk03

theorem w150D6Samples0172_first {row : SampleRow 6} (h : row ∈ w150D6Samples0172) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0172.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0172, List.all_append, Bool.and_self,
      w150D6Samples0172Chunk01_first, w150D6Samples0172Chunk02_first, w150D6Samples0172Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0172_second {row : SampleRow 6} (h : row ∈ w150D6Samples0172) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0172.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0172, List.all_append, Bool.and_self,
      w150D6Samples0172Chunk01_second, w150D6Samples0172Chunk02_second, w150D6Samples0172Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0172_third {row : SampleRow 6} (h : row ∈ w150D6Samples0172) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0172.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0172, List.all_append, Bool.and_self,
      w150D6Samples0172Chunk01_third, w150D6Samples0172Chunk02_third, w150D6Samples0172Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0172_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0172) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0172.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0172, List.all_append, Bool.and_self,
      w150D6Samples0172Chunk01_fourth, w150D6Samples0172Chunk02_fourth, w150D6Samples0172Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0172_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0172) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0172.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0172, List.all_append, Bool.and_self,
      w150D6Samples0172Chunk01_fifth, w150D6Samples0172Chunk02_fifth, w150D6Samples0172Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
