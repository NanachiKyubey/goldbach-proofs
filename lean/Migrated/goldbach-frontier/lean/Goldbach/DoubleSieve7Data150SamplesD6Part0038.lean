import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0173Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5390, 5509, 5611, 5917, 6240, 10933], 11⟩, ⟨⟨0, 77230876⟩, ⟨0, 192000000⟩, ⟨0, 38461634⟩, ⟨222666774, 0⟩, ⟨98299928, 0⟩⟩⟩]

theorem w150D6Samples0173Chunk01_first : w150D6Samples0173Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk01_second : w150D6Samples0173Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk01_third : w150D6Samples0173Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk01_fourth : w150D6Samples0173Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk01_fifth : w150D6Samples0173Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0173Chunk02 : List (SampleRow 6) := [
  ⟨⟨![6438, 6489, 6591, 7016, 7271, 12995], 13⟩, ⟨⟨0, 77692416⟩, ⟨0, 192000000⟩, ⟨0, 48615480⟩, ⟨232000108, 0⟩, ⟨107824286, 0⟩⟩⟩]

theorem w150D6Samples0173Chunk02_first : w150D6Samples0173Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk02_second : w150D6Samples0173Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk02_third : w150D6Samples0173Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk02_fourth : w150D6Samples0173Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk02_fifth : w150D6Samples0173Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0173Chunk03 : List (SampleRow 6) := [
  ⟨⟨![3498, 3532, 3651, 3702, 3753, 7064], 7⟩, ⟨⟨0, 78615496⟩, ⟨0, 192000000⟩, ⟨0, 68923172⟩, ⟨250666776, 0⟩, ⟨126873002, 0⟩⟩⟩]

theorem w150D6Samples0173Chunk03_first : w150D6Samples0173Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk03_second : w150D6Samples0173Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk03_third : w150D6Samples0173Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk03_fourth : w150D6Samples0173Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0173Chunk03_fifth : w150D6Samples0173Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0173 : List (SampleRow 6) :=
  w150D6Samples0173Chunk01 ++ w150D6Samples0173Chunk02 ++ w150D6Samples0173Chunk03

theorem w150D6Samples0173_first {row : SampleRow 6} (h : row ∈ w150D6Samples0173) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0173.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0173, List.all_append, Bool.and_self,
      w150D6Samples0173Chunk01_first, w150D6Samples0173Chunk02_first, w150D6Samples0173Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0173_second {row : SampleRow 6} (h : row ∈ w150D6Samples0173) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0173.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0173, List.all_append, Bool.and_self,
      w150D6Samples0173Chunk01_second, w150D6Samples0173Chunk02_second, w150D6Samples0173Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0173_third {row : SampleRow 6} (h : row ∈ w150D6Samples0173) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0173.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0173, List.all_append, Bool.and_self,
      w150D6Samples0173Chunk01_third, w150D6Samples0173Chunk02_third, w150D6Samples0173Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0173_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0173) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0173.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0173, List.all_append, Bool.and_self,
      w150D6Samples0173Chunk01_fourth, w150D6Samples0173Chunk02_fourth, w150D6Samples0173Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0173_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0173) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0173.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0173, List.all_append, Bool.and_self,
      w150D6Samples0173Chunk01_fifth, w150D6Samples0173Chunk02_fifth, w150D6Samples0173Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0174Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4883, 5053, 5359, 5410, 5682, 9613], 10⟩, ⟨⟨0, 76307796⟩, ⟨0, 192000000⟩, ⟨0, 18153942⟩, ⟨204000106, 0⟩, ⟨79251212, 0⟩⟩⟩]

theorem w150D6Samples0174Chunk01_first : w150D6Samples0174Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk01_second : w150D6Samples0174Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk01_third : w150D6Samples0174Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk01_fourth : w150D6Samples0174Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk01_fifth : w150D6Samples0174Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0174Chunk02 : List (SampleRow 6) := [
  ⟨⟨![7908, 7976, 8316, 8571, 9166, 15663], 16⟩, ⟨⟨0, 76769336⟩, ⟨0, 192000000⟩, ⟨0, 28307788⟩, ⟨213333440, 0⟩, ⟨88775570, 0⟩⟩⟩]

theorem w150D6Samples0174Chunk02_first : w150D6Samples0174Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk02_second : w150D6Samples0174Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk02_third : w150D6Samples0174Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk02_fourth : w150D6Samples0174Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk02_fifth : w150D6Samples0174Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0174Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4934, 5036, 5393, 5444, 5648, 9545], 10⟩, ⟨⟨0, 75846256⟩, ⟨0, 192000000⟩, ⟨0, 8000096⟩, ⟨194666772, 0⟩, ⟨69726854, 0⟩⟩⟩]

theorem w150D6Samples0174Chunk03_first : w150D6Samples0174Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk03_second : w150D6Samples0174Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk03_third : w150D6Samples0174Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk03_fourth : w150D6Samples0174Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0174Chunk03_fifth : w150D6Samples0174Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0174 : List (SampleRow 6) :=
  w150D6Samples0174Chunk01 ++ w150D6Samples0174Chunk02 ++ w150D6Samples0174Chunk03

theorem w150D6Samples0174_first {row : SampleRow 6} (h : row ∈ w150D6Samples0174) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0174.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0174, List.all_append, Bool.and_self,
      w150D6Samples0174Chunk01_first, w150D6Samples0174Chunk02_first, w150D6Samples0174Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0174_second {row : SampleRow 6} (h : row ∈ w150D6Samples0174) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0174.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0174, List.all_append, Bool.and_self,
      w150D6Samples0174Chunk01_second, w150D6Samples0174Chunk02_second, w150D6Samples0174Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0174_third {row : SampleRow 6} (h : row ∈ w150D6Samples0174) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0174.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0174, List.all_append, Bool.and_self,
      w150D6Samples0174Chunk01_third, w150D6Samples0174Chunk02_third, w150D6Samples0174Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0174_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0174) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0174.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0174, List.all_append, Bool.and_self,
      w150D6Samples0174Chunk01_fourth, w150D6Samples0174Chunk02_fourth, w150D6Samples0174Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0174_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0174) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0174.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0174, List.all_append, Bool.and_self,
      w150D6Samples0174Chunk01_fifth, w150D6Samples0174Chunk02_fifth, w150D6Samples0174Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
