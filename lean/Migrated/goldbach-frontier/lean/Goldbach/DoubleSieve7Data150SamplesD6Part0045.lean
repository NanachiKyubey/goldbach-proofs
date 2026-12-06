import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0185Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5373, 5441, 5781, 5985, 6597, 10423], 11⟩, ⟨⟨0, 92000100⟩, ⟨0, 192000000⟩, ⟨0, 32000094⟩, ⟨176000110, 0⟩, ⟨88866596, 0⟩⟩⟩]

theorem w150D6Samples0185Chunk01_first : w150D6Samples0185Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk01_second : w150D6Samples0185Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk01_third : w150D6Samples0185Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk01_fourth : w150D6Samples0185Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk01_fifth : w150D6Samples0185Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0185Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4883, 4985, 5342, 5546, 5920, 9324], 10⟩, ⟨⟨0, 91077020⟩, ⟨0, 192000000⟩, ⟨0, 11692402⟩, ⟨157333442, 0⟩, ⟨69817880, 0⟩⟩⟩]

theorem w150D6Samples0185Chunk02_first : w150D6Samples0185Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk02_second : w150D6Samples0185Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk02_third : w150D6Samples0185Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk02_fourth : w150D6Samples0185Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk02_fifth : w150D6Samples0185Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0185Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4645, 4764, 5104, 5410, 6209, 9868], 10⟩, ⟨⟨0, 72692410⟩, ⟨0, 144000000⟩, ⟨0, 15794964⟩, ⟨181333444, 0⟩, ⟨75570442, 0⟩⟩⟩]

theorem w150D6Samples0185Chunk03_first : w150D6Samples0185Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk03_second : w150D6Samples0185Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk03_third : w150D6Samples0185Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk03_fourth : w150D6Samples0185Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0185Chunk03_fifth : w150D6Samples0185Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0185 : List (SampleRow 6) :=
  w150D6Samples0185Chunk01 ++ w150D6Samples0185Chunk02 ++ w150D6Samples0185Chunk03

theorem w150D6Samples0185_first {row : SampleRow 6} (h : row ∈ w150D6Samples0185) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0185.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0185, List.all_append, Bool.and_self,
      w150D6Samples0185Chunk01_first, w150D6Samples0185Chunk02_first, w150D6Samples0185Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0185_second {row : SampleRow 6} (h : row ∈ w150D6Samples0185) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0185.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0185, List.all_append, Bool.and_self,
      w150D6Samples0185Chunk01_second, w150D6Samples0185Chunk02_second, w150D6Samples0185Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0185_third {row : SampleRow 6} (h : row ∈ w150D6Samples0185) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0185.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0185, List.all_append, Bool.and_self,
      w150D6Samples0185Chunk01_third, w150D6Samples0185Chunk02_third, w150D6Samples0185Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0185_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0185) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0185.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0185, List.all_append, Bool.and_self,
      w150D6Samples0185Chunk01_fourth, w150D6Samples0185Chunk02_fourth, w150D6Samples0185Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0185_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0185) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0185.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0185, List.all_append, Bool.and_self,
      w150D6Samples0185Chunk01_fifth, w150D6Samples0185Chunk02_fifth, w150D6Samples0185Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0186Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5186, 5305, 5543, 5849, 6886, 10831], 11⟩, ⟨⟨0, 72230870⟩, ⟨0, 144000000⟩, ⟨0, 5641118⟩, ⟨172000110, 0⟩, ⟨66046084, 0⟩⟩⟩]

theorem w150D6Samples0186Chunk01_first : w150D6Samples0186Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk01_second : w150D6Samples0186Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk01_third : w150D6Samples0186Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk01_fourth : w150D6Samples0186Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk01_fifth : w150D6Samples0186Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0186Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2787, 2889, 3280, 3484, 3586, 5574], 6⟩, ⟨⟨0, 99384712⟩, ⟨0, 192000000⟩, ⟨0, 28769324⟩, ⟨152666778, 0⟩, ⟨84149930, 0⟩⟩⟩]

theorem w150D6Samples0186Chunk02_first : w150D6Samples0186Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk02_second : w150D6Samples0186Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk02_third : w150D6Samples0186Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk02_fourth : w150D6Samples0186Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk02_fifth : w150D6Samples0186Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0186Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2804, 3042, 3144, 3348, 3722, 5540], 6⟩, ⟨⟨0, 99384712⟩, ⟨0, 192000000⟩, ⟨0, 28769324⟩, ⟨152666778, 0⟩, ⟨84149930, 0⟩⟩⟩]

theorem w150D6Samples0186Chunk03_first : w150D6Samples0186Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk03_second : w150D6Samples0186Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk03_third : w150D6Samples0186Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk03_fourth : w150D6Samples0186Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0186Chunk03_fifth : w150D6Samples0186Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0186 : List (SampleRow 6) :=
  w150D6Samples0186Chunk01 ++ w150D6Samples0186Chunk02 ++ w150D6Samples0186Chunk03

theorem w150D6Samples0186_first {row : SampleRow 6} (h : row ∈ w150D6Samples0186) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0186.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0186, List.all_append, Bool.and_self,
      w150D6Samples0186Chunk01_first, w150D6Samples0186Chunk02_first, w150D6Samples0186Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0186_second {row : SampleRow 6} (h : row ∈ w150D6Samples0186) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0186.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0186, List.all_append, Bool.and_self,
      w150D6Samples0186Chunk01_second, w150D6Samples0186Chunk02_second, w150D6Samples0186Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0186_third {row : SampleRow 6} (h : row ∈ w150D6Samples0186) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0186.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0186, List.all_append, Bool.and_self,
      w150D6Samples0186Chunk01_third, w150D6Samples0186Chunk02_third, w150D6Samples0186Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0186_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0186) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0186.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0186, List.all_append, Bool.and_self,
      w150D6Samples0186Chunk01_fourth, w150D6Samples0186Chunk02_fourth, w150D6Samples0186Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0186_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0186) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0186.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0186, List.all_append, Bool.and_self,
      w150D6Samples0186Chunk01_fifth, w150D6Samples0186Chunk02_fifth, w150D6Samples0186Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
