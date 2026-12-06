import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0561Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6418, 6446, 9274, 9302, 9428, 9532], 14⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨11922982, 0⟩, ⟨436444476, 0⟩, ⟨749026890, 0⟩⟩⟩]

theorem w150D6Samples0561Chunk01_first : w150D6Samples0561Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0561Chunk01_second : w150D6Samples0561Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0561Chunk01_third : w150D6Samples0561Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0561Chunk01_fourth : w150D6Samples0561Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0561Chunk01_fifth : w150D6Samples0561Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0561 : List (SampleRow 6) :=
  w150D6Samples0561Chunk01

theorem w150D6Samples0561_first {row : SampleRow 6} (h : row ∈ w150D6Samples0561) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0561.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0561, List.all_append, Bool.and_self,
      w150D6Samples0561Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0561_second {row : SampleRow 6} (h : row ∈ w150D6Samples0561) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0561.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0561, List.all_append, Bool.and_self,
      w150D6Samples0561Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0561_third {row : SampleRow 6} (h : row ∈ w150D6Samples0561) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0561.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0561, List.all_append, Bool.and_self,
      w150D6Samples0561Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0561_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0561) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0561.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0561, List.all_append, Bool.and_self,
      w150D6Samples0561Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0561_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0561) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0561.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0561, List.all_append, Bool.and_self,
      w150D6Samples0561Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0562Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2744, 2776, 3968, 3976, 4064, 4072], 6⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 665384700⟩, ⟨320888930, 0⟩, ⟨738135036, 0⟩⟩⟩]

theorem w150D6Samples0562Chunk01_first : w150D6Samples0562Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk01_second : w150D6Samples0562Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk01_third : w150D6Samples0562Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk01_fourth : w150D6Samples0562Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk01_fifth : w150D6Samples0562Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0562Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2744, 2760, 3968, 3984, 4064, 4080], 6⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 665384700⟩, ⟨320888930, 0⟩, ⟨738135036, 0⟩⟩⟩]

theorem w150D6Samples0562Chunk02_first : w150D6Samples0562Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk02_second : w150D6Samples0562Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk02_third : w150D6Samples0562Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk02_fourth : w150D6Samples0562Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk02_fifth : w150D6Samples0562Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0562Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4570, 4582, 6612, 6684, 6770, 6782], 10⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 665384700⟩, ⟨320888930, 0⟩, ⟨738135036, 0⟩⟩⟩]

theorem w150D6Samples0562Chunk03_first : w150D6Samples0562Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk03_second : w150D6Samples0562Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk03_third : w150D6Samples0562Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk03_fourth : w150D6Samples0562Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0562Chunk03_fifth : w150D6Samples0562Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0562 : List (SampleRow 6) :=
  w150D6Samples0562Chunk01 ++ w150D6Samples0562Chunk02 ++ w150D6Samples0562Chunk03

theorem w150D6Samples0562_first {row : SampleRow 6} (h : row ∈ w150D6Samples0562) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0562.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0562, List.all_append, Bool.and_self,
      w150D6Samples0562Chunk01_first, w150D6Samples0562Chunk02_first, w150D6Samples0562Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0562_second {row : SampleRow 6} (h : row ∈ w150D6Samples0562) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0562.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0562, List.all_append, Bool.and_self,
      w150D6Samples0562Chunk01_second, w150D6Samples0562Chunk02_second, w150D6Samples0562Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0562_third {row : SampleRow 6} (h : row ∈ w150D6Samples0562) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0562.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0562, List.all_append, Bool.and_self,
      w150D6Samples0562Chunk01_third, w150D6Samples0562Chunk02_third, w150D6Samples0562Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0562_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0562) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0562.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0562, List.all_append, Bool.and_self,
      w150D6Samples0562Chunk01_fourth, w150D6Samples0562Chunk02_fourth, w150D6Samples0562Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0562_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0562) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0562.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0562, List.all_append, Bool.and_self,
      w150D6Samples0562Chunk01_fifth, w150D6Samples0562Chunk02_fifth, w150D6Samples0562Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0563Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2744, 2752, 3968, 3976, 4064, 4096], 6⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨0, 665384700⟩, ⟨320888930, 0⟩, ⟨738135036, 0⟩⟩⟩]

theorem w150D6Samples0563Chunk01_first : w150D6Samples0563Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0563Chunk01_second : w150D6Samples0563Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0563Chunk01_third : w150D6Samples0563Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0563Chunk01_fourth : w150D6Samples0563Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0563Chunk01_fifth : w150D6Samples0563Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0563Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4572, 4596, 6624, 6724, 6736, 6748], 10⟩, ⟨⟨0, 64923154⟩, ⟨256000000, 0⟩, ⟨376307590, 0⟩, ⟨345333374, 0⟩, ⟨1064100768, 0⟩⟩⟩]

theorem w150D6Samples0563Chunk02_first : w150D6Samples0563Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0563Chunk02_second : w150D6Samples0563Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0563Chunk02_third : w150D6Samples0563Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0563Chunk02_fourth : w150D6Samples0563Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0563Chunk02_fifth : w150D6Samples0563Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0563 : List (SampleRow 6) :=
  w150D6Samples0563Chunk01 ++ w150D6Samples0563Chunk02

theorem w150D6Samples0563_first {row : SampleRow 6} (h : row ∈ w150D6Samples0563) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0563.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0563, List.all_append, Bool.and_self,
      w150D6Samples0563Chunk01_first, w150D6Samples0563Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0563_second {row : SampleRow 6} (h : row ∈ w150D6Samples0563) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0563.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0563, List.all_append, Bool.and_self,
      w150D6Samples0563Chunk01_second, w150D6Samples0563Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0563_third {row : SampleRow 6} (h : row ∈ w150D6Samples0563) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0563.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0563, List.all_append, Bool.and_self,
      w150D6Samples0563Chunk01_third, w150D6Samples0563Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0563_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0563) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0563.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0563, List.all_append, Bool.and_self,
      w150D6Samples0563Chunk01_fourth, w150D6Samples0563Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0563_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0563) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0563.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0563, List.all_append, Bool.and_self,
      w150D6Samples0563Chunk01_fifth, w150D6Samples0563Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
