import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0071Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10423, 10627, 10729, 10780, 11783, 11987, 12871], 22⟩, ⟨⟨0, 380231088⟩, ⟨0, 528000000⟩, ⟨0, 216461792⟩, ⟨743333656, 0⟩, ⟨288274136, 0⟩⟩⟩]

theorem w150D7Samples0071Chunk01_first : w150D7Samples0071Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0071Chunk01_second : w150D7Samples0071Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0071Chunk01_third : w150D7Samples0071Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0071Chunk01_fourth : w150D7Samples0071Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0071Chunk01_fifth : w150D7Samples0071Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0071Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10389, 10593, 10695, 10848, 11817, 12021, 12837], 22⟩, ⟨⟨0, 355384934⟩, ⟨0, 480000000⟩, ⟨0, 189487432⟩, ⟨730000322, 0⟩, ⟨265480548, 0⟩⟩⟩]

theorem w150D7Samples0071Chunk02_first : w150D7Samples0071Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0071Chunk02_second : w150D7Samples0071Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0071Chunk02_third : w150D7Samples0071Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0071Chunk02_fourth : w150D7Samples0071Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0071Chunk02_fifth : w150D7Samples0071Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0071 : List (SampleRow 7) :=
  w150D7Samples0071Chunk01 ++ w150D7Samples0071Chunk02

theorem w150D7Samples0071_first {row : SampleRow 7} (h : row ∈ w150D7Samples0071) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0071.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0071, List.all_append, Bool.and_self,
      w150D7Samples0071Chunk01_first, w150D7Samples0071Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0071_second {row : SampleRow 7} (h : row ∈ w150D7Samples0071) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0071.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0071, List.all_append, Bool.and_self,
      w150D7Samples0071Chunk01_second, w150D7Samples0071Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0071_third {row : SampleRow 7} (h : row ∈ w150D7Samples0071) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0071.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0071, List.all_append, Bool.and_self,
      w150D7Samples0071Chunk01_third, w150D7Samples0071Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0071_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0071) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0071.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0071, List.all_append, Bool.and_self,
      w150D7Samples0071Chunk01_fourth, w150D7Samples0071Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0071_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0071) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0071.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0071, List.all_append, Bool.and_self,
      w150D7Samples0071Chunk01_fifth, w150D7Samples0071Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0072Chunk01 : List (SampleRow 7) := [
  ⟨⟨![9882, 10086, 10239, 10341, 11310, 11514, 12228], 21⟩, ⟨⟨0, 330538780⟩, ⟨0, 432000000⟩, ⟨0, 162513072⟩, ⟨716666988, 0⟩, ⟨242686960, 0⟩⟩⟩]

theorem w150D7Samples0072Chunk01_first : w150D7Samples0072Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0072Chunk01_second : w150D7Samples0072Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0072Chunk01_third : w150D7Samples0072Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0072Chunk01_fourth : w150D7Samples0072Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0072Chunk01_fifth : w150D7Samples0072Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0072Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7483, 7687, 7857, 7908, 8503, 8707, 9455], 16⟩, ⟨⟨0, 355384934⟩, ⟨0, 480000000⟩, ⟨0, 189487432⟩, ⟨730000322, 0⟩, ⟨265480548, 0⟩⟩⟩]

theorem w150D7Samples0072Chunk02_first : w150D7Samples0072Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0072Chunk02_second : w150D7Samples0072Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0072Chunk02_third : w150D7Samples0072Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0072Chunk02_fourth : w150D7Samples0072Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0072Chunk02_fifth : w150D7Samples0072Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0072 : List (SampleRow 7) :=
  w150D7Samples0072Chunk01 ++ w150D7Samples0072Chunk02

theorem w150D7Samples0072_first {row : SampleRow 7} (h : row ∈ w150D7Samples0072) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0072.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0072, List.all_append, Bool.and_self,
      w150D7Samples0072Chunk01_first, w150D7Samples0072Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0072_second {row : SampleRow 7} (h : row ∈ w150D7Samples0072) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0072.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0072, List.all_append, Bool.and_self,
      w150D7Samples0072Chunk01_second, w150D7Samples0072Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0072_third {row : SampleRow 7} (h : row ∈ w150D7Samples0072) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0072.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0072, List.all_append, Bool.and_self,
      w150D7Samples0072Chunk01_third, w150D7Samples0072Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0072_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0072) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0072.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0072, List.all_append, Bool.and_self,
      w150D7Samples0072Chunk01_fourth, w150D7Samples0072Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0072_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0072) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0072.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0072, List.all_append, Bool.and_self,
      w150D7Samples0072Chunk01_fifth, w150D7Samples0072Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
