import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0098Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6216, 7184, 7208, 7232, 7240, 8120], 12⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 95077012⟩, ⟨41777922, 0⟩, ⟨101490532, 0⟩⟩⟩]

theorem w150D6Samples0098Chunk01_first : w150D6Samples0098Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0098Chunk01_second : w150D6Samples0098Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0098Chunk01_third : w150D6Samples0098Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0098Chunk01_fourth : w150D6Samples0098Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0098Chunk01_fifth : w150D6Samples0098Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0098Chunk02 : List (SampleRow 6) := [
  ⟨⟨![7414, 8226, 8258, 8290, 8732, 9480], 14⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 93615474⟩, ⟨38000144, 0⟩, ⟨98425574, 0⟩⟩⟩]

theorem w150D6Samples0098Chunk02_first : w150D6Samples0098Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0098Chunk02_second : w150D6Samples0098Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0098Chunk02_third : w150D6Samples0098Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0098Chunk02_fourth : w150D6Samples0098Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0098Chunk02_fifth : w150D6Samples0098Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0098 : List (SampleRow 6) :=
  w150D6Samples0098Chunk01 ++ w150D6Samples0098Chunk02

theorem w150D6Samples0098_first {row : SampleRow 6} (h : row ∈ w150D6Samples0098) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0098.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0098, List.all_append, Bool.and_self,
      w150D6Samples0098Chunk01_first, w150D6Samples0098Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0098_second {row : SampleRow 6} (h : row ∈ w150D6Samples0098) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0098.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0098, List.all_append, Bool.and_self,
      w150D6Samples0098Chunk01_second, w150D6Samples0098Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0098_third {row : SampleRow 6} (h : row ∈ w150D6Samples0098) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0098.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0098, List.all_append, Bool.and_self,
      w150D6Samples0098Chunk01_third, w150D6Samples0098Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0098_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0098) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0098.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0098, List.all_append, Bool.and_self,
      w150D6Samples0098Chunk01_fourth, w150D6Samples0098Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0098_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0098) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0098.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0098, List.all_append, Bool.and_self,
      w150D6Samples0098Chunk01_fifth, w150D6Samples0098Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0099Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10820, 11532, 11580, 11928, 12588, 13552], 20⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 92153936⟩, ⟨34222366, 0⟩, ⟨95360616, 0⟩⟩⟩]

theorem w150D6Samples0099Chunk01_first : w150D6Samples0099Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0099Chunk01_second : w150D6Samples0099Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0099Chunk01_third : w150D6Samples0099Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0099Chunk01_fourth : w150D6Samples0099Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0099Chunk01_fifth : w150D6Samples0099Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0099 : List (SampleRow 6) :=
  w150D6Samples0099Chunk01

theorem w150D6Samples0099_first {row : SampleRow 6} (h : row ∈ w150D6Samples0099) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0099.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0099, List.all_append, Bool.and_self,
      w150D6Samples0099Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0099_second {row : SampleRow 6} (h : row ∈ w150D6Samples0099) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0099.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0099, List.all_append, Bool.and_self,
      w150D6Samples0099Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0099_third {row : SampleRow 6} (h : row ∈ w150D6Samples0099) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0099.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0099, List.all_append, Bool.and_self,
      w150D6Samples0099Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0099_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0099) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0099.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0099, List.all_append, Bool.and_self,
      w150D6Samples0099Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0099_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0099) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0099.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0099, List.all_append, Bool.and_self,
      w150D6Samples0099Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0100Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5580, 5596, 5612, 6027, 6409, 6776], 10⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 93615474⟩, ⟨38000144, 0⟩, ⟨98425574, 0⟩⟩⟩]

theorem w150D6Samples0100Chunk01_first : w150D6Samples0100Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0100Chunk01_second : w150D6Samples0100Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0100Chunk01_third : w150D6Samples0100Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0100Chunk01_fourth : w150D6Samples0100Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0100Chunk01_fifth : w150D6Samples0100Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0100 : List (SampleRow 6) :=
  w150D6Samples0100Chunk01

theorem w150D6Samples0100_first {row : SampleRow 6} (h : row ∈ w150D6Samples0100) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0100.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0100, List.all_append, Bool.and_self,
      w150D6Samples0100Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0100_second {row : SampleRow 6} (h : row ∈ w150D6Samples0100) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0100.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0100, List.all_append, Bool.and_self,
      w150D6Samples0100Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0100_third {row : SampleRow 6} (h : row ∈ w150D6Samples0100) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0100.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0100, List.all_append, Bool.and_self,
      w150D6Samples0100Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0100_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0100) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0100.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0100, List.all_append, Bool.and_self,
      w150D6Samples0100Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0100_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0100) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0100.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0100, List.all_append, Bool.and_self,
      w150D6Samples0100Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0101Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12082, 12518, 12816, 13047, 13817, 14920], 22⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 90692398⟩, ⟨30444588, 0⟩, ⟨92295658, 0⟩⟩⟩]

theorem w150D6Samples0101Chunk01_first : w150D6Samples0101Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0101Chunk01_second : w150D6Samples0101Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0101Chunk01_third : w150D6Samples0101Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0101Chunk01_fourth : w150D6Samples0101Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0101Chunk01_fifth : w150D6Samples0101Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0101 : List (SampleRow 6) :=
  w150D6Samples0101Chunk01

theorem w150D6Samples0101_first {row : SampleRow 6} (h : row ∈ w150D6Samples0101) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0101.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0101, List.all_append, Bool.and_self,
      w150D6Samples0101Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0101_second {row : SampleRow 6} (h : row ∈ w150D6Samples0101) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0101.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0101, List.all_append, Bool.and_self,
      w150D6Samples0101Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0101_third {row : SampleRow 6} (h : row ∈ w150D6Samples0101) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0101.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0101, List.all_append, Bool.and_self,
      w150D6Samples0101Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0101_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0101) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0101.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0101, List.all_append, Bool.and_self,
      w150D6Samples0101Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0101_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0101) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0101.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0101, List.all_append, Bool.and_self,
      w150D6Samples0101Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0102Chunk01 : List (SampleRow 6) := [
  ⟨⟨![15706, 15922, 16030, 16202, 16942, 19998], 28⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 89230860⟩, ⟨26666810, 0⟩, ⟨89230700, 0⟩⟩⟩]

theorem w150D6Samples0102Chunk01_first : w150D6Samples0102Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0102Chunk01_second : w150D6Samples0102Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0102Chunk01_third : w150D6Samples0102Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0102Chunk01_fourth : w150D6Samples0102Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0102Chunk01_fifth : w150D6Samples0102Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0102 : List (SampleRow 6) :=
  w150D6Samples0102Chunk01

theorem w150D6Samples0102_first {row : SampleRow 6} (h : row ∈ w150D6Samples0102) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0102.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0102, List.all_append, Bool.and_self,
      w150D6Samples0102Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0102_second {row : SampleRow 6} (h : row ∈ w150D6Samples0102) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0102.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0102, List.all_append, Bool.and_self,
      w150D6Samples0102Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0102_third {row : SampleRow 6} (h : row ∈ w150D6Samples0102) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0102.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0102, List.all_append, Bool.and_self,
      w150D6Samples0102Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0102_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0102) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0102.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0102, List.all_append, Bool.and_self,
      w150D6Samples0102Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0102_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0102) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0102.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0102, List.all_append, Bool.and_self,
      w150D6Samples0102Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
