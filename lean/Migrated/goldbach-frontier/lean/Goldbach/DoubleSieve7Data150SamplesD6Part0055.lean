import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0206Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4212, 4464, 5868, 5904, 5952, 6000], 9⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 106769328⟩, ⟨32000048, 0⟩, ⟨115411062, 0⟩⟩⟩]

theorem w150D6Samples0206Chunk01_first : w150D6Samples0206Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0206Chunk01_second : w150D6Samples0206Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0206Chunk01_third : w150D6Samples0206Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0206Chunk01_fourth : w150D6Samples0206Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0206Chunk01_fifth : w150D6Samples0206Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0206 : List (SampleRow 6) :=
  w150D6Samples0206Chunk01

theorem w150D6Samples0206_first {row : SampleRow 6} (h : row ∈ w150D6Samples0206) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0206.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0206, List.all_append, Bool.and_self,
      w150D6Samples0206Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0206_second {row : SampleRow 6} (h : row ∈ w150D6Samples0206) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0206.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0206, List.all_append, Bool.and_self,
      w150D6Samples0206Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0206_third {row : SampleRow 6} (h : row ∈ w150D6Samples0206) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0206.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0206, List.all_append, Bool.and_self,
      w150D6Samples0206Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0206_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0206) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0206.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0206, List.all_append, Bool.and_self,
      w150D6Samples0206Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0206_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0206) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0206.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0206, List.all_append, Bool.and_self,
      w150D6Samples0206Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0207Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9168, 9528, 11016, 11112, 11952, 12024], 18⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨34666714, 0⟩, ⟨110684566, 0⟩⟩⟩]

theorem w150D6Samples0207Chunk01_first : w150D6Samples0207Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0207Chunk01_second : w150D6Samples0207Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0207Chunk01_third : w150D6Samples0207Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0207Chunk01_fourth : w150D6Samples0207Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0207Chunk01_fifth : w150D6Samples0207Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0207 : List (SampleRow 6) :=
  w150D6Samples0207Chunk01

theorem w150D6Samples0207_first {row : SampleRow 6} (h : row ∈ w150D6Samples0207) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0207.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0207, List.all_append, Bool.and_self,
      w150D6Samples0207Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0207_second {row : SampleRow 6} (h : row ∈ w150D6Samples0207) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0207.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0207, List.all_append, Bool.and_self,
      w150D6Samples0207Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0207_third {row : SampleRow 6} (h : row ∈ w150D6Samples0207) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0207.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0207, List.all_append, Bool.and_self,
      w150D6Samples0207Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0207_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0207) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0207.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0207, List.all_append, Bool.and_self,
      w150D6Samples0207Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0207_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0207) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0207.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0207, List.all_append, Bool.and_self,
      w150D6Samples0207Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0208Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8214, 8382, 9762, 9930, 10608, 10704], 16⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨34666714, 0⟩, ⟨110684566, 0⟩⟩⟩]

theorem w150D6Samples0208Chunk01_first : w150D6Samples0208Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0208Chunk01_second : w150D6Samples0208Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0208Chunk01_third : w150D6Samples0208Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0208Chunk01_fourth : w150D6Samples0208Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0208Chunk01_fifth : w150D6Samples0208Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0208 : List (SampleRow 6) :=
  w150D6Samples0208Chunk01

theorem w150D6Samples0208_first {row : SampleRow 6} (h : row ∈ w150D6Samples0208) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0208.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0208, List.all_append, Bool.and_self,
      w150D6Samples0208Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0208_second {row : SampleRow 6} (h : row ∈ w150D6Samples0208) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0208.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0208, List.all_append, Bool.and_self,
      w150D6Samples0208Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0208_third {row : SampleRow 6} (h : row ∈ w150D6Samples0208) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0208.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0208, List.all_append, Bool.and_self,
      w150D6Samples0208Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0208_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0208) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0208.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0208, List.all_append, Bool.and_self,
      w150D6Samples0208Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0208_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0208) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0208.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0208, List.all_append, Bool.and_self,
      w150D6Samples0208Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0209Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9330, 9426, 10854, 11214, 11952, 12024], 18⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨34666714, 0⟩, ⟨110684566, 0⟩⟩⟩]

theorem w150D6Samples0209Chunk01_first : w150D6Samples0209Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0209Chunk01_second : w150D6Samples0209Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0209Chunk01_third : w150D6Samples0209Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0209Chunk01_fourth : w150D6Samples0209Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0209Chunk01_fifth : w150D6Samples0209Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0209 : List (SampleRow 6) :=
  w150D6Samples0209Chunk01

theorem w150D6Samples0209_first {row : SampleRow 6} (h : row ∈ w150D6Samples0209) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0209.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0209, List.all_append, Bool.and_self,
      w150D6Samples0209Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0209_second {row : SampleRow 6} (h : row ∈ w150D6Samples0209) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0209.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0209, List.all_append, Bool.and_self,
      w150D6Samples0209Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0209_third {row : SampleRow 6} (h : row ∈ w150D6Samples0209) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0209.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0209, List.all_append, Bool.and_self,
      w150D6Samples0209Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0209_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0209) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0209.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0209, List.all_append, Bool.and_self,
      w150D6Samples0209Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0209_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0209) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0209.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0209, List.all_append, Bool.and_self,
      w150D6Samples0209Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0210Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5154, 5178, 6162, 6186, 6624, 6696], 10⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨34666714, 0⟩, ⟨110684566, 0⟩⟩⟩]

theorem w150D6Samples0210Chunk01_first : w150D6Samples0210Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0210Chunk01_second : w150D6Samples0210Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0210Chunk01_third : w150D6Samples0210Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0210Chunk01_fourth : w150D6Samples0210Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0210Chunk01_fifth : w150D6Samples0210Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0210 : List (SampleRow 6) :=
  w150D6Samples0210Chunk01

theorem w150D6Samples0210_first {row : SampleRow 6} (h : row ∈ w150D6Samples0210) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0210.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0210, List.all_append, Bool.and_self,
      w150D6Samples0210Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0210_second {row : SampleRow 6} (h : row ∈ w150D6Samples0210) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0210.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0210, List.all_append, Bool.and_self,
      w150D6Samples0210Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0210_third {row : SampleRow 6} (h : row ∈ w150D6Samples0210) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0210.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0210, List.all_append, Bool.and_self,
      w150D6Samples0210Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0210_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0210) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0210.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0210, List.all_append, Bool.and_self,
      w150D6Samples0210Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0210_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0210) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0210.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0210, List.all_append, Bool.and_self,
      w150D6Samples0210Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0211Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6624, 6816, 6864, 6912, 7968, 8016], 12⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨10666714, 0⟩, ⟨115065334, 0⟩⟩⟩]

theorem w150D6Samples0211Chunk01_first : w150D6Samples0211Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0211Chunk01_second : w150D6Samples0211Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0211Chunk01_third : w150D6Samples0211Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0211Chunk01_fourth : w150D6Samples0211Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0211Chunk01_fifth : w150D6Samples0211Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0211 : List (SampleRow 6) :=
  w150D6Samples0211Chunk01

theorem w150D6Samples0211_first {row : SampleRow 6} (h : row ∈ w150D6Samples0211) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0211.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0211, List.all_append, Bool.and_self,
      w150D6Samples0211Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0211_second {row : SampleRow 6} (h : row ∈ w150D6Samples0211) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0211.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0211, List.all_append, Bool.and_self,
      w150D6Samples0211Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0211_third {row : SampleRow 6} (h : row ∈ w150D6Samples0211) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0211.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0211, List.all_append, Bool.and_self,
      w150D6Samples0211Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0211_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0211) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0211.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0211, List.all_append, Bool.and_self,
      w150D6Samples0211Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0211_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0211) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0211.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0211, List.all_append, Bool.and_self,
      w150D6Samples0211Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
