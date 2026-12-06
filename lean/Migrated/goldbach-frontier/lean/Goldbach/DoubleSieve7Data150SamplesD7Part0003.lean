import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0005Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8786, 8854, 9143, 9177, 9432, 9636, 9772], 18⟩, ⟨⟨0, 453461864⟩, ⟨0, 720000000⟩, ⟨0, 301282312⟩, ⟨843333652, 0⟩, ⟨363422848, 0⟩⟩⟩]

theorem w150D7Samples0005Chunk01_first : w150D7Samples0005Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0005Chunk01_second : w150D7Samples0005Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0005Chunk01_third : w150D7Samples0005Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0005Chunk01_fourth : w150D7Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0005Chunk01_fifth : w150D7Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0005Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8735, 8803, 9092, 9228, 9483, 9687, 9772], 18⟩, ⟨⟨0, 428615710⟩, ⟨0, 672000000⟩, ⟨0, 274307952⟩, ⟨830000318, 0⟩, ⟨340629260, 0⟩⟩⟩]

theorem w150D7Samples0005Chunk02_first : w150D7Samples0005Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0005Chunk02_second : w150D7Samples0005Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0005Chunk02_third : w150D7Samples0005Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0005Chunk02_fourth : w150D7Samples0005Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0005Chunk02_fifth : w150D7Samples0005Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0005 : List (SampleRow 7) :=
  w150D7Samples0005Chunk01 ++ w150D7Samples0005Chunk02

theorem w150D7Samples0005_first {row : SampleRow 7} (h : row ∈ w150D7Samples0005) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0005.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0005, List.all_append, Bool.and_self,
      w150D7Samples0005Chunk01_first, w150D7Samples0005Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0005_second {row : SampleRow 7} (h : row ∈ w150D7Samples0005) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0005.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0005, List.all_append, Bool.and_self,
      w150D7Samples0005Chunk01_second, w150D7Samples0005Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0005_third {row : SampleRow 7} (h : row ∈ w150D7Samples0005) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0005.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0005, List.all_append, Bool.and_self,
      w150D7Samples0005Chunk01_third, w150D7Samples0005Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0005_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0005) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0005.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0005, List.all_append, Bool.and_self,
      w150D7Samples0005Chunk01_fourth, w150D7Samples0005Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0005_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0005) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0005.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0005, List.all_append, Bool.and_self,
      w150D7Samples0005Chunk01_fifth, w150D7Samples0005Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0006Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8701, 8769, 9109, 9211, 9517, 9721, 9772], 18⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

theorem w150D7Samples0006Chunk01_first : w150D7Samples0006Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0006Chunk01_second : w150D7Samples0006Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0006Chunk01_third : w150D7Samples0006Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0006Chunk01_fourth : w150D7Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0006Chunk01_fifth : w150D7Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0006Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6758, 6826, 7183, 7217, 7268, 7472, 7676], 14⟩, ⟨⟨0, 428615710⟩, ⟨0, 672000000⟩, ⟨0, 274307952⟩, ⟨830000318, 0⟩, ⟨340629260, 0⟩⟩⟩]

theorem w150D7Samples0006Chunk02_first : w150D7Samples0006Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0006Chunk02_second : w150D7Samples0006Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0006Chunk02_third : w150D7Samples0006Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0006Chunk02_fourth : w150D7Samples0006Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0006Chunk02_fifth : w150D7Samples0006Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0006 : List (SampleRow 7) :=
  w150D7Samples0006Chunk01 ++ w150D7Samples0006Chunk02

theorem w150D7Samples0006_first {row : SampleRow 7} (h : row ∈ w150D7Samples0006) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0006.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0006, List.all_append, Bool.and_self,
      w150D7Samples0006Chunk01_first, w150D7Samples0006Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0006_second {row : SampleRow 7} (h : row ∈ w150D7Samples0006) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0006.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0006, List.all_append, Bool.and_self,
      w150D7Samples0006Chunk01_second, w150D7Samples0006Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0006_third {row : SampleRow 7} (h : row ∈ w150D7Samples0006) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0006.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0006, List.all_append, Bool.and_self,
      w150D7Samples0006Chunk01_third, w150D7Samples0006Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0006_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0006) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0006.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0006, List.all_append, Bool.and_self,
      w150D7Samples0006Chunk01_fourth, w150D7Samples0006Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0006_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0006) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0006.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0006, List.all_append, Bool.and_self,
      w150D7Samples0006Chunk01_fifth, w150D7Samples0006Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
