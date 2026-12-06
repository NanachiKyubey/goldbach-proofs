import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0047Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7653, 7687, 7755, 8316, 8367, 8571, 9251], 16⟩, ⟨⟨0, 254692632⟩, ⟨0, 336000000⟩, ⟨0, 85487432⟩, ⟨736666980, 0⟩, ⟨181074144, 0⟩⟩⟩]

theorem w150D7Samples0047Chunk01_first : w150D7Samples0047Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0047Chunk01_second : w150D7Samples0047Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0047Chunk01_third : w150D7Samples0047Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0047Chunk01_fourth : w150D7Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0047Chunk01_fifth : w150D7Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0047Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8245, 8330, 8398, 8636, 8670, 8874, 10047], 17⟩, ⟨⟨0, 254692632⟩, ⟨0, 336000000⟩, ⟨0, 85487432⟩, ⟨736666980, 0⟩, ⟨181074144, 0⟩⟩⟩]

theorem w150D7Samples0047Chunk02_first : w150D7Samples0047Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0047Chunk02_second : w150D7Samples0047Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0047Chunk02_third : w150D7Samples0047Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0047Chunk02_fourth : w150D7Samples0047Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0047Chunk02_fifth : w150D7Samples0047Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0047 : List (SampleRow 7) :=
  w150D7Samples0047Chunk01 ++ w150D7Samples0047Chunk02

theorem w150D7Samples0047_first {row : SampleRow 7} (h : row ∈ w150D7Samples0047) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0047.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0047, List.all_append, Bool.and_self,
      w150D7Samples0047Chunk01_first, w150D7Samples0047Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0047_second {row : SampleRow 7} (h : row ∈ w150D7Samples0047) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0047.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0047, List.all_append, Bool.and_self,
      w150D7Samples0047Chunk01_second, w150D7Samples0047Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0047_third {row : SampleRow 7} (h : row ∈ w150D7Samples0047) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0047.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0047, List.all_append, Bool.and_self,
      w150D7Samples0047Chunk01_third, w150D7Samples0047Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0047_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0047) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0047.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0047, List.all_append, Bool.and_self,
      w150D7Samples0047Chunk01_fourth, w150D7Samples0047Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0047_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0047) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0047.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0047, List.all_append, Bool.and_self,
      w150D7Samples0047Chunk01_fifth, w150D7Samples0047Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0048Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8752, 8803, 8922, 9126, 9160, 9364, 10673], 18⟩, ⟨⟨0, 229846478⟩, ⟨0, 288000000⟩, ⟨0, 58513072⟩, ⟨723333646, 0⟩, ⟨158280556, 0⟩⟩⟩]

theorem w150D7Samples0048Chunk01_first : w150D7Samples0048Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0048Chunk01_second : w150D7Samples0048Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0048Chunk01_third : w150D7Samples0048Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0048Chunk01_fourth : w150D7Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0048Chunk01_fifth : w150D7Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0048Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10780, 10831, 10882, 11086, 11120, 11324, 13177], 22⟩, ⟨⟨0, 205000324⟩, ⟨0, 240000000⟩, ⟨0, 31538712⟩, ⟨710000312, 0⟩, ⟨135486968, 0⟩⟩⟩]

theorem w150D7Samples0048Chunk02_first : w150D7Samples0048Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0048Chunk02_second : w150D7Samples0048Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0048Chunk02_third : w150D7Samples0048Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0048Chunk02_fourth : w150D7Samples0048Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0048Chunk02_fifth : w150D7Samples0048Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0048 : List (SampleRow 7) :=
  w150D7Samples0048Chunk01 ++ w150D7Samples0048Chunk02

theorem w150D7Samples0048_first {row : SampleRow 7} (h : row ∈ w150D7Samples0048) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0048.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0048, List.all_append, Bool.and_self,
      w150D7Samples0048Chunk01_first, w150D7Samples0048Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0048_second {row : SampleRow 7} (h : row ∈ w150D7Samples0048) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0048.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0048, List.all_append, Bool.and_self,
      w150D7Samples0048Chunk01_second, w150D7Samples0048Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0048_third {row : SampleRow 7} (h : row ∈ w150D7Samples0048) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0048.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0048, List.all_append, Bool.and_self,
      w150D7Samples0048Chunk01_third, w150D7Samples0048Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0048_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0048) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0048.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0048, List.all_append, Bool.and_self,
      w150D7Samples0048Chunk01_fourth, w150D7Samples0048Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0048_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0048) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0048.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0048, List.all_append, Bool.and_self,
      w150D7Samples0048Chunk01_fifth, w150D7Samples0048Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
