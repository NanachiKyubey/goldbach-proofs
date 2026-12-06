import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0496Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13036, 13564, 14620, 17316, 17512, 17552], 26⟩, ⟨⟨0, 187538544⟩, ⟨0, 116000000⟩, ⟨35999902, 0⟩, ⟨0, 38666604⟩, ⟨98775560, 0⟩⟩⟩]

theorem w150D6Samples0496Chunk01_first : w150D6Samples0496Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0496Chunk01_second : w150D6Samples0496Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0496Chunk01_third : w150D6Samples0496Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0496Chunk01_fourth : w150D6Samples0496Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0496Chunk01_fifth : w150D6Samples0496Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0496 : List (SampleRow 6) :=
  w150D6Samples0496Chunk01

theorem w150D6Samples0496_first {row : SampleRow 6} (h : row ∈ w150D6Samples0496) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0496.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0496, List.all_append, Bool.and_self,
      w150D6Samples0496Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0496_second {row : SampleRow 6} (h : row ∈ w150D6Samples0496) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0496.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0496, List.all_append, Bool.and_self,
      w150D6Samples0496Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0496_third {row : SampleRow 6} (h : row ∈ w150D6Samples0496) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0496.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0496, List.all_append, Bool.and_self,
      w150D6Samples0496Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0496_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0496) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0496.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0496, List.all_append, Bool.and_self,
      w150D6Samples0496Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0496_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0496) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0496.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0496, List.all_append, Bool.and_self,
      w150D6Samples0496Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0497Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8264, 9340, 10996, 11936, 12120, 12144], 18⟩, ⟨⟨0, 190153928⟩, ⟨0, 116000000⟩, ⟨23538362, 0⟩, ⟨206666728, 0⟩, ⟨419902272, 0⟩⟩⟩]

theorem w150D6Samples0497Chunk01_first : w150D6Samples0497Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0497Chunk01_second : w150D6Samples0497Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0497Chunk01_third : w150D6Samples0497Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0497Chunk01_fourth : w150D6Samples0497Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0497Chunk01_fifth : w150D6Samples0497Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0497 : List (SampleRow 6) :=
  w150D6Samples0497Chunk01

theorem w150D6Samples0497_first {row : SampleRow 6} (h : row ∈ w150D6Samples0497) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0497.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0497, List.all_append, Bool.and_self,
      w150D6Samples0497Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0497_second {row : SampleRow 6} (h : row ∈ w150D6Samples0497) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0497.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0497, List.all_append, Bool.and_self,
      w150D6Samples0497Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0497_third {row : SampleRow 6} (h : row ∈ w150D6Samples0497) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0497.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0497, List.all_append, Bool.and_self,
      w150D6Samples0497Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0497_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0497) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0497.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0497, List.all_append, Bool.and_self,
      w150D6Samples0497Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0497_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0497) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0497.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0497, List.all_append, Bool.and_self,
      w150D6Samples0497Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0498Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7376, 8272, 9744, 10640, 10768, 10800], 16⟩, ⟨⟨0, 190153928⟩, ⟨0, 116000000⟩, ⟨28153748, 0⟩, ⟨70666728, 0⟩, ⟨261116160, 0⟩⟩⟩]

theorem w150D6Samples0498Chunk01_first : w150D6Samples0498Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0498Chunk01_second : w150D6Samples0498Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0498Chunk01_third : w150D6Samples0498Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0498Chunk01_fourth : w150D6Samples0498Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0498Chunk01_fifth : w150D6Samples0498Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0498 : List (SampleRow 6) :=
  w150D6Samples0498Chunk01

theorem w150D6Samples0498_first {row : SampleRow 6} (h : row ∈ w150D6Samples0498) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0498.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0498, List.all_append, Bool.and_self,
      w150D6Samples0498Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0498_second {row : SampleRow 6} (h : row ∈ w150D6Samples0498) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0498.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0498, List.all_append, Bool.and_self,
      w150D6Samples0498Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0498_third {row : SampleRow 6} (h : row ∈ w150D6Samples0498) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0498.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0498, List.all_append, Bool.and_self,
      w150D6Samples0498Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0498_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0498) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0498.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0498, List.all_append, Bool.and_self,
      w150D6Samples0498Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0498_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0498) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0498.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0498, List.all_append, Bool.and_self,
      w150D6Samples0498Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0499Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12088, 13388, 15748, 17320, 17512, 17544], 26⟩, ⟨⟨0, 190153928⟩, ⟨0, 116000000⟩, ⟨32769134, 0⟩, ⟨0, 65333272⟩, ⟨102330048, 0⟩⟩⟩]

theorem w150D6Samples0499Chunk01_first : w150D6Samples0499Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0499Chunk01_second : w150D6Samples0499Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0499Chunk01_third : w150D6Samples0499Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0499Chunk01_fourth : w150D6Samples0499Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0499Chunk01_fifth : w150D6Samples0499Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0499 : List (SampleRow 6) :=
  w150D6Samples0499Chunk01

theorem w150D6Samples0499_first {row : SampleRow 6} (h : row ∈ w150D6Samples0499) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0499.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0499, List.all_append, Bool.and_self,
      w150D6Samples0499Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0499_second {row : SampleRow 6} (h : row ∈ w150D6Samples0499) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0499.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0499, List.all_append, Bool.and_self,
      w150D6Samples0499Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0499_third {row : SampleRow 6} (h : row ∈ w150D6Samples0499) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0499.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0499, List.all_append, Bool.and_self,
      w150D6Samples0499Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0499_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0499) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0499.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0499, List.all_append, Bool.and_self,
      w150D6Samples0499Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0499_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0499) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0499.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0499, List.all_append, Bool.and_self,
      w150D6Samples0499Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0500Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5528, 5656, 7892, 7948, 8080, 8096], 12⟩, ⟨⟨0, 192769312⟩, ⟨0, 116000000⟩, ⟨20307594, 0⟩, ⟨180000060, 0⟩, ⟨423456760, 0⟩⟩⟩]

theorem w150D6Samples0500Chunk01_first : w150D6Samples0500Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0500Chunk01_second : w150D6Samples0500Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0500Chunk01_third : w150D6Samples0500Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0500Chunk01_fourth : w150D6Samples0500Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0500Chunk01_fifth : w150D6Samples0500Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0500 : List (SampleRow 6) :=
  w150D6Samples0500Chunk01

theorem w150D6Samples0500_first {row : SampleRow 6} (h : row ∈ w150D6Samples0500) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0500.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0500, List.all_append, Bool.and_self,
      w150D6Samples0500Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0500_second {row : SampleRow 6} (h : row ∈ w150D6Samples0500) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0500.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0500, List.all_append, Bool.and_self,
      w150D6Samples0500Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0500_third {row : SampleRow 6} (h : row ∈ w150D6Samples0500) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0500.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0500, List.all_append, Bool.and_self,
      w150D6Samples0500Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0500_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0500) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0500.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0500, List.all_append, Bool.and_self,
      w150D6Samples0500Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0500_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0500) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0500.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0500, List.all_append, Bool.and_self,
      w150D6Samples0500Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0501Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6016, 6100, 8536, 8624, 8748, 8776], 13⟩, ⟨⟨0, 192769312⟩, ⟨0, 116000000⟩, ⟨24922980, 0⟩, ⟨44000060, 0⟩, ⟨264670648, 0⟩⟩⟩]

theorem w150D6Samples0501Chunk01_first : w150D6Samples0501Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0501Chunk01_second : w150D6Samples0501Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0501Chunk01_third : w150D6Samples0501Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0501Chunk01_fourth : w150D6Samples0501Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0501Chunk01_fifth : w150D6Samples0501Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0501 : List (SampleRow 6) :=
  w150D6Samples0501Chunk01

theorem w150D6Samples0501_first {row : SampleRow 6} (h : row ∈ w150D6Samples0501) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0501.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0501, List.all_append, Bool.and_self,
      w150D6Samples0501Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0501_second {row : SampleRow 6} (h : row ∈ w150D6Samples0501) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0501.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0501, List.all_append, Bool.and_self,
      w150D6Samples0501Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0501_third {row : SampleRow 6} (h : row ∈ w150D6Samples0501) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0501.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0501, List.all_append, Bool.and_self,
      w150D6Samples0501Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0501_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0501) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0501.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0501, List.all_append, Bool.and_self,
      w150D6Samples0501Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0501_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0501) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0501.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0501, List.all_append, Bool.and_self,
      w150D6Samples0501Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
