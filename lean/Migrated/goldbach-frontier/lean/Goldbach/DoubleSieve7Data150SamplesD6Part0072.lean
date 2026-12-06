import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0302Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5568, 5632, 5728, 5920, 7992, 12360], 12⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 35179574⟩, ⟨144000074, 0⟩, ⟨81179436, 0⟩⟩⟩]

theorem w150D6Samples0302Chunk01_first : w150D6Samples0302Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0302Chunk01_second : w150D6Samples0302Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0302Chunk01_third : w150D6Samples0302Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0302Chunk01_fourth : w150D6Samples0302Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0302Chunk01_fifth : w150D6Samples0302Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0302 : List (SampleRow 6) :=
  w150D6Samples0302Chunk01

theorem w150D6Samples0302_first {row : SampleRow 6} (h : row ∈ w150D6Samples0302) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0302.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0302, List.all_append, Bool.and_self,
      w150D6Samples0302Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0302_second {row : SampleRow 6} (h : row ∈ w150D6Samples0302) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0302.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0302, List.all_append, Bool.and_self,
      w150D6Samples0302Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0302_third {row : SampleRow 6} (h : row ∈ w150D6Samples0302) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0302.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0302, List.all_append, Bool.and_self,
      w150D6Samples0302Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0302_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0302) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0302.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0302, List.all_append, Bool.and_self,
      w150D6Samples0302Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0302_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0302) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0302.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0302, List.all_append, Bool.and_self,
      w150D6Samples0302Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0303Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7572, 9024, 9576, 9852, 10776, 10800], 16⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 91077022⟩, ⟨97333440, 0⟩, ⟨102117000, 0⟩⟩⟩]

theorem w150D6Samples0303Chunk01_first : w150D6Samples0303Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0303Chunk01_second : w150D6Samples0303Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0303Chunk01_third : w150D6Samples0303Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0303Chunk01_fourth : w150D6Samples0303Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0303Chunk01_fifth : w150D6Samples0303Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0303 : List (SampleRow 6) :=
  w150D6Samples0303Chunk01

theorem w150D6Samples0303_first {row : SampleRow 6} (h : row ∈ w150D6Samples0303) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0303.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0303, List.all_append, Bool.and_self,
      w150D6Samples0303Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0303_second {row : SampleRow 6} (h : row ∈ w150D6Samples0303) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0303.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0303, List.all_append, Bool.and_self,
      w150D6Samples0303Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0303_third {row : SampleRow 6} (h : row ∈ w150D6Samples0303) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0303.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0303, List.all_append, Bool.and_self,
      w150D6Samples0303Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0303_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0303) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0303.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0303, List.all_append, Bool.and_self,
      w150D6Samples0303Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0303_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0303) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0303.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0303, List.all_append, Bool.and_self,
      w150D6Samples0303Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0304Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8242, 8488, 8980, 10314, 10776, 10800], 16⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 91077022⟩, ⟨97333440, 0⟩, ⟨102117000, 0⟩⟩⟩]

theorem w150D6Samples0304Chunk01_first : w150D6Samples0304Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0304Chunk01_second : w150D6Samples0304Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0304Chunk01_third : w150D6Samples0304Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0304Chunk01_fourth : w150D6Samples0304Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0304Chunk01_fifth : w150D6Samples0304Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0304 : List (SampleRow 6) :=
  w150D6Samples0304Chunk01

theorem w150D6Samples0304_first {row : SampleRow 6} (h : row ∈ w150D6Samples0304) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0304.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0304, List.all_append, Bool.and_self,
      w150D6Samples0304Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0304_second {row : SampleRow 6} (h : row ∈ w150D6Samples0304) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0304.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0304, List.all_append, Bool.and_self,
      w150D6Samples0304Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0304_third {row : SampleRow 6} (h : row ∈ w150D6Samples0304) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0304.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0304, List.all_append, Bool.and_self,
      w150D6Samples0304Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0304_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0304) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0304.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0304, List.all_append, Bool.and_self,
      w150D6Samples0304Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0304_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0304) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0304.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0304, List.all_append, Bool.and_self,
      w150D6Samples0304Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0305Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8830, 9644, 10720, 11342, 12120, 12144], 18⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 96307790⟩, ⟨73333440, 0⟩, ⟨106686232, 0⟩⟩⟩]

theorem w150D6Samples0305Chunk01_first : w150D6Samples0305Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0305Chunk01_second : w150D6Samples0305Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0305Chunk01_third : w150D6Samples0305Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0305Chunk01_fourth : w150D6Samples0305Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0305Chunk01_fifth : w150D6Samples0305Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0305 : List (SampleRow 6) :=
  w150D6Samples0305Chunk01

theorem w150D6Samples0305_first {row : SampleRow 6} (h : row ∈ w150D6Samples0305) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0305.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0305, List.all_append, Bool.and_self,
      w150D6Samples0305Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0305_second {row : SampleRow 6} (h : row ∈ w150D6Samples0305) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0305.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0305, List.all_append, Bool.and_self,
      w150D6Samples0305Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0305_third {row : SampleRow 6} (h : row ∈ w150D6Samples0305) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0305.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0305, List.all_append, Bool.and_self,
      w150D6Samples0305Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0305_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0305) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0305.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0305, List.all_append, Bool.and_self,
      w150D6Samples0305Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0305_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0305) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0305.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0305, List.all_append, Bool.and_self,
      w150D6Samples0305Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0306Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5940, 6408, 7104, 7572, 8076, 8100], 12⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 96307790⟩, ⟨73333440, 0⟩, ⟨106686232, 0⟩⟩⟩]

theorem w150D6Samples0306Chunk01_first : w150D6Samples0306Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0306Chunk01_second : w150D6Samples0306Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0306Chunk01_third : w150D6Samples0306Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0306Chunk01_fourth : w150D6Samples0306Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0306Chunk01_fifth : w150D6Samples0306Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0306 : List (SampleRow 6) :=
  w150D6Samples0306Chunk01

theorem w150D6Samples0306_first {row : SampleRow 6} (h : row ∈ w150D6Samples0306) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0306.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0306, List.all_append, Bool.and_self,
      w150D6Samples0306Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0306_second {row : SampleRow 6} (h : row ∈ w150D6Samples0306) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0306.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0306, List.all_append, Bool.and_self,
      w150D6Samples0306Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0306_third {row : SampleRow 6} (h : row ∈ w150D6Samples0306) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0306.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0306, List.all_append, Bool.and_self,
      w150D6Samples0306Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0306_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0306) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0306.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0306, List.all_append, Bool.and_self,
      w150D6Samples0306Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0306_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0306) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0306.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0306, List.all_append, Bool.and_self,
      w150D6Samples0306Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0307Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8990, 9580, 10592, 11374, 12120, 12144], 18⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 96307790⟩, ⟨73333440, 0⟩, ⟨106686232, 0⟩⟩⟩]

theorem w150D6Samples0307Chunk01_first : w150D6Samples0307Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0307Chunk01_second : w150D6Samples0307Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0307Chunk01_third : w150D6Samples0307Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0307Chunk01_fourth : w150D6Samples0307Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0307Chunk01_fifth : w150D6Samples0307Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0307 : List (SampleRow 6) :=
  w150D6Samples0307Chunk01

theorem w150D6Samples0307_first {row : SampleRow 6} (h : row ∈ w150D6Samples0307) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0307.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0307, List.all_append, Bool.and_self,
      w150D6Samples0307Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0307_second {row : SampleRow 6} (h : row ∈ w150D6Samples0307) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0307.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0307, List.all_append, Bool.and_self,
      w150D6Samples0307Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0307_third {row : SampleRow 6} (h : row ∈ w150D6Samples0307) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0307.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0307, List.all_append, Bool.and_self,
      w150D6Samples0307Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0307_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0307) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0307.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0307, List.all_append, Bool.and_self,
      w150D6Samples0307Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0307_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0307) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0307.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0307, List.all_append, Bool.and_self,
      w150D6Samples0307Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
