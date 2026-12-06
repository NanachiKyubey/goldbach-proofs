import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0253Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8212, 8284, 8356, 9716, 10656, 12376], 16⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 95230858⟩, ⟨72666762, 0⟩, ⟨96458926, 0⟩⟩⟩]

theorem w150D6Samples0253Chunk01_first : w150D6Samples0253Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0253Chunk01_second : w150D6Samples0253Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0253Chunk01_third : w150D6Samples0253Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0253Chunk01_fourth : w150D6Samples0253Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0253Chunk01_fifth : w150D6Samples0253Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0253 : List (SampleRow 6) :=
  w150D6Samples0253Chunk01

theorem w150D6Samples0253_first {row : SampleRow 6} (h : row ∈ w150D6Samples0253) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0253.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0253, List.all_append, Bool.and_self,
      w150D6Samples0253Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0253_second {row : SampleRow 6} (h : row ∈ w150D6Samples0253) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0253.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0253, List.all_append, Bool.and_self,
      w150D6Samples0253Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0253_third {row : SampleRow 6} (h : row ∈ w150D6Samples0253) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0253.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0253, List.all_append, Bool.and_self,
      w150D6Samples0253Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0253_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0253) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0253.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0253, List.all_append, Bool.and_self,
      w150D6Samples0253Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0253_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0253) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0253.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0253, List.all_append, Bool.and_self,
      w150D6Samples0253Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0254Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9884, 10514, 11486, 12652, 13320, 14144], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 86769320⟩, ⟨73555650, 0⟩, ⟨92912132, 0⟩⟩⟩]

theorem w150D6Samples0254Chunk01_first : w150D6Samples0254Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0254Chunk01_second : w150D6Samples0254Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0254Chunk01_third : w150D6Samples0254Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0254Chunk01_fourth : w150D6Samples0254Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0254Chunk01_fifth : w150D6Samples0254Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0254 : List (SampleRow 6) :=
  w150D6Samples0254Chunk01

theorem w150D6Samples0254_first {row : SampleRow 6} (h : row ∈ w150D6Samples0254) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0254.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0254, List.all_append, Bool.and_self,
      w150D6Samples0254Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0254_second {row : SampleRow 6} (h : row ∈ w150D6Samples0254) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0254.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0254, List.all_append, Bool.and_self,
      w150D6Samples0254Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0254_third {row : SampleRow 6} (h : row ∈ w150D6Samples0254) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0254.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0254, List.all_append, Bool.and_self,
      w150D6Samples0254Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0254_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0254) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0254.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0254, List.all_append, Bool.and_self,
      w150D6Samples0254Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0254_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0254) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0254.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0254, List.all_append, Bool.and_self,
      w150D6Samples0254Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0255Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13244, 13714, 14654, 16740, 17316, 17932], 26⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 87615474⟩, ⟨80000094, 0⟩, ⟨96393542, 0⟩⟩⟩]

theorem w150D6Samples0255Chunk01_first : w150D6Samples0255Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0255Chunk01_second : w150D6Samples0255Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0255Chunk01_third : w150D6Samples0255Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0255Chunk01_fourth : w150D6Samples0255Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0255Chunk01_fifth : w150D6Samples0255Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0255 : List (SampleRow 6) :=
  w150D6Samples0255Chunk01

theorem w150D6Samples0255_first {row : SampleRow 6} (h : row ∈ w150D6Samples0255) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0255.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0255, List.all_append, Bool.and_self,
      w150D6Samples0255Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0255_second {row : SampleRow 6} (h : row ∈ w150D6Samples0255) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0255.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0255, List.all_append, Bool.and_self,
      w150D6Samples0255Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0255_third {row : SampleRow 6} (h : row ∈ w150D6Samples0255) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0255.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0255, List.all_append, Bool.and_self,
      w150D6Samples0255Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0255_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0255) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0255.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0255, List.all_append, Bool.and_self,
      w150D6Samples0255Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0255_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0255) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0255.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0255, List.all_append, Bool.and_self,
      w150D6Samples0255Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0256Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10122, 10230, 11682, 12342, 13320, 14304], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85923166⟩, ⟨67111206, 0⟩, ⟨89430722, 0⟩⟩⟩]

theorem w150D6Samples0256Chunk01_first : w150D6Samples0256Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0256Chunk01_second : w150D6Samples0256Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0256Chunk01_third : w150D6Samples0256Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0256Chunk01_fourth : w150D6Samples0256Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0256Chunk01_fifth : w150D6Samples0256Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0256 : List (SampleRow 6) :=
  w150D6Samples0256Chunk01

theorem w150D6Samples0256_first {row : SampleRow 6} (h : row ∈ w150D6Samples0256) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0256.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0256, List.all_append, Bool.and_self,
      w150D6Samples0256Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0256_second {row : SampleRow 6} (h : row ∈ w150D6Samples0256) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0256.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0256, List.all_append, Bool.and_self,
      w150D6Samples0256Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0256_third {row : SampleRow 6} (h : row ∈ w150D6Samples0256) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0256.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0256, List.all_append, Bool.and_self,
      w150D6Samples0256Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0256_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0256) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0256.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0256, List.all_append, Bool.and_self,
      w150D6Samples0256Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0256_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0256) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0256.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0256, List.all_append, Bool.and_self,
      w150D6Samples0256Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0257Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8566, 8638, 8710, 9362, 10656, 11668], 16⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85077012⟩, ⟨60666762, 0⟩, ⟨85949312, 0⟩⟩⟩]

theorem w150D6Samples0257Chunk01_first : w150D6Samples0257Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0257Chunk01_second : w150D6Samples0257Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0257Chunk01_third : w150D6Samples0257Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0257Chunk01_fourth : w150D6Samples0257Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0257Chunk01_fifth : w150D6Samples0257Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0257 : List (SampleRow 6) :=
  w150D6Samples0257Chunk01

theorem w150D6Samples0257_first {row : SampleRow 6} (h : row ∈ w150D6Samples0257) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0257.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0257, List.all_append, Bool.and_self,
      w150D6Samples0257Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0257_second {row : SampleRow 6} (h : row ∈ w150D6Samples0257) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0257.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0257, List.all_append, Bool.and_self,
      w150D6Samples0257Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0257_third {row : SampleRow 6} (h : row ∈ w150D6Samples0257) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0257.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0257, List.all_append, Bool.and_self,
      w150D6Samples0257Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0257_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0257) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0257.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0257, List.all_append, Bool.and_self,
      w150D6Samples0257Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0257_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0257) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0257.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0257, List.all_append, Bool.and_self,
      w150D6Samples0257Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0258Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4592, 5290, 6142, 6584, 6616, 6776], 10⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 234230858⟩, ⟨199333428, 0⟩, ⟨257817046, 0⟩⟩⟩]

theorem w150D6Samples0258Chunk01_first : w150D6Samples0258Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0258Chunk01_second : w150D6Samples0258Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0258Chunk01_third : w150D6Samples0258Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0258Chunk01_fourth : w150D6Samples0258Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0258Chunk01_fifth : w150D6Samples0258Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0258 : List (SampleRow 6) :=
  w150D6Samples0258Chunk01

theorem w150D6Samples0258_first {row : SampleRow 6} (h : row ∈ w150D6Samples0258) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0258.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0258, List.all_append, Bool.and_self,
      w150D6Samples0258Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0258_second {row : SampleRow 6} (h : row ∈ w150D6Samples0258) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0258.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0258, List.all_append, Bool.and_self,
      w150D6Samples0258Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0258_third {row : SampleRow 6} (h : row ∈ w150D6Samples0258) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0258.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0258, List.all_append, Bool.and_self,
      w150D6Samples0258Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0258_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0258) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0258.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0258, List.all_append, Bool.and_self,
      w150D6Samples0258Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0258_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0258) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0258.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0258, List.all_append, Bool.and_self,
      w150D6Samples0258Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
