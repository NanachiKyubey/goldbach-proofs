import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0254Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4684, 5526, 5652, 6406, 6532], 8⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076948⟩, ⟨58666698, 0⟩, ⟨28307690, 0⟩⟩⟩,
  ⟨⟨![2500, 3490, 3710, 4040, 4260], 5⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538488⟩, ⟨48000032, 0⟩, ⟨17871794, 0⟩⟩⟩,
  ⟨⟨![2390, 3490, 3820, 4095, 4205], 5⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨37333366, 0⟩, ⟨7435898, 0⟩⟩⟩]

theorem w150D5Samples0254Chunk01_first : w150D5Samples0254Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0254Chunk01_second : w150D5Samples0254Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0254Chunk01_third : w150D5Samples0254Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0254Chunk01_fourth : w150D5Samples0254Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0254Chunk01_fifth : w150D5Samples0254Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0254Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3864, 5571, 5787, 6504, 7074], 8⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨37333366, 0⟩, ⟨7435898, 0⟩⟩⟩,
  ⟨⟨![3848, 5508, 5708, 6488, 7248], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨13333366, 0⟩, ⟨7435898, 0⟩⟩⟩]

theorem w150D5Samples0254Chunk02_first : w150D5Samples0254Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0254Chunk02_second : w150D5Samples0254Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0254Chunk02_third : w150D5Samples0254Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0254Chunk02_fourth : w150D5Samples0254Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0254Chunk02_fifth : w150D5Samples0254Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0254 : List (SampleRow 5) :=
  w150D5Samples0254Chunk01 ++ w150D5Samples0254Chunk02

theorem w150D5Samples0254_first {row : SampleRow 5} (h : row ∈ w150D5Samples0254) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0254.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0254, List.all_append, Bool.and_self,
      w150D5Samples0254Chunk01_first, w150D5Samples0254Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0254_second {row : SampleRow 5} (h : row ∈ w150D5Samples0254) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0254.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0254, List.all_append, Bool.and_self,
      w150D5Samples0254Chunk01_second, w150D5Samples0254Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0254_third {row : SampleRow 5} (h : row ∈ w150D5Samples0254) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0254.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0254, List.all_append, Bool.and_self,
      w150D5Samples0254Chunk01_third, w150D5Samples0254Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0254_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0254) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0254.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0254, List.all_append, Bool.and_self,
      w150D5Samples0254Chunk01_fourth, w150D5Samples0254Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0254_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0254) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0254.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0254, List.all_append, Bool.and_self,
      w150D5Samples0254Chunk01_fifth, w150D5Samples0254Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0255Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2374, 3427, 3521, 4024, 4654], 5⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨13333366, 0⟩, ⟨7435898, 0⟩⟩⟩,
  ⟨⟨![3302, 4842, 5612, 5667, 5777], 7⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨48000026, 0⟩, ⟨3173076, 0⟩⟩⟩,
  ⟨⟨![3312, 3324, 3336, 3348, 4680], 5⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨493846126, 0⟩, ⟨0, 544000044⟩, ⟨10630780, 0⟩⟩⟩]

theorem w150D5Samples0255Chunk01_first : w150D5Samples0255Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0255Chunk01_second : w150D5Samples0255Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0255Chunk01_third : w150D5Samples0255Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0255Chunk01_fourth : w150D5Samples0255Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0255Chunk01_fifth : w150D5Samples0255Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0255Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4694, 4698, 4700, 4728, 6380], 7⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨493846126, 0⟩, ⟨0, 544000030⟩, ⟨8665376, 0⟩⟩⟩,
  ⟨⟨![7982, 8010, 8036, 8096, 11076], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨493846126, 0⟩, ⟨0, 544000030⟩, ⟨8665376, 0⟩⟩⟩]

theorem w150D5Samples0255Chunk02_first : w150D5Samples0255Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0255Chunk02_second : w150D5Samples0255Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0255Chunk02_third : w150D5Samples0255Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0255Chunk02_fourth : w150D5Samples0255Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0255Chunk02_fifth : w150D5Samples0255Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0255 : List (SampleRow 5) :=
  w150D5Samples0255Chunk01 ++ w150D5Samples0255Chunk02

theorem w150D5Samples0255_first {row : SampleRow 5} (h : row ∈ w150D5Samples0255) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0255.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0255, List.all_append, Bool.and_self,
      w150D5Samples0255Chunk01_first, w150D5Samples0255Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0255_second {row : SampleRow 5} (h : row ∈ w150D5Samples0255) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0255.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0255, List.all_append, Bool.and_self,
      w150D5Samples0255Chunk01_second, w150D5Samples0255Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0255_third {row : SampleRow 5} (h : row ∈ w150D5Samples0255) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0255.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0255, List.all_append, Bool.and_self,
      w150D5Samples0255Chunk01_third, w150D5Samples0255Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0255_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0255) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0255.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0255, List.all_append, Bool.and_self,
      w150D5Samples0255Chunk01_fourth, w150D5Samples0255Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0255_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0255) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0255.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0255, List.all_append, Bool.and_self,
      w150D5Samples0255Chunk01_fifth, w150D5Samples0255Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
