import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0481Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6528, 7188, 8364, 9264, 9336, 9720], 14⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨0, 92307782⟩, ⟨73555606, 0⟩, ⟨101901258, 0⟩⟩⟩]

theorem w150D6Samples0481Chunk01_first : w150D6Samples0481Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0481Chunk01_second : w150D6Samples0481Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0481Chunk01_third : w150D6Samples0481Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0481Chunk01_fourth : w150D6Samples0481Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0481Chunk01_fifth : w150D6Samples0481Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0481 : List (SampleRow 6) :=
  w150D6Samples0481Chunk01

theorem w150D6Samples0481_first {row : SampleRow 6} (h : row ∈ w150D6Samples0481) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0481.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0481, List.all_append, Bool.and_self,
      w150D6Samples0481Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0481_second {row : SampleRow 6} (h : row ∈ w150D6Samples0481) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0481.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0481, List.all_append, Bool.and_self,
      w150D6Samples0481Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0481_third {row : SampleRow 6} (h : row ∈ w150D6Samples0481) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0481.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0481, List.all_append, Bool.and_self,
      w150D6Samples0481Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0481_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0481) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0481.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0481, List.all_append, Bool.and_self,
      w150D6Samples0481Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0481_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0481) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0481.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0481, List.all_append, Bool.and_self,
      w150D6Samples0481Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0482Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13908, 14574, 15906, 18576, 18696, 19140], 28⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨0, 88538550⟩, ⟨80000050, 0⟩, ⟨100239720, 0⟩⟩⟩]

theorem w150D6Samples0482Chunk01_first : w150D6Samples0482Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0482Chunk01_second : w150D6Samples0482Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0482Chunk01_third : w150D6Samples0482Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0482Chunk01_fourth : w150D6Samples0482Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0482Chunk01_fifth : w150D6Samples0482Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0482 : List (SampleRow 6) :=
  w150D6Samples0482Chunk01

theorem w150D6Samples0482_first {row : SampleRow 6} (h : row ∈ w150D6Samples0482) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0482.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0482, List.all_append, Bool.and_self,
      w150D6Samples0482Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0482_second {row : SampleRow 6} (h : row ∈ w150D6Samples0482) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0482.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0482, List.all_append, Bool.and_self,
      w150D6Samples0482Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0482_third {row : SampleRow 6} (h : row ∈ w150D6Samples0482) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0482.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0482, List.all_append, Bool.and_self,
      w150D6Samples0482Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0482_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0482) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0482.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0482, List.all_append, Bool.and_self,
      w150D6Samples0482Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0482_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0482) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0482.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0482, List.all_append, Bool.and_self,
      w150D6Samples0482Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0483Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4176, 4212, 5796, 5952, 6000, 6264], 9⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨0, 96077014⟩, ⟨67111162, 0⟩, ⟨103562796, 0⟩⟩⟩]

theorem w150D6Samples0483Chunk01_first : w150D6Samples0483Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0483Chunk01_second : w150D6Samples0483Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0483Chunk01_third : w150D6Samples0483Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0483Chunk01_fourth : w150D6Samples0483Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0483Chunk01_fifth : w150D6Samples0483Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0483Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4576, 5258, 6142, 6616, 6632, 6776], 10⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 379692398⟩, ⟨331555604, 0⟩, ⟨421660230, 0⟩⟩⟩]

theorem w150D6Samples0483Chunk02_first : w150D6Samples0483Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0483Chunk02_second : w150D6Samples0483Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0483Chunk02_third : w150D6Samples0483Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0483Chunk02_fourth : w150D6Samples0483Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0483Chunk02_fifth : w150D6Samples0483Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0483 : List (SampleRow 6) :=
  w150D6Samples0483Chunk01 ++ w150D6Samples0483Chunk02

theorem w150D6Samples0483_first {row : SampleRow 6} (h : row ∈ w150D6Samples0483) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0483.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0483, List.all_append, Bool.and_self,
      w150D6Samples0483Chunk01_first, w150D6Samples0483Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0483_second {row : SampleRow 6} (h : row ∈ w150D6Samples0483) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0483.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0483, List.all_append, Bool.and_self,
      w150D6Samples0483Chunk01_second, w150D6Samples0483Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0483_third {row : SampleRow 6} (h : row ∈ w150D6Samples0483) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0483.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0483, List.all_append, Bool.and_self,
      w150D6Samples0483Chunk01_third, w150D6Samples0483Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0483_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0483) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0483.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0483, List.all_append, Bool.and_self,
      w150D6Samples0483Chunk01_fourth, w150D6Samples0483Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0483_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0483) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0483.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0483, List.all_append, Bool.and_self,
      w150D6Samples0483Chunk01_fifth, w150D6Samples0483Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0484Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7328, 8344, 9800, 10592, 10688, 10848], 16⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 236307782⟩, ⟨192888938, 0⟩, ⟨262726470, 0⟩⟩⟩]

theorem w150D6Samples0484Chunk01_first : w150D6Samples0484Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0484Chunk01_second : w150D6Samples0484Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0484Chunk01_third : w150D6Samples0484Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0484Chunk01_fourth : w150D6Samples0484Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0484Chunk01_fifth : w150D6Samples0484Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0484 : List (SampleRow 6) :=
  w150D6Samples0484Chunk01

theorem w150D6Samples0484_first {row : SampleRow 6} (h : row ∈ w150D6Samples0484) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0484.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0484, List.all_append, Bool.and_self,
      w150D6Samples0484Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0484_second {row : SampleRow 6} (h : row ∈ w150D6Samples0484) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0484.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0484, List.all_append, Bool.and_self,
      w150D6Samples0484Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0484_third {row : SampleRow 6} (h : row ∈ w150D6Samples0484) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0484.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0484, List.all_append, Bool.and_self,
      w150D6Samples0484Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0484_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0484) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0484.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0484, List.all_append, Bool.and_self,
      w150D6Samples0484Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0484_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0484) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0484.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0484, List.all_append, Bool.and_self,
      w150D6Samples0484Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0485Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12944, 14506, 16990, 18560, 18688, 19112], 28⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 92923166⟩, ⟨54222272, 0⟩, ⟨103792710, 0⟩⟩⟩]

theorem w150D6Samples0485Chunk01_first : w150D6Samples0485Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0485Chunk01_second : w150D6Samples0485Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0485Chunk01_third : w150D6Samples0485Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0485Chunk01_fourth : w150D6Samples0485Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0485Chunk01_fifth : w150D6Samples0485Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0485 : List (SampleRow 6) :=
  w150D6Samples0485Chunk01

theorem w150D6Samples0485_first {row : SampleRow 6} (h : row ∈ w150D6Samples0485) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0485.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0485, List.all_append, Bool.and_self,
      w150D6Samples0485Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0485_second {row : SampleRow 6} (h : row ∈ w150D6Samples0485) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0485.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0485, List.all_append, Bool.and_self,
      w150D6Samples0485Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0485_third {row : SampleRow 6} (h : row ∈ w150D6Samples0485) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0485.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0485, List.all_append, Bool.and_self,
      w150D6Samples0485Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0485_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0485) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0485.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0485, List.all_append, Bool.and_self,
      w150D6Samples0485Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0485_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0485) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0485.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0485, List.all_append, Bool.and_self,
      w150D6Samples0485Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
