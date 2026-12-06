import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0023Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14530, 14581, 14955, 15295, 15652, 16315, 16672], 30⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

theorem w150D7Samples0023Chunk01_first : w150D7Samples0023Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0023Chunk01_second : w150D7Samples0023Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0023Chunk01_third : w150D7Samples0023Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0023Chunk01_fourth : w150D7Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0023Chunk01_fifth : w150D7Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0023 : List (SampleRow 7) :=
  w150D7Samples0023Chunk01

theorem w150D7Samples0023_first {row : SampleRow 7} (h : row ∈ w150D7Samples0023) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0023.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0023, List.all_append, Bool.and_self,
      w150D7Samples0023Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0023_second {row : SampleRow 7} (h : row ∈ w150D7Samples0023) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0023.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0023, List.all_append, Bool.and_self,
      w150D7Samples0023Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0023_third {row : SampleRow 7} (h : row ∈ w150D7Samples0023) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0023.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0023, List.all_append, Bool.and_self,
      w150D7Samples0023Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0023_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0023) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0023.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0023, List.all_append, Bool.and_self,
      w150D7Samples0023Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0023_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0023) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0023.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0023, List.all_append, Bool.and_self,
      w150D7Samples0023Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0024Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11100, 11151, 11576, 11678, 12086, 12545, 12664], 23⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

theorem w150D7Samples0024Chunk01_first : w150D7Samples0024Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0024Chunk01_second : w150D7Samples0024Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0024Chunk01_third : w150D7Samples0024Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0024Chunk01_fourth : w150D7Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0024Chunk01_fifth : w150D7Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0024 : List (SampleRow 7) :=
  w150D7Samples0024Chunk01

theorem w150D7Samples0024_first {row : SampleRow 7} (h : row ∈ w150D7Samples0024) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0024.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0024, List.all_append, Bool.and_self,
      w150D7Samples0024Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0024_second {row : SampleRow 7} (h : row ∈ w150D7Samples0024) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0024.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0024, List.all_append, Bool.and_self,
      w150D7Samples0024Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0024_third {row : SampleRow 7} (h : row ∈ w150D7Samples0024) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0024.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0024, List.all_append, Bool.and_self,
      w150D7Samples0024Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0024_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0024) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0024.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0024, List.all_append, Bool.and_self,
      w150D7Samples0024Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0024_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0024) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0024.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0024, List.all_append, Bool.and_self,
      w150D7Samples0024Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0025Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14547, 14598, 15040, 15278, 15397, 16230, 16910], 30⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

theorem w150D7Samples0025Chunk01_first : w150D7Samples0025Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0025Chunk01_second : w150D7Samples0025Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0025Chunk01_third : w150D7Samples0025Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0025Chunk01_fourth : w150D7Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0025Chunk01_fifth : w150D7Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0025 : List (SampleRow 7) :=
  w150D7Samples0025Chunk01

theorem w150D7Samples0025_first {row : SampleRow 7} (h : row ∈ w150D7Samples0025) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0025.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0025, List.all_append, Bool.and_self,
      w150D7Samples0025Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0025_second {row : SampleRow 7} (h : row ∈ w150D7Samples0025) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0025.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0025, List.all_append, Bool.and_self,
      w150D7Samples0025Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0025_third {row : SampleRow 7} (h : row ∈ w150D7Samples0025) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0025.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0025, List.all_append, Bool.and_self,
      w150D7Samples0025Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0025_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0025) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0025.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0025, List.all_append, Bool.and_self,
      w150D7Samples0025Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0025_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0025) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0025.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0025, List.all_append, Bool.and_self,
      w150D7Samples0025Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0026Chunk01 : List (SampleRow 7) := [
  ⟨⟨![12012, 12063, 12505, 12845, 12964, 13593, 14018], 25⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

theorem w150D7Samples0026Chunk01_first : w150D7Samples0026Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0026Chunk01_second : w150D7Samples0026Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0026Chunk01_third : w150D7Samples0026Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0026Chunk01_fourth : w150D7Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0026Chunk01_fifth : w150D7Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0026 : List (SampleRow 7) :=
  w150D7Samples0026Chunk01

theorem w150D7Samples0026_first {row : SampleRow 7} (h : row ∈ w150D7Samples0026) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0026.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0026, List.all_append, Bool.and_self,
      w150D7Samples0026Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0026_second {row : SampleRow 7} (h : row ∈ w150D7Samples0026) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0026.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0026, List.all_append, Bool.and_self,
      w150D7Samples0026Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0026_third {row : SampleRow 7} (h : row ∈ w150D7Samples0026) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0026.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0026, List.all_append, Bool.and_self,
      w150D7Samples0026Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0026_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0026) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0026.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0026, List.all_append, Bool.and_self,
      w150D7Samples0026Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0026_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0026) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0026.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0026, List.all_append, Bool.and_self,
      w150D7Samples0026Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
