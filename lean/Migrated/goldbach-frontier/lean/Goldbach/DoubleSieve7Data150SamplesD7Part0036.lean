import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0087Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11507, 11773, 11859, 12073, 12206, 12472, 18110], 25⟩, ⟨⟨0, 322692592⟩, ⟨0, 240000000⟩, ⟨0, 157307910⟩, ⟨583333672, 0⟩, ⟨209378030, 0⟩⟩⟩]

theorem w150D7Samples0087Chunk01_first : w150D7Samples0087Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0087Chunk01_second : w150D7Samples0087Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0087Chunk01_third : w150D7Samples0087Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0087Chunk01_fourth : w150D7Samples0087Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0087Chunk01_fifth : w150D7Samples0087Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0087 : List (SampleRow 7) :=
  w150D7Samples0087Chunk01

theorem w150D7Samples0087_first {row : SampleRow 7} (h : row ∈ w150D7Samples0087) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0087.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0087, List.all_append, Bool.and_self,
      w150D7Samples0087Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0087_second {row : SampleRow 7} (h : row ∈ w150D7Samples0087) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0087.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0087, List.all_append, Bool.and_self,
      w150D7Samples0087Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0087_third {row : SampleRow 7} (h : row ∈ w150D7Samples0087) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0087.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0087, List.all_append, Bool.and_self,
      w150D7Samples0087Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0087_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0087) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0087.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0087, List.all_append, Bool.and_self,
      w150D7Samples0087Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0087_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0087) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0087.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0087, List.all_append, Bool.and_self,
      w150D7Samples0087Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0088Chunk01 : List (SampleRow 7) := [
  ⟨⟨![5485, 5563, 5602, 5628, 5667, 5745, 9510], 12⟩, ⟨⟨0, 322692592⟩, ⟨0, 240000000⟩, ⟨0, 174615612⟩, ⟨540000302, 0⟩, ⟨223128020, 0⟩⟩⟩]

theorem w150D7Samples0088Chunk01_first : w150D7Samples0088Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0088Chunk01_second : w150D7Samples0088Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0088Chunk01_third : w150D7Samples0088Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0088Chunk01_fourth : w150D7Samples0088Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0088Chunk01_fifth : w150D7Samples0088Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0088 : List (SampleRow 7) :=
  w150D7Samples0088Chunk01

theorem w150D7Samples0088_first {row : SampleRow 7} (h : row ∈ w150D7Samples0088) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0088.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0088, List.all_append, Bool.and_self,
      w150D7Samples0088Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0088_second {row : SampleRow 7} (h : row ∈ w150D7Samples0088) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0088.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0088, List.all_append, Bool.and_self,
      w150D7Samples0088Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0088_third {row : SampleRow 7} (h : row ∈ w150D7Samples0088) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0088.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0088, List.all_append, Bool.and_self,
      w150D7Samples0088Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0088_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0088) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0088.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0088, List.all_append, Bool.and_self,
      w150D7Samples0088Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0088_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0088) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0088.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0088, List.all_append, Bool.and_self,
      w150D7Samples0088Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
