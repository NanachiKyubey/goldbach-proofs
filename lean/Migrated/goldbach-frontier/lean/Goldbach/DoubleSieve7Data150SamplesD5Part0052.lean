import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0256Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5304, 5328, 5352, 5952, 6864], 8⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨101999968, 0⟩, ⟨0, 104000024⟩, ⟨35769238, 0⟩⟩⟩,
  ⟨⟨![3312, 3324, 3336, 3516, 4512], 5⟩, ⟨⟨9230744, 0⟩, ⟨0, 0⟩, ⟨101999974, 0⟩, ⟨0, 128000024⟩, ⟨46830778, 0⟩⟩⟩,
  ⟨⟨![3312, 3324, 3348, 3492, 4524], 5⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨111538436, 0⟩, ⟨0, 130666690⟩, ⟨34108982, 0⟩⟩⟩]

theorem w150D5Samples0256Chunk01_first : w150D5Samples0256Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0256Chunk01_second : w150D5Samples0256Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0256Chunk01_third : w150D5Samples0256Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0256Chunk01_fourth : w150D5Samples0256Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0256Chunk01_fifth : w150D5Samples0256Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0256Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3312, 3336, 3348, 3468, 4536], 5⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨121076898, 0⟩, ⟨0, 133333356⟩, ⟨21387186, 0⟩⟩⟩,
  ⟨⟨![6674, 6690, 6704, 6828, 9104], 10⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615360, 0⟩, ⟨0, 136000022⟩, ⟨8665390, 0⟩⟩⟩]

theorem w150D5Samples0256Chunk02_first : w150D5Samples0256Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0256Chunk02_second : w150D5Samples0256Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0256Chunk02_third : w150D5Samples0256Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0256Chunk02_fourth : w150D5Samples0256Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0256Chunk02_fifth : w150D5Samples0256Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0256 : List (SampleRow 5) :=
  w150D5Samples0256Chunk01 ++ w150D5Samples0256Chunk02

theorem w150D5Samples0256_first {row : SampleRow 5} (h : row ∈ w150D5Samples0256) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0256.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0256, List.all_append, Bool.and_self,
      w150D5Samples0256Chunk01_first, w150D5Samples0256Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0256_second {row : SampleRow 5} (h : row ∈ w150D5Samples0256) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0256.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0256, List.all_append, Bool.and_self,
      w150D5Samples0256Chunk01_second, w150D5Samples0256Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0256_third {row : SampleRow 5} (h : row ∈ w150D5Samples0256) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0256.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0256, List.all_append, Bool.and_self,
      w150D5Samples0256Chunk01_third, w150D5Samples0256Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0256_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0256) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0256.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0256, List.all_append, Bool.and_self,
      w150D5Samples0256Chunk01_fourth, w150D5Samples0256Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0256_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0256) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0256.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0256, List.all_append, Bool.and_self,
      w150D5Samples0256Chunk01_fifth, w150D5Samples0256Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0257Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7310, 7338, 7364, 7496, 10092], 11⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615360, 0⟩, ⟨0, 136000022⟩, ⟨8665390, 0⟩⟩⟩,
  ⟨⟨![5304, 5328, 5352, 6348, 6468], 8⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨101999962, 0⟩, ⟨0, 88000036⟩, ⟨28307698, 0⟩⟩⟩,
  ⟨⟨![4686, 4698, 4716, 4728, 6372], 7⟩, ⟨⟨0, 4615408⟩, ⟨248000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 529333350⟩, ⟨12387158, 0⟩⟩⟩]

theorem w150D5Samples0257Chunk01_first : w150D5Samples0257Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0257Chunk01_second : w150D5Samples0257Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0257Chunk01_third : w150D5Samples0257Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0257Chunk01_fourth : w150D5Samples0257Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0257Chunk01_fifth : w150D5Samples0257Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0257 : List (SampleRow 5) :=
  w150D5Samples0257Chunk01

theorem w150D5Samples0257_first {row : SampleRow 5} (h : row ∈ w150D5Samples0257) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0257.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0257, List.all_append, Bool.and_self,
      w150D5Samples0257Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0257_second {row : SampleRow 5} (h : row ∈ w150D5Samples0257) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0257.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0257, List.all_append, Bool.and_self,
      w150D5Samples0257Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0257_third {row : SampleRow 5} (h : row ∈ w150D5Samples0257) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0257.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0257, List.all_append, Bool.and_self,
      w150D5Samples0257Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0257_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0257) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0257.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0257, List.all_append, Bool.and_self,
      w150D5Samples0257Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0257_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0257) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0257.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0257, List.all_append, Bool.and_self,
      w150D5Samples0257Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0258Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7302, 7350, 7408, 7424, 10116], 11⟩, ⟨⟨0, 4615408⟩, ⟨248000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 529333350⟩, ⟨12387158, 0⟩⟩⟩,
  ⟨⟨![7968, 8016, 8088, 8892, 10236], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨101999968, 0⟩, ⟨0, 104000010⟩, ⟨40909822, 0⟩⟩⟩]

theorem w150D5Samples0258Chunk01_first : w150D5Samples0258Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0258Chunk01_second : w150D5Samples0258Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0258Chunk01_third : w150D5Samples0258Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0258Chunk01_fourth : w150D5Samples0258Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0258Chunk01_fifth : w150D5Samples0258Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0258 : List (SampleRow 5) :=
  w150D5Samples0258Chunk01

theorem w150D5Samples0258_first {row : SampleRow 5} (h : row ∈ w150D5Samples0258) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0258.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0258, List.all_append, Bool.and_self,
      w150D5Samples0258Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0258_second {row : SampleRow 5} (h : row ∈ w150D5Samples0258) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0258.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0258, List.all_append, Bool.and_self,
      w150D5Samples0258Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0258_third {row : SampleRow 5} (h : row ∈ w150D5Samples0258) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0258.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0258, List.all_append, Bool.and_self,
      w150D5Samples0258Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0258_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0258) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0258.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0258, List.all_append, Bool.and_self,
      w150D5Samples0258Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0258_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0258) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0258.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0258, List.all_append, Bool.and_self,
      w150D5Samples0258Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0259Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5976, 6012, 6072, 6252, 8088], 9⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨111538430, 0⟩, ⟨0, 106666676⟩, ⟨30798282, 0⟩⟩⟩,
  ⟨⟨![5304, 5328, 5392, 5552, 7224], 8⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨111538436, 0⟩, ⟨0, 130666676⟩, ⟨38172642, 0⟩⟩⟩,
  ⟨⟨![5304, 5352, 5392, 5504, 7248], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨121076898, 0⟩, ⟨0, 133333342⟩, ⟨25545078, 0⟩⟩⟩]

theorem w150D5Samples0259Chunk01_first : w150D5Samples0259Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0259Chunk01_second : w150D5Samples0259Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0259Chunk01_third : w150D5Samples0259Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0259Chunk01_fourth : w150D5Samples0259Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0259Chunk01_fifth : w150D5Samples0259Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0259 : List (SampleRow 5) :=
  w150D5Samples0259Chunk01

theorem w150D5Samples0259_first {row : SampleRow 5} (h : row ∈ w150D5Samples0259) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0259.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0259, List.all_append, Bool.and_self,
      w150D5Samples0259Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0259_second {row : SampleRow 5} (h : row ∈ w150D5Samples0259) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0259.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0259, List.all_append, Bool.and_self,
      w150D5Samples0259Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0259_third {row : SampleRow 5} (h : row ∈ w150D5Samples0259) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0259.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0259, List.all_append, Bool.and_self,
      w150D5Samples0259Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0259_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0259) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0259.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0259, List.all_append, Bool.and_self,
      w150D5Samples0259Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0259_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0259) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0259.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0259, List.all_append, Bool.and_self,
      w150D5Samples0259Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
