import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0087Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6990, 7884, 8384, 8682, 8964, 9496], 14⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 84384706⟩, ⟨66000140, 0⟩, ⟨90583694, 0⟩⟩⟩]

theorem w150D6Samples0087Chunk01_first : w150D6Samples0087Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0087Chunk01_second : w150D6Samples0087Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0087Chunk01_third : w150D6Samples0087Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0087Chunk01_fourth : w150D6Samples0087Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0087Chunk01_fifth : w150D6Samples0087Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0087 : List (SampleRow 6) :=
  w150D6Samples0087Chunk01

theorem w150D6Samples0087_first {row : SampleRow 6} (h : row ∈ w150D6Samples0087) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0087.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0087, List.all_append, Bool.and_self,
      w150D6Samples0087Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0087_second {row : SampleRow 6} (h : row ∈ w150D6Samples0087) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0087.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0087, List.all_append, Bool.and_self,
      w150D6Samples0087Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0087_third {row : SampleRow 6} (h : row ∈ w150D6Samples0087) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0087.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0087, List.all_append, Bool.and_self,
      w150D6Samples0087Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0087_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0087) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0087.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0087, List.all_append, Bool.and_self,
      w150D6Samples0087Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0087_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0087) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0087.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0087, List.all_append, Bool.and_self,
      w150D6Samples0087Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0088Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11089, 12122, 12926, 13779, 14181, 15103], 22⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 82923168⟩, ⟨62222362, 0⟩, ⟨87518736, 0⟩⟩⟩]

theorem w150D6Samples0088Chunk01_first : w150D6Samples0088Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0088Chunk01_second : w150D6Samples0088Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0088Chunk01_third : w150D6Samples0088Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0088Chunk01_fourth : w150D6Samples0088Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0088Chunk01_fifth : w150D6Samples0088Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0088 : List (SampleRow 6) :=
  w150D6Samples0088Chunk01

theorem w150D6Samples0088_first {row : SampleRow 6} (h : row ∈ w150D6Samples0088) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0088.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0088, List.all_append, Bool.and_self,
      w150D6Samples0088Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0088_second {row : SampleRow 6} (h : row ∈ w150D6Samples0088) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0088.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0088, List.all_append, Bool.and_self,
      w150D6Samples0088Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0088_third {row : SampleRow 6} (h : row ∈ w150D6Samples0088) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0088.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0088, List.all_append, Bool.and_self,
      w150D6Samples0088Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0088_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0088) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0088.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0088, List.all_append, Bool.and_self,
      w150D6Samples0088Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0088_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0088) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0088.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0088, List.all_append, Bool.and_self,
      w150D6Samples0088Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0089Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6236, 6490, 6934, 7587, 7809, 8144], 12⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 84384706⟩, ⟨66000140, 0⟩, ⟨90583694, 0⟩⟩⟩]

theorem w150D6Samples0089Chunk01_first : w150D6Samples0089Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0089Chunk01_second : w150D6Samples0089Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0089Chunk01_third : w150D6Samples0089Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0089Chunk01_fourth : w150D6Samples0089Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0089Chunk01_fifth : w150D6Samples0089Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0089 : List (SampleRow 6) :=
  w150D6Samples0089Chunk01

theorem w150D6Samples0089_first {row : SampleRow 6} (h : row ∈ w150D6Samples0089) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0089.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0089, List.all_append, Bool.and_self,
      w150D6Samples0089Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0089_second {row : SampleRow 6} (h : row ∈ w150D6Samples0089) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0089.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0089, List.all_append, Bool.and_self,
      w150D6Samples0089Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0089_third {row : SampleRow 6} (h : row ∈ w150D6Samples0089) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0089.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0089, List.all_append, Bool.and_self,
      w150D6Samples0089Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0089_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0089) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0089.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0089, List.all_append, Bool.and_self,
      w150D6Samples0089Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0089_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0089) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0089.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0089, List.all_append, Bool.and_self,
      w150D6Samples0089Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0090Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6117, 6360, 7164, 7386, 7722, 8451], 12⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 81461630⟩, ⟨58444584, 0⟩, ⟨84453778, 0⟩⟩⟩]

theorem w150D6Samples0090Chunk01_first : w150D6Samples0090Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0090Chunk01_second : w150D6Samples0090Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0090Chunk01_third : w150D6Samples0090Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0090Chunk01_fourth : w150D6Samples0090Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0090Chunk01_fifth : w150D6Samples0090Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0090 : List (SampleRow 6) :=
  w150D6Samples0090Chunk01

theorem w150D6Samples0090_first {row : SampleRow 6} (h : row ∈ w150D6Samples0090) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0090.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0090, List.all_append, Bool.and_self,
      w150D6Samples0090Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0090_second {row : SampleRow 6} (h : row ∈ w150D6Samples0090) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0090.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0090, List.all_append, Bool.and_self,
      w150D6Samples0090Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0090_third {row : SampleRow 6} (h : row ∈ w150D6Samples0090) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0090.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0090, List.all_append, Bool.and_self,
      w150D6Samples0090Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0090_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0090) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0090.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0090, List.all_append, Bool.and_self,
      w150D6Samples0090Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0090_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0090) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0090.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0090, List.all_append, Bool.and_self,
      w150D6Samples0090Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0091Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7561, 7796, 7952, 8162, 8624, 10305], 14⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 80000092⟩, ⟨54666806, 0⟩, ⟨81388820, 0⟩⟩⟩]

theorem w150D6Samples0091Chunk01_first : w150D6Samples0091Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0091Chunk01_second : w150D6Samples0091Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0091Chunk01_third : w150D6Samples0091Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0091Chunk01_fourth : w150D6Samples0091Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0091Chunk01_fifth : w150D6Samples0091Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0091 : List (SampleRow 6) :=
  w150D6Samples0091Chunk01

theorem w150D6Samples0091_first {row : SampleRow 6} (h : row ∈ w150D6Samples0091) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0091.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0091, List.all_append, Bool.and_self,
      w150D6Samples0091Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0091_second {row : SampleRow 6} (h : row ∈ w150D6Samples0091) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0091.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0091, List.all_append, Bool.and_self,
      w150D6Samples0091Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0091_third {row : SampleRow 6} (h : row ∈ w150D6Samples0091) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0091.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0091, List.all_append, Bool.and_self,
      w150D6Samples0091Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0091_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0091) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0091.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0091, List.all_append, Bool.and_self,
      w150D6Samples0091Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0091_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0091) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0091.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0091, List.all_append, Bool.and_self,
      w150D6Samples0091Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0092Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7996, 9016, 9892, 9924, 9940, 10832], 16⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 90461628⟩, ⟨55777920, 0⟩, ⟨97569592, 0⟩⟩⟩]

theorem w150D6Samples0092Chunk01_first : w150D6Samples0092Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0092Chunk01_second : w150D6Samples0092Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0092Chunk01_third : w150D6Samples0092Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0092Chunk01_fourth : w150D6Samples0092Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0092Chunk01_fifth : w150D6Samples0092Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0092 : List (SampleRow 6) :=
  w150D6Samples0092Chunk01

theorem w150D6Samples0092_first {row : SampleRow 6} (h : row ∈ w150D6Samples0092) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0092.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0092, List.all_append, Bool.and_self,
      w150D6Samples0092Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0092_second {row : SampleRow 6} (h : row ∈ w150D6Samples0092) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0092.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0092, List.all_append, Bool.and_self,
      w150D6Samples0092Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0092_third {row : SampleRow 6} (h : row ∈ w150D6Samples0092) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0092.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0092, List.all_append, Bool.and_self,
      w150D6Samples0092Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0092_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0092) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0092.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0092, List.all_append, Bool.and_self,
      w150D6Samples0092Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0092_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0092) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0092.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0092, List.all_append, Bool.and_self,
      w150D6Samples0092Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
