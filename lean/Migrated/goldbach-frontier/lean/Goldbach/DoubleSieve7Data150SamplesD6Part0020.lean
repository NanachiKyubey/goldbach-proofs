import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0093Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8184, 9000, 9712, 9752, 10112, 10840], 16⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 89000090⟩, ⟨52000142, 0⟩, ⟨94504634, 0⟩⟩⟩]

theorem w150D6Samples0093Chunk01_first : w150D6Samples0093Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0093Chunk01_second : w150D6Samples0093Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0093Chunk01_third : w150D6Samples0093Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0093Chunk01_fourth : w150D6Samples0093Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0093Chunk01_fifth : w150D6Samples0093Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0093 : List (SampleRow 6) :=
  w150D6Samples0093Chunk01

theorem w150D6Samples0093_first {row : SampleRow 6} (h : row ∈ w150D6Samples0093) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0093.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0093, List.all_append, Bool.and_self,
      w150D6Samples0093Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0093_second {row : SampleRow 6} (h : row ∈ w150D6Samples0093) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0093.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0093, List.all_append, Bool.and_self,
      w150D6Samples0093Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0093_third {row : SampleRow 6} (h : row ∈ w150D6Samples0093) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0093.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0093, List.all_append, Bool.and_self,
      w150D6Samples0093Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0093_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0093) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0093.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0093, List.all_append, Bool.and_self,
      w150D6Samples0093Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0093_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0093) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0093.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0093, List.all_append, Bool.and_self,
      w150D6Samples0093Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0094Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11442, 12134, 13174, 13521, 14009, 14920], 22⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 87538552⟩, ⟨48222364, 0⟩, ⟨91439676, 0⟩⟩⟩]

theorem w150D6Samples0094Chunk01_first : w150D6Samples0094Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0094Chunk01_second : w150D6Samples0094Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0094Chunk01_third : w150D6Samples0094Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0094Chunk01_fourth : w150D6Samples0094Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0094Chunk01_fifth : w150D6Samples0094Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0094 : List (SampleRow 6) :=
  w150D6Samples0094Chunk01

theorem w150D6Samples0094_first {row : SampleRow 6} (h : row ∈ w150D6Samples0094) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0094.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0094, List.all_append, Bool.and_self,
      w150D6Samples0094Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0094_second {row : SampleRow 6} (h : row ∈ w150D6Samples0094) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0094.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0094, List.all_append, Bool.and_self,
      w150D6Samples0094Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0094_third {row : SampleRow 6} (h : row ∈ w150D6Samples0094) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0094.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0094, List.all_append, Bool.and_self,
      w150D6Samples0094Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0094_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0094) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0094.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0094, List.all_append, Bool.and_self,
      w150D6Samples0094Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0094_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0094) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0094.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0094, List.all_append, Bool.and_self,
      w150D6Samples0094Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0095Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6384, 6408, 7032, 7470, 7770, 8136], 12⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 89000090⟩, ⟨52000142, 0⟩, ⟨94504634, 0⟩⟩⟩]

theorem w150D6Samples0095Chunk01_first : w150D6Samples0095Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0095Chunk01_second : w150D6Samples0095Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0095Chunk01_third : w150D6Samples0095Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0095Chunk01_fourth : w150D6Samples0095Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0095Chunk01_fifth : w150D6Samples0095Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0095 : List (SampleRow 6) :=
  w150D6Samples0095Chunk01

theorem w150D6Samples0095_first {row : SampleRow 6} (h : row ∈ w150D6Samples0095) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0095.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0095, List.all_append, Bool.and_self,
      w150D6Samples0095Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0095_second {row : SampleRow 6} (h : row ∈ w150D6Samples0095) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0095.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0095, List.all_append, Bool.and_self,
      w150D6Samples0095Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0095_third {row : SampleRow 6} (h : row ∈ w150D6Samples0095) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0095.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0095, List.all_append, Bool.and_self,
      w150D6Samples0095Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0095_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0095) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0095.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0095, List.all_append, Bool.and_self,
      w150D6Samples0095Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0095_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0095) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0095.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0095, List.all_append, Bool.and_self,
      w150D6Samples0095Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0096Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12626, 13010, 14442, 14640, 15238, 16444], 24⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 86077014⟩, ⟨44444586, 0⟩, ⟨88374718, 0⟩⟩⟩]

theorem w150D6Samples0096Chunk01_first : w150D6Samples0096Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0096Chunk01_second : w150D6Samples0096Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0096Chunk01_third : w150D6Samples0096Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0096Chunk01_fourth : w150D6Samples0096Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0096Chunk01_fifth : w150D6Samples0096Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0096 : List (SampleRow 6) :=
  w150D6Samples0096Chunk01

theorem w150D6Samples0096_first {row : SampleRow 6} (h : row ∈ w150D6Samples0096) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0096.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0096, List.all_append, Bool.and_self,
      w150D6Samples0096Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0096_second {row : SampleRow 6} (h : row ∈ w150D6Samples0096) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0096.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0096, List.all_append, Bool.and_self,
      w150D6Samples0096Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0096_third {row : SampleRow 6} (h : row ∈ w150D6Samples0096) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0096.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0096, List.all_append, Bool.and_self,
      w150D6Samples0096Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0096_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0096) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0096.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0096, List.all_append, Bool.and_self,
      w150D6Samples0096Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0096_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0096) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0096.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0096, List.all_append, Bool.and_self,
      w150D6Samples0096Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0097Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7672, 7796, 8014, 8113, 8587, 10218], 14⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 84615476⟩, ⟨40666808, 0⟩, ⟨85309760, 0⟩⟩⟩]

theorem w150D6Samples0097Chunk01_first : w150D6Samples0097Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0097Chunk01_second : w150D6Samples0097Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0097Chunk01_third : w150D6Samples0097Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0097Chunk01_fourth : w150D6Samples0097Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0097Chunk01_fifth : w150D6Samples0097Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0097 : List (SampleRow 6) :=
  w150D6Samples0097Chunk01

theorem w150D6Samples0097_first {row : SampleRow 6} (h : row ∈ w150D6Samples0097) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0097.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0097, List.all_append, Bool.and_self,
      w150D6Samples0097Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0097_second {row : SampleRow 6} (h : row ∈ w150D6Samples0097) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0097.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0097, List.all_append, Bool.and_self,
      w150D6Samples0097Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0097_third {row : SampleRow 6} (h : row ∈ w150D6Samples0097) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0097.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0097, List.all_append, Bool.and_self,
      w150D6Samples0097Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0097_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0097) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0097.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0097, List.all_append, Bool.and_self,
      w150D6Samples0097Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0097_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0097) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0097.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0097, List.all_append, Bool.and_self,
      w150D6Samples0097Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
