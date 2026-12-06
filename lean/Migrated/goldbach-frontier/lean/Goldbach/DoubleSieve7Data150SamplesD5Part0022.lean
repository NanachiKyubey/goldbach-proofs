import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0093Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4410, 4806, 5976, 6012, 11196], 9⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨5230738, 0⟩, ⟨6666668, 0⟩, ⟨20460680, 0⟩⟩⟩,
  ⟨⟨![4632, 5388, 6624, 6672, 12684], 10⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2769198, 0⟩, ⟨6666668, 0⟩, ⟨31802558, 0⟩⟩⟩,
  ⟨⟨![5064, 5124, 7287, 7341, 14784], 11⟩, ⟨⟨6769206, 0⟩, ⟨0, 0⟩, ⟨307658, 0⟩, ⟨6666668, 0⟩, ⟨43144436, 0⟩⟩⟩]

theorem w150D5Samples0093Chunk01_first : w150D5Samples0093Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0093Chunk01_second : w150D5Samples0093Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0093Chunk01_third : w150D5Samples0093Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0093Chunk01_fourth : w150D5Samples0093Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0093Chunk01_fifth : w150D5Samples0093Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0093 : List (SampleRow 5) :=
  w150D5Samples0093Chunk01

theorem w150D5Samples0093_first {row : SampleRow 5} (h : row ∈ w150D5Samples0093) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0093.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0093, List.all_append, Bool.and_self,
      w150D5Samples0093Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0093_second {row : SampleRow 5} (h : row ∈ w150D5Samples0093) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0093.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0093, List.all_append, Bool.and_self,
      w150D5Samples0093Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0093_third {row : SampleRow 5} (h : row ∈ w150D5Samples0093) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0093.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0093, List.all_append, Bool.and_self,
      w150D5Samples0093Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0093_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0093) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0093.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0093, List.all_append, Bool.and_self,
      w150D5Samples0093Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0093_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0093) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0093.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0093, List.all_append, Bool.and_self,
      w150D5Samples0093Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0094Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3660, 3684, 5295, 5337, 10824], 8⟩, ⟨⟨0, 21846180⟩, ⟨0, 48000000⟩, ⟨0, 28307720⟩, ⟨14666668, 0⟩, ⟨43144436, 0⟩⟩⟩,
  ⟨⟨![7476, 7772, 7992, 8088, 11872], 12⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨14, 0⟩, ⟨7273058, 0⟩⟩⟩]

theorem w150D5Samples0094Chunk01_first : w150D5Samples0094Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0094Chunk01_second : w150D5Samples0094Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0094Chunk01_third : w150D5Samples0094Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0094Chunk01_fourth : w150D5Samples0094Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0094Chunk01_fifth : w150D5Samples0094Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0094 : List (SampleRow 5) :=
  w150D5Samples0094Chunk01

theorem w150D5Samples0094_first {row : SampleRow 5} (h : row ∈ w150D5Samples0094) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0094.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0094, List.all_append, Bool.and_self,
      w150D5Samples0094Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0094_second {row : SampleRow 5} (h : row ∈ w150D5Samples0094) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0094.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0094, List.all_append, Bool.and_self,
      w150D5Samples0094Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0094_third {row : SampleRow 5} (h : row ∈ w150D5Samples0094) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0094.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0094, List.all_append, Bool.and_self,
      w150D5Samples0094Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0094_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0094) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0094.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0094, List.all_append, Bool.and_self,
      w150D5Samples0094Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0094_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0094) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0094.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0094, List.all_append, Bool.and_self,
      w150D5Samples0094Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0095Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9060, 10060, 10656, 10784, 17040], 16⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨14, 0⟩, ⟨7273058, 0⟩⟩⟩]

theorem w150D5Samples0095Chunk01_first : w150D5Samples0095Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0095Chunk01_second : w150D5Samples0095Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0095Chunk01_third : w150D5Samples0095Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0095Chunk01_fourth : w150D5Samples0095Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0095Chunk01_fifth : w150D5Samples0095Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0095 : List (SampleRow 5) :=
  w150D5Samples0095Chunk01

theorem w150D5Samples0095_first {row : SampleRow 5} (h : row ∈ w150D5Samples0095) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0095.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0095, List.all_append, Bool.and_self,
      w150D5Samples0095Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0095_second {row : SampleRow 5} (h : row ∈ w150D5Samples0095) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0095.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0095, List.all_append, Bool.and_self,
      w150D5Samples0095Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0095_third {row : SampleRow 5} (h : row ∈ w150D5Samples0095) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0095.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0095, List.all_append, Bool.and_self,
      w150D5Samples0095Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0095_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0095) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0095.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0095, List.all_append, Bool.and_self,
      w150D5Samples0095Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0095_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0095) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0095.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0095, List.all_append, Bool.and_self,
      w150D5Samples0095Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0096Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8388, 9836, 10656, 10784, 17936], 16⟩, ⟨⟨0, 1576950⟩, ⟨0, 0⟩, ⟨7961506, 0⟩, ⟨14, 0⟩, ⟨7273060, 0⟩⟩⟩]

theorem w150D5Samples0096Chunk01_first : w150D5Samples0096Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0096Chunk01_second : w150D5Samples0096Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0096Chunk01_third : w150D5Samples0096Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0096Chunk01_fourth : w150D5Samples0096Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0096Chunk01_fifth : w150D5Samples0096Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0096 : List (SampleRow 5) :=
  w150D5Samples0096Chunk01

theorem w150D5Samples0096_first {row : SampleRow 5} (h : row ∈ w150D5Samples0096) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0096.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0096, List.all_append, Bool.and_self,
      w150D5Samples0096Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0096_second {row : SampleRow 5} (h : row ∈ w150D5Samples0096) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0096.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0096, List.all_append, Bool.and_self,
      w150D5Samples0096Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0096_third {row : SampleRow 5} (h : row ∈ w150D5Samples0096) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0096.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0096, List.all_append, Bool.and_self,
      w150D5Samples0096Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0096_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0096) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0096.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0096, List.all_append, Bool.and_self,
      w150D5Samples0096Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0096_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0096) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0096.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0096, List.all_append, Bool.and_self,
      w150D5Samples0096Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0097Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6234, 7358, 7992, 8096, 13520], 12⟩, ⟨⟨0, 1576950⟩, ⟨0, 0⟩, ⟨6115354, 0⟩, ⟨14, 0⟩, ⟨13471990, 0⟩⟩⟩]

theorem w150D5Samples0097Chunk01_first : w150D5Samples0097Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0097Chunk01_second : w150D5Samples0097Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0097Chunk01_third : w150D5Samples0097Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0097Chunk01_fourth : w150D5Samples0097Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0097Chunk01_fifth : w150D5Samples0097Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0097 : List (SampleRow 5) :=
  w150D5Samples0097Chunk01

theorem w150D5Samples0097_first {row : SampleRow 5} (h : row ∈ w150D5Samples0097) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0097.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0097, List.all_append, Bool.and_self,
      w150D5Samples0097Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0097_second {row : SampleRow 5} (h : row ∈ w150D5Samples0097) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0097.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0097, List.all_append, Bool.and_self,
      w150D5Samples0097Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0097_third {row : SampleRow 5} (h : row ∈ w150D5Samples0097) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0097.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0097, List.all_append, Bool.and_self,
      w150D5Samples0097Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0097_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0097) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0097.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0097, List.all_append, Bool.and_self,
      w150D5Samples0097Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0097_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0097) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0097.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0097, List.all_append, Bool.and_self,
      w150D5Samples0097Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0098Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8952, 10628, 11992, 12136, 21092], 18⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨5230738, 0⟩, ⟨14666682, 0⟩, ⟨19587160, 0⟩⟩⟩]

theorem w150D5Samples0098Chunk01_first : w150D5Samples0098Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0098Chunk01_second : w150D5Samples0098Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0098Chunk01_third : w150D5Samples0098Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0098Chunk01_fourth : w150D5Samples0098Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0098Chunk01_fifth : w150D5Samples0098Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0098 : List (SampleRow 5) :=
  w150D5Samples0098Chunk01

theorem w150D5Samples0098_first {row : SampleRow 5} (h : row ∈ w150D5Samples0098) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0098.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0098, List.all_append, Bool.and_self,
      w150D5Samples0098Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0098_second {row : SampleRow 5} (h : row ∈ w150D5Samples0098) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0098.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0098, List.all_append, Bool.and_self,
      w150D5Samples0098Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0098_third {row : SampleRow 5} (h : row ∈ w150D5Samples0098) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0098.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0098, List.all_append, Bool.and_self,
      w150D5Samples0098Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0098_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0098) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0098.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0098, List.all_append, Bool.and_self,
      w150D5Samples0098Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0098_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0098) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0098.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0098, List.all_append, Bool.and_self,
      w150D5Samples0098Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0099Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5512, 7560, 7960, 8088, 14080], 12⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2769198, 0⟩, ⟨150666682, 0⟩, ⟨185758312, 0⟩⟩⟩,
  ⟨⟨![6210, 7350, 7968, 8088, 13584], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨6461508, 0⟩, ⟨14, 0⟩, ⟨13471990, 0⟩⟩⟩]

theorem w150D5Samples0099Chunk01_first : w150D5Samples0099Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0099Chunk01_second : w150D5Samples0099Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0099Chunk01_third : w150D5Samples0099Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0099Chunk01_fourth : w150D5Samples0099Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0099Chunk01_fifth : w150D5Samples0099Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0099 : List (SampleRow 5) :=
  w150D5Samples0099Chunk01

theorem w150D5Samples0099_first {row : SampleRow 5} (h : row ∈ w150D5Samples0099) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0099.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0099, List.all_append, Bool.and_self,
      w150D5Samples0099Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0099_second {row : SampleRow 5} (h : row ∈ w150D5Samples0099) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0099.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0099, List.all_append, Bool.and_self,
      w150D5Samples0099Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0099_third {row : SampleRow 5} (h : row ∈ w150D5Samples0099) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0099.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0099, List.all_append, Bool.and_self,
      w150D5Samples0099Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0099_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0099) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0099.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0099, List.all_append, Bool.and_self,
      w150D5Samples0099Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0099_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0099) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0099.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0099, List.all_append, Bool.and_self,
      w150D5Samples0099Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0100Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8648, 10404, 11324, 11460, 19364], 17⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4615354, 0⟩, ⟨14, 0⟩, ⟨20857032, 0⟩⟩⟩,
  ⟨⟨![3688, 5260, 5300, 5392, 9160], 8⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2153814, 0⟩, ⟨136000014, 0⟩, ⟨187028184, 0⟩⟩⟩]

theorem w150D5Samples0100Chunk01_first : w150D5Samples0100Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0100Chunk01_second : w150D5Samples0100Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0100Chunk01_third : w150D5Samples0100Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0100Chunk01_fourth : w150D5Samples0100Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0100Chunk01_fifth : w150D5Samples0100Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0100 : List (SampleRow 5) :=
  w150D5Samples0100Chunk01

theorem w150D5Samples0100_first {row : SampleRow 5} (h : row ∈ w150D5Samples0100) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0100.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0100, List.all_append, Bool.and_self,
      w150D5Samples0100Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0100_second {row : SampleRow 5} (h : row ∈ w150D5Samples0100) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0100.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0100, List.all_append, Bool.and_self,
      w150D5Samples0100Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0100_third {row : SampleRow 5} (h : row ∈ w150D5Samples0100) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0100.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0100, List.all_append, Bool.and_self,
      w150D5Samples0100Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0100_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0100) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0100.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0100, List.all_append, Bool.and_self,
      w150D5Samples0100Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0100_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0100) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0100.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0100, List.all_append, Bool.and_self,
      w150D5Samples0100Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
