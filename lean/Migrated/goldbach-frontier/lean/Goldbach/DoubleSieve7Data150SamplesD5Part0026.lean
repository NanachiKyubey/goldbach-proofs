import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0125Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4500, 4536, 5328, 6342, 8094], 8⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨9384586, 0⟩, ⟨12, 0⟩, ⟨9161742, 0⟩⟩⟩,
  ⟨⟨![3984, 4176, 5328, 7008, 8304], 8⟩, ⟨⟨10923050, 0⟩, ⟨0, 0⟩, ⟨0, 7076954⟩, ⟨23333346, 0⟩, ⟨26675206, 0⟩⟩⟩]

theorem w150D5Samples0125Chunk01_first : w150D5Samples0125Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0125Chunk01_second : w150D5Samples0125Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0125Chunk01_third : w150D5Samples0125Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0125Chunk01_fourth : w150D5Samples0125Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0125Chunk01_fifth : w150D5Samples0125Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0125 : List (SampleRow 5) :=
  w150D5Samples0125Chunk01

theorem w150D5Samples0125_first {row : SampleRow 5} (h : row ∈ w150D5Samples0125) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0125.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0125, List.all_append, Bool.and_self,
      w150D5Samples0125Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0125_second {row : SampleRow 5} (h : row ∈ w150D5Samples0125) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0125.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0125, List.all_append, Bool.and_self,
      w150D5Samples0125Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0125_third {row : SampleRow 5} (h : row ∈ w150D5Samples0125) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0125.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0125, List.all_append, Bool.and_self,
      w150D5Samples0125Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0125_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0125) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0125.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0125, List.all_append, Bool.and_self,
      w150D5Samples0125Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0125_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0125) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0125.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0125, List.all_append, Bool.and_self,
      w150D5Samples0125Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0126Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7692, 9138, 10644, 13332, 16794], 16⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨2461508, 0⟩, ⟨15333346, 0⟩, ⟨17624564, 0⟩⟩⟩]

theorem w150D5Samples0126Chunk01_first : w150D5Samples0126Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0126Chunk01_second : w150D5Samples0126Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0126Chunk01_third : w150D5Samples0126Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0126Chunk01_fourth : w150D5Samples0126Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0126Chunk01_fifth : w150D5Samples0126Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0126 : List (SampleRow 5) :=
  w150D5Samples0126Chunk01

theorem w150D5Samples0126_first {row : SampleRow 5} (h : row ∈ w150D5Samples0126) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0126.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0126, List.all_append, Bool.and_self,
      w150D5Samples0126Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0126_second {row : SampleRow 5} (h : row ∈ w150D5Samples0126) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0126.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0126, List.all_append, Bool.and_self,
      w150D5Samples0126Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0126_third {row : SampleRow 5} (h : row ∈ w150D5Samples0126) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0126.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0126, List.all_append, Bool.and_self,
      w150D5Samples0126Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0126_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0126) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0126.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0126, List.all_append, Bool.and_self,
      w150D5Samples0126Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0126_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0126) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0126.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0126, List.all_append, Bool.and_self,
      w150D5Samples0126Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0127Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7098, 7422, 9312, 11496, 15072], 14⟩, ⟨⟨1692282, 0⟩, ⟨0, 0⟩, ⟨11999970, 0⟩, ⟨7333346, 0⟩, ⟨8573922, 0⟩⟩⟩,
  ⟨⟨![6084, 7380, 7992, 9504, 12240], 12⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨2153816, 0⟩, ⟨8000012, 0⟩, ⟨18212384, 0⟩⟩⟩]

theorem w150D5Samples0127Chunk01_first : w150D5Samples0127Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0127Chunk01_second : w150D5Samples0127Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0127Chunk01_third : w150D5Samples0127Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0127Chunk01_fourth : w150D5Samples0127Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0127Chunk01_fifth : w150D5Samples0127Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0127 : List (SampleRow 5) :=
  w150D5Samples0127Chunk01

theorem w150D5Samples0127_first {row : SampleRow 5} (h : row ∈ w150D5Samples0127) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0127.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0127, List.all_append, Bool.and_self,
      w150D5Samples0127Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0127_second {row : SampleRow 5} (h : row ∈ w150D5Samples0127) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0127.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0127, List.all_append, Bool.and_self,
      w150D5Samples0127Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0127_third {row : SampleRow 5} (h : row ∈ w150D5Samples0127) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0127.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0127, List.all_append, Bool.and_self,
      w150D5Samples0127Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0127_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0127) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0127.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0127, List.all_append, Bool.and_self,
      w150D5Samples0127Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0127_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0127) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0127.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0127, List.all_append, Bool.and_self,
      w150D5Samples0127Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0128Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5562, 5670, 6660, 7896, 10212], 10⟩, ⟨⟨1692282, 0⟩, ⟨0, 0⟩, ⟨11692278, 0⟩, ⟨12, 0⟩, ⟨9161742, 0⟩⟩⟩,
  ⟨⟨![6162, 6630, 8652, 10776, 14580], 13⟩, ⟨⟨730742, 0⟩, ⟨0, 0⟩, ⟨11038430, 0⟩, ⟨7333346, 0⟩, ⟨8573922, 0⟩⟩⟩]

theorem w150D5Samples0128Chunk01_first : w150D5Samples0128Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0128Chunk01_second : w150D5Samples0128Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0128Chunk01_third : w150D5Samples0128Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0128Chunk01_fourth : w150D5Samples0128Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0128Chunk01_fifth : w150D5Samples0128Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0128 : List (SampleRow 5) :=
  w150D5Samples0128Chunk01

theorem w150D5Samples0128_first {row : SampleRow 5} (h : row ∈ w150D5Samples0128) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0128.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0128, List.all_append, Bool.and_self,
      w150D5Samples0128Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0128_second {row : SampleRow 5} (h : row ∈ w150D5Samples0128) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0128.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0128, List.all_append, Bool.and_self,
      w150D5Samples0128Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0128_third {row : SampleRow 5} (h : row ∈ w150D5Samples0128) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0128.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0128, List.all_append, Bool.and_self,
      w150D5Samples0128Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0128_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0128) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0128.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0128, List.all_append, Bool.and_self,
      w150D5Samples0128Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0128_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0128) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0128.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0128, List.all_append, Bool.and_self,
      w150D5Samples0128Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0129Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4263, 4581, 5976, 7392, 10188], 9⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨9076892, 0⟩, ⟨7333346, 0⟩, ⟨8573922, 0⟩⟩⟩,
  ⟨⟨![5610, 5886, 7992, 9708, 14004], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨2923046, 0⟩, ⟨7333346, 0⟩, ⟨21715802, 0⟩⟩⟩,
  ⟨⟨![3684, 3756, 5328, 6360, 9672], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨2923046, 0⟩, ⟨0, 666654⟩, ⟨21715802, 0⟩⟩⟩]

theorem w150D5Samples0129Chunk01_first : w150D5Samples0129Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0129Chunk01_second : w150D5Samples0129Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0129Chunk01_third : w150D5Samples0129Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0129Chunk01_fourth : w150D5Samples0129Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0129Chunk01_fifth : w150D5Samples0129Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0129 : List (SampleRow 5) :=
  w150D5Samples0129Chunk01

theorem w150D5Samples0129_first {row : SampleRow 5} (h : row ∈ w150D5Samples0129) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0129.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0129, List.all_append, Bool.and_self,
      w150D5Samples0129Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0129_second {row : SampleRow 5} (h : row ∈ w150D5Samples0129) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0129.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0129, List.all_append, Bool.and_self,
      w150D5Samples0129Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0129_third {row : SampleRow 5} (h : row ∈ w150D5Samples0129) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0129.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0129, List.all_append, Bool.and_self,
      w150D5Samples0129Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0129_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0129) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0129.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0129, List.all_append, Bool.and_self,
      w150D5Samples0129Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0129_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0129) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0129.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0129, List.all_append, Bool.and_self,
      w150D5Samples0129Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0130Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4050, 4854, 5352, 7260, 7284], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333346, 0⟩, ⟨17123924, 0⟩⟩⟩,
  ⟨⟨![4128, 4896, 5304, 7224, 7248], 8⟩, ⟨⟨15538442, 0⟩, ⟨0, 0⟩, ⟨0, 16923102⟩, ⟨12, 0⟩, ⟨44188668, 0⟩⟩⟩,
  ⟨⟨![4092, 4884, 5328, 7224, 7272], 8⟩, ⟨⟨10923058, 0⟩, ⟨0, 0⟩, ⟨0, 7384640⟩, ⟨12, 0⟩, ⟨30950206, 0⟩⟩⟩]

theorem w150D5Samples0130Chunk01_first : w150D5Samples0130Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0130Chunk01_second : w150D5Samples0130Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0130Chunk01_third : w150D5Samples0130Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0130Chunk01_fourth : w150D5Samples0130Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0130Chunk01_fifth : w150D5Samples0130Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0130Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4074, 4878, 5352, 7236, 7260], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2153822, 0⟩, ⟨12, 0⟩, ⟨17711744, 0⟩⟩⟩]

theorem w150D5Samples0130Chunk02_first : w150D5Samples0130Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0130Chunk02_second : w150D5Samples0130Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0130Chunk02_third : w150D5Samples0130Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0130Chunk02_fourth : w150D5Samples0130Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0130Chunk02_fifth : w150D5Samples0130Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0130 : List (SampleRow 5) :=
  w150D5Samples0130Chunk01 ++ w150D5Samples0130Chunk02

theorem w150D5Samples0130_first {row : SampleRow 5} (h : row ∈ w150D5Samples0130) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0130.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0130, List.all_append, Bool.and_self,
      w150D5Samples0130Chunk01_first, w150D5Samples0130Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0130_second {row : SampleRow 5} (h : row ∈ w150D5Samples0130) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0130.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0130, List.all_append, Bool.and_self,
      w150D5Samples0130Chunk01_second, w150D5Samples0130Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0130_third {row : SampleRow 5} (h : row ∈ w150D5Samples0130) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0130.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0130, List.all_append, Bool.and_self,
      w150D5Samples0130Chunk01_third, w150D5Samples0130Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0130_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0130) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0130.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0130, List.all_append, Bool.and_self,
      w150D5Samples0130Chunk01_fourth, w150D5Samples0130Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0130_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0130) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0130.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0130, List.all_append, Bool.and_self,
      w150D5Samples0130Chunk01_fifth, w150D5Samples0130Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
