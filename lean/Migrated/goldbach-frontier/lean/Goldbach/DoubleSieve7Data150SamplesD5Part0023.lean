import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0101Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6720, 7416, 9328, 9440, 17496], 14⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨5230738, 0⟩, ⟨6666682, 0⟩, ⟨19587160, 0⟩⟩⟩,
  ⟨⟨![5512, 6396, 7960, 8088, 15244], 12⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨2769198, 0⟩, ⟨142666682, 0⟩, ⟨185758312, 0⟩⟩⟩]

theorem w150D5Samples0101Chunk01_first : w150D5Samples0101Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0101Chunk01_second : w150D5Samples0101Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0101Chunk01_third : w150D5Samples0101Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0101Chunk01_fourth : w150D5Samples0101Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0101Chunk01_fifth : w150D5Samples0101Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0101 : List (SampleRow 5) :=
  w150D5Samples0101Chunk01

theorem w150D5Samples0101_first {row : SampleRow 5} (h : row ∈ w150D5Samples0101) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0101.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0101, List.all_append, Bool.and_self,
      w150D5Samples0101Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0101_second {row : SampleRow 5} (h : row ∈ w150D5Samples0101) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0101.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0101, List.all_append, Bool.and_self,
      w150D5Samples0101Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0101_third {row : SampleRow 5} (h : row ∈ w150D5Samples0101) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0101.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0101, List.all_append, Bool.and_self,
      w150D5Samples0101Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0101_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0101) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0101.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0101, List.all_append, Bool.and_self,
      w150D5Samples0101Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0101_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0101) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0101.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0101, List.all_append, Bool.and_self,
      w150D5Samples0101Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0102Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5496, 5524, 7948, 8088, 16144], 12⟩, ⟨⟨6769206, 0⟩, ⟨0, 0⟩, ⟨307658, 0⟩, ⟨278666682, 0⟩, ⟨351929464, 0⟩⟩⟩,
  ⟨⟨![3652, 3660, 5288, 5392, 10808], 8⟩, ⟨⟨0, 21846180⟩, ⟨0, 48000000⟩, ⟨0, 28307720⟩, ⟨286666682, 0⟩, ⟨351929464, 0⟩⟩⟩,
  ⟨⟨![5064, 5208, 5328, 6144, 7056], 8⟩, ⟨⟨9230734, 0⟩, ⟨0, 0⟩, ⟨0, 21384648⟩, ⟨32000020, 0⟩, ⟨38076916, 0⟩⟩⟩]

theorem w150D5Samples0102Chunk01_first : w150D5Samples0102Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0102Chunk01_second : w150D5Samples0102Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0102Chunk01_third : w150D5Samples0102Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0102Chunk01_fourth : w150D5Samples0102Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0102Chunk01_fifth : w150D5Samples0102Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0102 : List (SampleRow 5) :=
  w150D5Samples0102Chunk01

theorem w150D5Samples0102_first {row : SampleRow 5} (h : row ∈ w150D5Samples0102) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0102.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0102, List.all_append, Bool.and_self,
      w150D5Samples0102Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0102_second {row : SampleRow 5} (h : row ∈ w150D5Samples0102) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0102.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0102, List.all_append, Bool.and_self,
      w150D5Samples0102Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0102_third {row : SampleRow 5} (h : row ∈ w150D5Samples0102) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0102.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0102, List.all_append, Bool.and_self,
      w150D5Samples0102Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0102_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0102) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0102.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0102, List.all_append, Bool.and_self,
      w150D5Samples0102Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0102_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0102) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0102.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0102, List.all_append, Bool.and_self,
      w150D5Samples0102Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0103Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5607, 5829, 5976, 6852, 8136], 9⟩, ⟨⟨9230742, 0⟩, ⟨0, 0⟩, ⟨0, 21384642⟩, ⟨8000020, 0⟩, ⟨41764096, 0⟩⟩⟩,
  ⟨⟨![5571, 5817, 6012, 6828, 8172], 9⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846180⟩, ⟨5333354, 0⟩, ⟨26038454, 0⟩⟩⟩,
  ⟨⟨![4860, 5028, 5328, 6120, 7464], 8⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846180⟩, ⟨5333354, 0⟩, ⟨26038454, 0⟩⟩⟩]

theorem w150D5Samples0103Chunk01_first : w150D5Samples0103Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0103Chunk01_second : w150D5Samples0103Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0103Chunk01_third : w150D5Samples0103Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0103Chunk01_fourth : w150D5Samples0103Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0103Chunk01_fifth : w150D5Samples0103Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0103 : List (SampleRow 5) :=
  w150D5Samples0103Chunk01

theorem w150D5Samples0103_first {row : SampleRow 5} (h : row ∈ w150D5Samples0103) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0103.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0103, List.all_append, Bool.and_self,
      w150D5Samples0103Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0103_second {row : SampleRow 5} (h : row ∈ w150D5Samples0103) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0103.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0103, List.all_append, Bool.and_self,
      w150D5Samples0103Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0103_third {row : SampleRow 5} (h : row ∈ w150D5Samples0103) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0103.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0103, List.all_append, Bool.and_self,
      w150D5Samples0103Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0103_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0103) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0103.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0103, List.all_append, Bool.and_self,
      w150D5Samples0103Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0103_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0103) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0103.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0103, List.all_append, Bool.and_self,
      w150D5Samples0103Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0104Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6804, 7584, 7992, 9096, 11724], 12⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨2666688, 0⟩, ⟨15501916, 0⟩⟩⟩]

theorem w150D5Samples0104Chunk01_first : w150D5Samples0104Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0104Chunk01_second : w150D5Samples0104Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0104Chunk01_third : w150D5Samples0104Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0104Chunk01_fourth : w150D5Samples0104Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0104Chunk01_fifth : w150D5Samples0104Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0104 : List (SampleRow 5) :=
  w150D5Samples0104Chunk01

theorem w150D5Samples0104_first {row : SampleRow 5} (h : row ∈ w150D5Samples0104) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0104.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0104, List.all_append, Bool.and_self,
      w150D5Samples0104Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0104_second {row : SampleRow 5} (h : row ∈ w150D5Samples0104) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0104.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0104, List.all_append, Bool.and_self,
      w150D5Samples0104Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0104_third {row : SampleRow 5} (h : row ∈ w150D5Samples0104) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0104.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0104, List.all_append, Bool.and_self,
      w150D5Samples0104Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0104_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0104) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0104.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0104, List.all_append, Bool.and_self,
      w150D5Samples0104Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0104_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0104) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0104.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0104, List.all_append, Bool.and_self,
      w150D5Samples0104Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0105Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9570, 9962, 10656, 11580, 15832], 16⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨7230744, 0⟩, ⟨22, 0⟩, ⟨4965378, 0⟩⟩⟩,
  ⟨⟨![3816, 4944, 5328, 6120, 8592], 8⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 2153870⟩, ⟨10000022, 0⟩, ⟨21999780, 0⟩⟩⟩]

theorem w150D5Samples0105Chunk01_first : w150D5Samples0105Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0105Chunk01_second : w150D5Samples0105Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0105Chunk01_third : w150D5Samples0105Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0105Chunk01_fourth : w150D5Samples0105Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0105Chunk01_fifth : w150D5Samples0105Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0105 : List (SampleRow 5) :=
  w150D5Samples0105Chunk01

theorem w150D5Samples0105_first {row : SampleRow 5} (h : row ∈ w150D5Samples0105) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0105.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0105, List.all_append, Bool.and_self,
      w150D5Samples0105Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0105_second {row : SampleRow 5} (h : row ∈ w150D5Samples0105) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0105.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0105, List.all_append, Bool.and_self,
      w150D5Samples0105Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0105_third {row : SampleRow 5} (h : row ∈ w150D5Samples0105) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0105.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0105, List.all_append, Bool.and_self,
      w150D5Samples0105Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0105_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0105) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0105.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0105, List.all_append, Bool.and_self,
      w150D5Samples0105Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0105_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0105) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0105.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0105, List.all_append, Bool.and_self,
      w150D5Samples0105Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0106Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6168, 6888, 7992, 9096, 13056], 12⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨7384592, 0⟩, ⟨7333356, 0⟩, ⟨11463242, 0⟩⟩⟩,
  ⟨⟨![4128, 5112, 5328, 5952, 8280], 8⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨2666688, 0⟩, ⟨15501916, 0⟩⟩⟩]

theorem w150D5Samples0106Chunk01_first : w150D5Samples0106Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0106Chunk01_second : w150D5Samples0106Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0106Chunk01_third : w150D5Samples0106Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0106Chunk01_fourth : w150D5Samples0106Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0106Chunk01_fifth : w150D5Samples0106Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0106 : List (SampleRow 5) :=
  w150D5Samples0106Chunk01

theorem w150D5Samples0106_first {row : SampleRow 5} (h : row ∈ w150D5Samples0106) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0106.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0106, List.all_append, Bool.and_self,
      w150D5Samples0106Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0106_second {row : SampleRow 5} (h : row ∈ w150D5Samples0106) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0106.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0106, List.all_append, Bool.and_self,
      w150D5Samples0106Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0106_third {row : SampleRow 5} (h : row ∈ w150D5Samples0106) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0106.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0106, List.all_append, Bool.and_self,
      w150D5Samples0106Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0106_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0106) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0106.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0106, List.all_append, Bool.and_self,
      w150D5Samples0106Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0106_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0106) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0106.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0106, List.all_append, Bool.and_self,
      w150D5Samples0106Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0107Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5916, 7584, 7992, 9096, 12612], 12⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 153870⟩, ⟨2666688, 0⟩, ⟨21700848, 0⟩⟩⟩]

theorem w150D5Samples0107Chunk01_first : w150D5Samples0107Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0107Chunk01_second : w150D5Samples0107Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0107Chunk01_third : w150D5Samples0107Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0107Chunk01_fourth : w150D5Samples0107Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0107Chunk01_fifth : w150D5Samples0107Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0107 : List (SampleRow 5) :=
  w150D5Samples0107Chunk01

theorem w150D5Samples0107_first {row : SampleRow 5} (h : row ∈ w150D5Samples0107) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0107.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0107, List.all_append, Bool.and_self,
      w150D5Samples0107Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0107_second {row : SampleRow 5} (h : row ∈ w150D5Samples0107) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0107.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0107, List.all_append, Bool.and_self,
      w150D5Samples0107Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0107_third {row : SampleRow 5} (h : row ∈ w150D5Samples0107) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0107.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0107, List.all_append, Bool.and_self,
      w150D5Samples0107Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0107_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0107) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0107.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0107, List.all_append, Bool.and_self,
      w150D5Samples0107Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0107_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0107) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0107.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0107, List.all_append, Bool.and_self,
      w150D5Samples0107Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
