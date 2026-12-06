import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0247Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7650, 8646, 9354, 9852, 10656, 11442], 16⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 86769320⟩, ⟨73555650, 0⟩, ⟨92912132, 0⟩⟩⟩]

theorem w150D6Samples0247Chunk01_first : w150D6Samples0247Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0247Chunk01_second : w150D6Samples0247Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0247Chunk01_third : w150D6Samples0247Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0247Chunk01_fourth : w150D6Samples0247Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0247Chunk01_fifth : w150D6Samples0247Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0247 : List (SampleRow 6) :=
  w150D6Samples0247Chunk01

theorem w150D6Samples0247_first {row : SampleRow 6} (h : row ∈ w150D6Samples0247) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0247.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0247, List.all_append, Bool.and_self,
      w150D6Samples0247Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0247_second {row : SampleRow 6} (h : row ∈ w150D6Samples0247) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0247.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0247, List.all_append, Bool.and_self,
      w150D6Samples0247Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0247_third {row : SampleRow 6} (h : row ∈ w150D6Samples0247) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0247.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0247, List.all_append, Bool.and_self,
      w150D6Samples0247Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0247_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0247) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0247.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0247, List.all_append, Bool.and_self,
      w150D6Samples0247Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0247_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0247) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0247.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0247, List.all_append, Bool.and_self,
      w150D6Samples0247Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0248Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10590, 11700, 12978, 13086, 14652, 16194], 22⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85923166⟩, ⟨67111206, 0⟩, ⟨89430722, 0⟩⟩⟩]

theorem w150D6Samples0248Chunk01_first : w150D6Samples0248Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0248Chunk01_second : w150D6Samples0248Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0248Chunk01_third : w150D6Samples0248Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0248Chunk01_fourth : w150D6Samples0248Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0248Chunk01_fifth : w150D6Samples0248Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0248 : List (SampleRow 6) :=
  w150D6Samples0248Chunk01

theorem w150D6Samples0248_first {row : SampleRow 6} (h : row ∈ w150D6Samples0248) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0248.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0248, List.all_append, Bool.and_self,
      w150D6Samples0248Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0248_second {row : SampleRow 6} (h : row ∈ w150D6Samples0248) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0248.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0248, List.all_append, Bool.and_self,
      w150D6Samples0248Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0248_third {row : SampleRow 6} (h : row ∈ w150D6Samples0248) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0248.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0248, List.all_append, Bool.and_self,
      w150D6Samples0248Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0248_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0248) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0248.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0248, List.all_append, Bool.and_self,
      w150D6Samples0248Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0248_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0248) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0248.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0248, List.all_append, Bool.and_self,
      w150D6Samples0248Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0249Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9918, 11172, 11262, 11334, 13320, 14994], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85077012⟩, ⟨60666762, 0⟩, ⟨85949312, 0⟩⟩⟩]

theorem w150D6Samples0249Chunk01_first : w150D6Samples0249Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0249Chunk01_second : w150D6Samples0249Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0249Chunk01_third : w150D6Samples0249Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0249Chunk01_fourth : w150D6Samples0249Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0249Chunk01_fifth : w150D6Samples0249Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0249 : List (SampleRow 6) :=
  w150D6Samples0249Chunk01

theorem w150D6Samples0249_first {row : SampleRow 6} (h : row ∈ w150D6Samples0249) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0249.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0249, List.all_append, Bool.and_self,
      w150D6Samples0249Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0249_second {row : SampleRow 6} (h : row ∈ w150D6Samples0249) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0249.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0249, List.all_append, Bool.and_self,
      w150D6Samples0249Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0249_third {row : SampleRow 6} (h : row ∈ w150D6Samples0249) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0249.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0249, List.all_append, Bool.and_self,
      w150D6Samples0249Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0249_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0249) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0249.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0249, List.all_append, Bool.and_self,
      w150D6Samples0249Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0249_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0249) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0249.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0249, List.all_append, Bool.and_self,
      w150D6Samples0249Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0250Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11522, 12206, 13142, 15478, 15984, 18068], 24⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 96923166⟩, ⟨85555650, 0⟩, ⟨103421746, 0⟩⟩⟩]

theorem w150D6Samples0250Chunk01_first : w150D6Samples0250Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0250Chunk01_second : w150D6Samples0250Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0250Chunk01_third : w150D6Samples0250Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0250Chunk01_fourth : w150D6Samples0250Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0250Chunk01_fifth : w150D6Samples0250Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0250 : List (SampleRow 6) :=
  w150D6Samples0250Chunk01

theorem w150D6Samples0250_first {row : SampleRow 6} (h : row ∈ w150D6Samples0250) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0250.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0250, List.all_append, Bool.and_self,
      w150D6Samples0250Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0250_second {row : SampleRow 6} (h : row ∈ w150D6Samples0250) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0250.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0250, List.all_append, Bool.and_self,
      w150D6Samples0250Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0250_third {row : SampleRow 6} (h : row ∈ w150D6Samples0250) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0250.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0250, List.all_append, Bool.and_self,
      w150D6Samples0250Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0250_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0250) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0250.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0250, List.all_append, Bool.and_self,
      w150D6Samples0250Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0250_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0250) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0250.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0250, List.all_append, Bool.and_self,
      w150D6Samples0250Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0251Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7894, 8110, 8542, 10394, 10656, 12004], 16⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 97769320⟩, ⟨92000094, 0⟩, ⟨106903156, 0⟩⟩⟩]

theorem w150D6Samples0251Chunk01_first : w150D6Samples0251Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0251Chunk01_second : w150D6Samples0251Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0251Chunk01_third : w150D6Samples0251Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0251Chunk01_fourth : w150D6Samples0251Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0251Chunk01_fifth : w150D6Samples0251Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0251 : List (SampleRow 6) :=
  w150D6Samples0251Chunk01

theorem w150D6Samples0251_first {row : SampleRow 6} (h : row ∈ w150D6Samples0251) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0251.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0251, List.all_append, Bool.and_self,
      w150D6Samples0251Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0251_second {row : SampleRow 6} (h : row ∈ w150D6Samples0251) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0251.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0251, List.all_append, Bool.and_self,
      w150D6Samples0251Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0251_third {row : SampleRow 6} (h : row ∈ w150D6Samples0251) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0251.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0251, List.all_append, Bool.and_self,
      w150D6Samples0251Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0251_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0251) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0251.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0251, List.all_append, Bool.and_self,
      w150D6Samples0251Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0251_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0251) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0251.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0251, List.all_append, Bool.and_self,
      w150D6Samples0251Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0252Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11676, 11820, 13476, 15252, 15984, 18192], 24⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 96077012⟩, ⟨79111206, 0⟩, ⟨99940336, 0⟩⟩⟩]

theorem w150D6Samples0252Chunk01_first : w150D6Samples0252Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0252Chunk01_second : w150D6Samples0252Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0252Chunk01_third : w150D6Samples0252Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0252Chunk01_fourth : w150D6Samples0252Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0252Chunk01_fifth : w150D6Samples0252Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0252 : List (SampleRow 6) :=
  w150D6Samples0252Chunk01

theorem w150D6Samples0252_first {row : SampleRow 6} (h : row ∈ w150D6Samples0252) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0252.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0252, List.all_append, Bool.and_self,
      w150D6Samples0252Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0252_second {row : SampleRow 6} (h : row ∈ w150D6Samples0252) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0252.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0252, List.all_append, Bool.and_self,
      w150D6Samples0252Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0252_third {row : SampleRow 6} (h : row ∈ w150D6Samples0252) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0252.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0252, List.all_append, Bool.and_self,
      w150D6Samples0252Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0252_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0252) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0252.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0252, List.all_append, Bool.and_self,
      w150D6Samples0252Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0252_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0252) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0252.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0252, List.all_append, Bool.and_self,
      w150D6Samples0252Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
