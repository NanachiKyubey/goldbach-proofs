import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0260Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7998, 8034, 8088, 8172, 10908], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615360, 0⟩, ⟨0, 136000008⟩, ⟨12917514, 0⟩⟩⟩,
  ⟨⟨![7950, 8010, 8088, 8160, 10992], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨130615360, 0⟩, ⟨0, 136000008⟩, ⟨12917514, 0⟩⟩⟩]

theorem w150D5Samples0260Chunk01_first : w150D5Samples0260Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0260Chunk01_second : w150D5Samples0260Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0260Chunk01_third : w150D5Samples0260Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0260Chunk01_fourth : w150D5Samples0260Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0260Chunk01_fifth : w150D5Samples0260Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0260 : List (SampleRow 5) :=
  w150D5Samples0260Chunk01

theorem w150D5Samples0260_first {row : SampleRow 5} (h : row ∈ w150D5Samples0260) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0260.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0260, List.all_append, Bool.and_self,
      w150D5Samples0260Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0260_second {row : SampleRow 5} (h : row ∈ w150D5Samples0260) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0260.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0260, List.all_append, Bool.and_self,
      w150D5Samples0260Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0260_third {row : SampleRow 5} (h : row ∈ w150D5Samples0260) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0260.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0260, List.all_append, Bool.and_self,
      w150D5Samples0260Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0260_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0260) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0260.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0260, List.all_append, Bool.and_self,
      w150D5Samples0260Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0260_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0260) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0260.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0260, List.all_append, Bool.and_self,
      w150D5Samples0260Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0261Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7968, 8016, 8088, 9498, 9630], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨101999962, 0⟩, ⟨0, 88000022⟩, ⟨28307684, 0⟩⟩⟩,
  ⟨⟨![5976, 6012, 6579, 6849, 6984], 9⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨24000004, 0⟩, ⟨50111546, 0⟩⟩⟩,
  ⟨⟨![5976, 6012, 6399, 6669, 7344], 9⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨39999996, 0⟩, ⟨45496158, 0⟩⟩⟩]

theorem w150D5Samples0261Chunk01_first : w150D5Samples0261Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0261Chunk01_second : w150D5Samples0261Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0261Chunk01_third : w150D5Samples0261Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0261Chunk01_fourth : w150D5Samples0261Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0261Chunk01_fifth : w150D5Samples0261Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0261 : List (SampleRow 5) :=
  w150D5Samples0261Chunk01

theorem w150D5Samples0261_first {row : SampleRow 5} (h : row ∈ w150D5Samples0261) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0261.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0261, List.all_append, Bool.and_self,
      w150D5Samples0261Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0261_second {row : SampleRow 5} (h : row ∈ w150D5Samples0261) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0261.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0261, List.all_append, Bool.and_self,
      w150D5Samples0261Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0261_third {row : SampleRow 5} (h : row ∈ w150D5Samples0261) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0261.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0261, List.all_append, Bool.and_self,
      w150D5Samples0261Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0261_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0261) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0261.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0261, List.all_append, Bool.and_self,
      w150D5Samples0261Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0261_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0261) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0261.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0261, List.all_append, Bool.and_self,
      w150D5Samples0261Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0262Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7968, 8016, 8232, 8892, 10092], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨37333330, 0⟩, ⟨34346158, 0⟩⟩⟩,
  ⟨⟨![7968, 8016, 8196, 8304, 10716], 12⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538490⟩, ⟨34666664, 0⟩, ⟨23196158, 0⟩⟩⟩]

theorem w150D5Samples0262Chunk01_first : w150D5Samples0262Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0262Chunk01_second : w150D5Samples0262Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0262Chunk01_third : w150D5Samples0262Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0262Chunk01_fourth : w150D5Samples0262Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0262Chunk01_fifth : w150D5Samples0262Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0262 : List (SampleRow 5) :=
  w150D5Samples0262Chunk01

theorem w150D5Samples0262_first {row : SampleRow 5} (h : row ∈ w150D5Samples0262) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0262.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0262, List.all_append, Bool.and_self,
      w150D5Samples0262Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0262_second {row : SampleRow 5} (h : row ∈ w150D5Samples0262) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0262.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0262, List.all_append, Bool.and_self,
      w150D5Samples0262Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0262_third {row : SampleRow 5} (h : row ∈ w150D5Samples0262) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0262.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0262, List.all_append, Bool.and_self,
      w150D5Samples0262Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0262_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0262) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0262.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0262, List.all_append, Bool.and_self,
      w150D5Samples0262Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0262_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0262) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0262.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0262, List.all_append, Bool.and_self,
      w150D5Samples0262Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0263Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5304, 5328, 5440, 5504, 7224], 8⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨0, 9538484⟩, ⟨10666664, 0⟩, ⟨30570518, 0⟩⟩⟩,
  ⟨⟨![5304, 5352, 5428, 5468, 7248], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 125333336⟩, ⟨18289108, 0⟩⟩⟩,
  ⟨⟨![5988, 6020, 6096, 6120, 8176], 9⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538440, 0⟩, ⟨0, 261333336⟩, ⟨6007698, 0⟩⟩⟩]

theorem w150D5Samples0263Chunk01_first : w150D5Samples0263Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0263Chunk01_second : w150D5Samples0263Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0263Chunk01_third : w150D5Samples0263Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0263Chunk01_fourth : w150D5Samples0263Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0263Chunk01_fifth : w150D5Samples0263Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0263Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5292, 5336, 5418, 5438, 7316], 8⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538440, 0⟩, ⟨0, 261333336⟩, ⟨6007698, 0⟩⟩⟩]

theorem w150D5Samples0263Chunk02_first : w150D5Samples0263Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0263Chunk02_second : w150D5Samples0263Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0263Chunk02_third : w150D5Samples0263Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0263Chunk02_fourth : w150D5Samples0263Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0263Chunk02_fifth : w150D5Samples0263Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0263 : List (SampleRow 5) :=
  w150D5Samples0263Chunk01 ++ w150D5Samples0263Chunk02

theorem w150D5Samples0263_first {row : SampleRow 5} (h : row ∈ w150D5Samples0263) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0263.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0263, List.all_append, Bool.and_self,
      w150D5Samples0263Chunk01_first, w150D5Samples0263Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0263_second {row : SampleRow 5} (h : row ∈ w150D5Samples0263) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0263.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0263, List.all_append, Bool.and_self,
      w150D5Samples0263Chunk01_second, w150D5Samples0263Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0263_third {row : SampleRow 5} (h : row ∈ w150D5Samples0263) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0263.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0263, List.all_append, Bool.and_self,
      w150D5Samples0263Chunk01_third, w150D5Samples0263Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0263_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0263) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0263.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0263, List.all_append, Bool.and_self,
      w150D5Samples0263Chunk01_fourth, w150D5Samples0263Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0263_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0263) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0263.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0263, List.all_append, Bool.and_self,
      w150D5Samples0263Chunk01_fifth, w150D5Samples0263Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0264Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5976, 6012, 6144, 7104, 7164], 9⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076954⟩, ⟨53333320, 0⟩, ⟨28307694, 0⟩⟩⟩,
  ⟨⟨![4680, 4712, 4720, 4728, 6360], 7⟩, ⟨⟨125846130, 0⟩, ⟨496000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 500000004⟩, ⟨21796122, 0⟩⟩⟩,
  ⟨⟨![4644, 4708, 4716, 4724, 6408], 7⟩, ⟨⟨125846130, 0⟩, ⟨496000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 500000004⟩, ⟨21796122, 0⟩⟩⟩]

theorem w150D5Samples0264Chunk01_first : w150D5Samples0264Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0264Chunk01_second : w150D5Samples0264Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0264Chunk01_third : w150D5Samples0264Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0264Chunk01_fourth : w150D5Samples0264Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0264Chunk01_fifth : w150D5Samples0264Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0264 : List (SampleRow 5) :=
  w150D5Samples0264Chunk01

theorem w150D5Samples0264_first {row : SampleRow 5} (h : row ∈ w150D5Samples0264) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0264.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0264, List.all_append, Bool.and_self,
      w150D5Samples0264Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0264_second {row : SampleRow 5} (h : row ∈ w150D5Samples0264) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0264.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0264, List.all_append, Bool.and_self,
      w150D5Samples0264Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0264_third {row : SampleRow 5} (h : row ∈ w150D5Samples0264) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0264.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0264, List.all_append, Bool.and_self,
      w150D5Samples0264Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0264_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0264) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0264.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0264, List.all_append, Bool.and_self,
      w150D5Samples0264Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0264_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0264) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0264.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0264, List.all_append, Bool.and_self,
      w150D5Samples0264Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
