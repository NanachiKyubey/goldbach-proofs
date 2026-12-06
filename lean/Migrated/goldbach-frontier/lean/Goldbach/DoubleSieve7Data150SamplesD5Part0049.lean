import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0246Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10044, 12132, 12906, 13410, 16308], 18⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333366, 0⟩, ⟨21973494, 0⟩⟩⟩]

theorem w150D5Samples0246Chunk01_first : w150D5Samples0246Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0246Chunk01_second : w150D5Samples0246Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0246Chunk01_third : w150D5Samples0246Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0246Chunk01_fourth : w150D5Samples0246Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0246Chunk01_fifth : w150D5Samples0246Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0246 : List (SampleRow 5) :=
  w150D5Samples0246Chunk01

theorem w150D5Samples0246_first {row : SampleRow 5} (h : row ∈ w150D5Samples0246) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0246.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0246, List.all_append, Bool.and_self,
      w150D5Samples0246Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0246_second {row : SampleRow 5} (h : row ∈ w150D5Samples0246) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0246.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0246, List.all_append, Bool.and_self,
      w150D5Samples0246Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0246_third {row : SampleRow 5} (h : row ∈ w150D5Samples0246) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0246.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0246, List.all_append, Bool.and_self,
      w150D5Samples0246Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0246_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0246) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0246.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0246, List.all_append, Bool.and_self,
      w150D5Samples0246Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0246_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0246) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0246.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0246, List.all_append, Bool.and_self,
      w150D5Samples0246Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0247Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9318, 12128, 12674, 13358, 17322], 18⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333366, 0⟩, ⟨21973494, 0⟩⟩⟩,
  ⟨⟨![4876, 5384, 5412, 5420, 7708], 8⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615364, 0⟩, ⟨0, 130666634⟩, ⟨13473494, 0⟩⟩⟩]

theorem w150D5Samples0247Chunk01_first : w150D5Samples0247Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0247Chunk01_second : w150D5Samples0247Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0247Chunk01_third : w150D5Samples0247Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0247Chunk01_fourth : w150D5Samples0247Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0247Chunk01_fifth : w150D5Samples0247Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0247 : List (SampleRow 5) :=
  w150D5Samples0247Chunk01

theorem w150D5Samples0247_first {row : SampleRow 5} (h : row ∈ w150D5Samples0247) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0247.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0247, List.all_append, Bool.and_self,
      w150D5Samples0247Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0247_second {row : SampleRow 5} (h : row ∈ w150D5Samples0247) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0247.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0247, List.all_append, Bool.and_self,
      w150D5Samples0247Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0247_third {row : SampleRow 5} (h : row ∈ w150D5Samples0247) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0247.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0247, List.all_append, Bool.and_self,
      w150D5Samples0247Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0247_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0247) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0247.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0247, List.all_append, Bool.and_self,
      w150D5Samples0247Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0247_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0247) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0247.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0247, List.all_append, Bool.and_self,
      w150D5Samples0247Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0248Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4866, 6736, 6868, 7084, 10446], 10⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333366, 0⟩, ⟨21973494, 0⟩⟩⟩,
  ⟨⟨![4064, 5384, 5412, 5420, 8520], 8⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615364, 0⟩, ⟨0, 130666634⟩, ⟨13473494, 0⟩⟩⟩,
  ⟨⟨![2284, 3364, 3382, 3386, 5584], 5⟩, ⟨⟨133615358, 0⟩, ⟨124000000, 0⟩, ⟨138384594, 0⟩, ⟨0, 130666634⟩, ⟨13473496, 0⟩⟩⟩]

theorem w150D5Samples0248Chunk01_first : w150D5Samples0248Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0248Chunk01_second : w150D5Samples0248Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0248Chunk01_third : w150D5Samples0248Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0248Chunk01_fourth : w150D5Samples0248Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0248Chunk01_fifth : w150D5Samples0248Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0248 : List (SampleRow 5) :=
  w150D5Samples0248Chunk01

theorem w150D5Samples0248_first {row : SampleRow 5} (h : row ∈ w150D5Samples0248) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0248.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0248, List.all_append, Bool.and_self,
      w150D5Samples0248Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0248_second {row : SampleRow 5} (h : row ∈ w150D5Samples0248) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0248.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0248, List.all_append, Bool.and_self,
      w150D5Samples0248Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0248_third {row : SampleRow 5} (h : row ∈ w150D5Samples0248) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0248.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0248, List.all_append, Bool.and_self,
      w150D5Samples0248Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0248_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0248) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0248.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0248, List.all_append, Bool.and_self,
      w150D5Samples0248Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0248_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0248) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0248.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0248, List.all_append, Bool.and_self,
      w150D5Samples0248Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0249Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7148, 8088, 8368, 9670, 9926], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076954⟩, ⟨53333358, 0⟩, ⟨34525202, 0⟩⟩⟩,
  ⟨⟨![5122, 6736, 7200, 8190, 8752], 10⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨45333358, 0⟩, ⟨23031612, 0⟩⟩⟩]

theorem w150D5Samples0249Chunk01_first : w150D5Samples0249Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0249Chunk01_second : w150D5Samples0249Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0249Chunk01_third : w150D5Samples0249Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0249Chunk01_fourth : w150D5Samples0249Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0249Chunk01_fifth : w150D5Samples0249Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0249 : List (SampleRow 5) :=
  w150D5Samples0249Chunk01

theorem w150D5Samples0249_first {row : SampleRow 5} (h : row ∈ w150D5Samples0249) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0249.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0249, List.all_append, Bool.and_self,
      w150D5Samples0249Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0249_second {row : SampleRow 5} (h : row ∈ w150D5Samples0249) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0249.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0249, List.all_append, Bool.and_self,
      w150D5Samples0249Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0249_third {row : SampleRow 5} (h : row ∈ w150D5Samples0249) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0249.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0249, List.all_append, Bool.and_self,
      w150D5Samples0249Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0249_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0249) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0249.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0249, List.all_append, Bool.and_self,
      w150D5Samples0249Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0249_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0249) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0249.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0249, List.all_append, Bool.and_self,
      w150D5Samples0249Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0250Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4788, 6736, 7420, 8414, 8642], 10⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 34⟩, ⟨37333358, 0⟩, ⟨11538022, 0⟩⟩⟩,
  ⟨⟨![4430, 6072, 6410, 7400, 8088], 9⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨34666692, 0⟩, ⟨13634176, 0⟩⟩⟩,
  ⟨⟨![5880, 8088, 8520, 9840, 10872], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨10666692, 0⟩, ⟨13634176, 0⟩⟩⟩]

theorem w150D5Samples0250Chunk01_first : w150D5Samples0250Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0250Chunk01_second : w150D5Samples0250Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0250Chunk01_third : w150D5Samples0250Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0250Chunk01_fourth : w150D5Samples0250Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0250Chunk01_fifth : w150D5Samples0250Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0250 : List (SampleRow 5) :=
  w150D5Samples0250Chunk01

theorem w150D5Samples0250_first {row : SampleRow 5} (h : row ∈ w150D5Samples0250) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0250.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0250, List.all_append, Bool.and_self,
      w150D5Samples0250Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0250_second {row : SampleRow 5} (h : row ∈ w150D5Samples0250) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0250.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0250, List.all_append, Bool.and_self,
      w150D5Samples0250Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0250_third {row : SampleRow 5} (h : row ∈ w150D5Samples0250) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0250.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0250, List.all_append, Bool.and_self,
      w150D5Samples0250Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0250_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0250) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0250.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0250, List.all_append, Bool.and_self,
      w150D5Samples0250Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0250_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0250) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0250.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0250, List.all_append, Bool.and_self,
      w150D5Samples0250Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
