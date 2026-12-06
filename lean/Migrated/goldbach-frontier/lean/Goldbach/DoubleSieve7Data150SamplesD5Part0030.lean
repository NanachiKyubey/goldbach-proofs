import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0151Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7116, 7652, 8088, 9914, 10430], 12⟩, ⟨⟨9230734, 0⟩, ⟨0, 0⟩, ⟨0, 21384654⟩, ⟨48000026, 0⟩, ⟨30615368, 0⟩⟩⟩,
  ⟨⟨![6705, 7515, 8096, 10100, 10784], 12⟩, ⟨⟨4615350, 0⟩, ⟨0, 0⟩, ⟨0, 11846192⟩, ⟨40000026, 0⟩, ⟨19987162, 0⟩⟩⟩]

theorem w150D5Samples0151Chunk01_first : w150D5Samples0151Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0151Chunk01_second : w150D5Samples0151Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0151Chunk01_third : w150D5Samples0151Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0151Chunk01_fourth : w150D5Samples0151Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0151Chunk01_fifth : w150D5Samples0151Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0151 : List (SampleRow 5) :=
  w150D5Samples0151Chunk01

theorem w150D5Samples0151_first {row : SampleRow 5} (h : row ∈ w150D5Samples0151) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0151.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0151, List.all_append, Bool.and_self,
      w150D5Samples0151Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0151_second {row : SampleRow 5} (h : row ∈ w150D5Samples0151) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0151.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0151, List.all_append, Bool.and_self,
      w150D5Samples0151Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0151_third {row : SampleRow 5} (h : row ∈ w150D5Samples0151) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0151.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0151, List.all_append, Bool.and_self,
      w150D5Samples0151Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0151_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0151) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0151.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0151, List.all_append, Bool.and_self,
      w150D5Samples0151Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0151_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0151) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0151.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0151, List.all_append, Bool.and_self,
      w150D5Samples0151Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0152Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4128, 4896, 5400, 7184, 7192], 8⟩, ⟨⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 2307730⟩, ⟨32000026, 0⟩, ⟨9358956, 0⟩⟩⟩,
  ⟨⟨![4054, 4866, 5400, 7192, 7288], 8⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨153816, 0⟩, ⟨23333360, 0⟩, ⟨16061946, 0⟩⟩⟩]

theorem w150D5Samples0152Chunk01_first : w150D5Samples0152Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0152Chunk01_second : w150D5Samples0152Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0152Chunk01_third : w150D5Samples0152Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0152Chunk01_fourth : w150D5Samples0152Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0152Chunk01_fifth : w150D5Samples0152Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0152 : List (SampleRow 5) :=
  w150D5Samples0152Chunk01

theorem w150D5Samples0152_first {row : SampleRow 5} (h : row ∈ w150D5Samples0152) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0152.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0152, List.all_append, Bool.and_self,
      w150D5Samples0152Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0152_second {row : SampleRow 5} (h : row ∈ w150D5Samples0152) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0152.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0152, List.all_append, Bool.and_self,
      w150D5Samples0152Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0152_third {row : SampleRow 5} (h : row ∈ w150D5Samples0152) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0152.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0152, List.all_append, Bool.and_self,
      w150D5Samples0152Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0152_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0152) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0152.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0152, List.all_append, Bool.and_self,
      w150D5Samples0152Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0152_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0152) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0152.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0152, List.all_append, Bool.and_self,
      w150D5Samples0152Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0153Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9912, 11224, 12136, 15224, 16304], 18⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846186⟩, ⟨16000026, 0⟩, ⟨19987162, 0⟩⟩⟩]

theorem w150D5Samples0153Chunk01_first : w150D5Samples0153Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0153Chunk01_second : w150D5Samples0153Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0153Chunk01_third : w150D5Samples0153Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0153Chunk01_fourth : w150D5Samples0153Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0153Chunk01_fifth : w150D5Samples0153Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0153 : List (SampleRow 5) :=
  w150D5Samples0153Chunk01

theorem w150D5Samples0153_first {row : SampleRow 5} (h : row ∈ w150D5Samples0153) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0153.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0153, List.all_append, Bool.and_self,
      w150D5Samples0153Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0153_second {row : SampleRow 5} (h : row ∈ w150D5Samples0153) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0153.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0153, List.all_append, Bool.and_self,
      w150D5Samples0153Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0153_third {row : SampleRow 5} (h : row ∈ w150D5Samples0153) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0153.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0153, List.all_append, Bool.and_self,
      w150D5Samples0153Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0153_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0153) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0153.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0153, List.all_append, Bool.and_self,
      w150D5Samples0153Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0153_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0153) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0153.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0153, List.all_append, Bool.and_self,
      w150D5Samples0153Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0154Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6144, 7328, 8088, 10736, 10904], 12⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 9692338⟩, ⟨16000026, 0⟩, ⟨27372204, 0⟩⟩⟩,
  ⟨⟨![4116, 4892, 5400, 7184, 7208], 8⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307724⟩, ⟨16000026, 0⟩, ⟨9358956, 0⟩⟩⟩]

theorem w150D5Samples0154Chunk01_first : w150D5Samples0154Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0154Chunk01_second : w150D5Samples0154Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0154Chunk01_third : w150D5Samples0154Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0154Chunk01_fourth : w150D5Samples0154Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0154Chunk01_fifth : w150D5Samples0154Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0154 : List (SampleRow 5) :=
  w150D5Samples0154Chunk01

theorem w150D5Samples0154_first {row : SampleRow 5} (h : row ∈ w150D5Samples0154) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0154.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0154, List.all_append, Bool.and_self,
      w150D5Samples0154Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0154_second {row : SampleRow 5} (h : row ∈ w150D5Samples0154) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0154.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0154, List.all_append, Bool.and_self,
      w150D5Samples0154Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0154_third {row : SampleRow 5} (h : row ∈ w150D5Samples0154) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0154.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0154, List.all_append, Bool.and_self,
      w150D5Samples0154Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0154_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0154) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0154.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0154, List.all_append, Bool.and_self,
      w150D5Samples0154Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0154_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0154) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0154.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0154, List.all_append, Bool.and_self,
      w150D5Samples0154Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0155Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6126, 7322, 8096, 10784, 10872], 12⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 153876⟩, ⟨16000026, 0⟩, ⟨16743998, 0⟩⟩⟩,
  ⟨⟨![5070, 5682, 6740, 8776, 9732], 10⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 9384646⟩, ⟨23333360, 0⟩, ⟨26690152, 0⟩⟩⟩]

theorem w150D5Samples0155Chunk01_first : w150D5Samples0155Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0155Chunk01_second : w150D5Samples0155Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0155Chunk01_third : w150D5Samples0155Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0155Chunk01_fourth : w150D5Samples0155Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0155Chunk01_fifth : w150D5Samples0155Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0155 : List (SampleRow 5) :=
  w150D5Samples0155Chunk01

theorem w150D5Samples0155_first {row : SampleRow 5} (h : row ∈ w150D5Samples0155) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0155.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0155, List.all_append, Bool.and_self,
      w150D5Samples0155Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0155_second {row : SampleRow 5} (h : row ∈ w150D5Samples0155) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0155.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0155, List.all_append, Bool.and_self,
      w150D5Samples0155Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0155_third {row : SampleRow 5} (h : row ∈ w150D5Samples0155) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0155.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0155, List.all_append, Bool.and_self,
      w150D5Samples0155Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0155_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0155) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0155.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0155, List.all_append, Bool.and_self,
      w150D5Samples0155Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0155_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0155) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0155.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0155, List.all_append, Bool.and_self,
      w150D5Samples0155Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0156Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5927, 6837, 8096, 10784, 11556], 12⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨153816, 0⟩, ⟨23333360, 0⟩, ⟨16061946, 0⟩⟩⟩,
  ⟨⟨![3852, 4872, 5392, 6776, 7908], 8⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨153816, 0⟩, ⟨15333360, 0⟩, ⟨17311946, 0⟩⟩⟩]

theorem w150D5Samples0156Chunk01_first : w150D5Samples0156Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0156Chunk01_second : w150D5Samples0156Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0156Chunk01_third : w150D5Samples0156Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0156Chunk01_fourth : w150D5Samples0156Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0156Chunk01_fifth : w150D5Samples0156Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0156 : List (SampleRow 5) :=
  w150D5Samples0156Chunk01

theorem w150D5Samples0156_first {row : SampleRow 5} (h : row ∈ w150D5Samples0156) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0156.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0156, List.all_append, Bool.and_self,
      w150D5Samples0156Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0156_second {row : SampleRow 5} (h : row ∈ w150D5Samples0156) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0156.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0156, List.all_append, Bool.and_self,
      w150D5Samples0156Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0156_third {row : SampleRow 5} (h : row ∈ w150D5Samples0156) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0156.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0156, List.all_append, Bool.and_self,
      w150D5Samples0156Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0156_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0156) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0156.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0156, List.all_append, Bool.and_self,
      w150D5Samples0156Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0156_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0156) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0156.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0156, List.all_append, Bool.and_self,
      w150D5Samples0156Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0157Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6684, 7256, 8088, 9850, 11322], 12⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846186⟩, ⟨16000026, 0⟩, ⟨19987162, 0⟩⟩⟩,
  ⟨⟨![6328, 7124, 8088, 10318, 11342], 12⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 9692338⟩, ⟨16000026, 0⟩, ⟨27372204, 0⟩⟩⟩]

theorem w150D5Samples0157Chunk01_first : w150D5Samples0157Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0157Chunk01_second : w150D5Samples0157Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0157Chunk01_third : w150D5Samples0157Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0157Chunk01_fourth : w150D5Samples0157Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0157Chunk01_fifth : w150D5Samples0157Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0157 : List (SampleRow 5) :=
  w150D5Samples0157Chunk01

theorem w150D5Samples0157_first {row : SampleRow 5} (h : row ∈ w150D5Samples0157) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0157.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0157, List.all_append, Bool.and_self,
      w150D5Samples0157Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0157_second {row : SampleRow 5} (h : row ∈ w150D5Samples0157) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0157.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0157, List.all_append, Bool.and_self,
      w150D5Samples0157Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0157_third {row : SampleRow 5} (h : row ∈ w150D5Samples0157) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0157.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0157, List.all_append, Bool.and_self,
      w150D5Samples0157Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0157_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0157) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0157.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0157, List.all_append, Bool.and_self,
      w150D5Samples0157Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0157_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0157) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0157.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0157, List.all_append, Bool.and_self,
      w150D5Samples0157Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
