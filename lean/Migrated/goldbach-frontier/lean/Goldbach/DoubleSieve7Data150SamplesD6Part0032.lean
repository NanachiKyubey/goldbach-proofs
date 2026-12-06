import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0151Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7276, 7468, 7564, 7628, 7756, 12708], 14⟩, ⟨⟨0, 74461636⟩, ⟨0, 192000000⟩, ⟨22461442, 0⟩, ⟨166666770, 0⟩, ⟨41153780, 0⟩⟩⟩]

theorem w150D6Samples0151Chunk01_first : w150D6Samples0151Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0151Chunk01_second : w150D6Samples0151Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0151Chunk01_third : w150D6Samples0151Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0151Chunk01_fourth : w150D6Samples0151Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0151Chunk01_fifth : w150D6Samples0151Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0151Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4961, 5147, 5240, 5734, 5858, 9060], 10⟩, ⟨⟨0, 82769328⟩, ⟨0, 192000000⟩, ⟨5384520, 0⟩, ⟨162000106, 0⟩, ⟨55485830, 0⟩⟩⟩]

theorem w150D6Samples0151Chunk02_first : w150D6Samples0151Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0151Chunk02_second : w150D6Samples0151Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0151Chunk02_third : w150D6Samples0151Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0151Chunk02_fourth : w150D6Samples0151Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0151Chunk02_fifth : w150D6Samples0151Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0151 : List (SampleRow 6) :=
  w150D6Samples0151Chunk01 ++ w150D6Samples0151Chunk02

theorem w150D6Samples0151_first {row : SampleRow 6} (h : row ∈ w150D6Samples0151) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0151.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0151, List.all_append, Bool.and_self,
      w150D6Samples0151Chunk01_first, w150D6Samples0151Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0151_second {row : SampleRow 6} (h : row ∈ w150D6Samples0151) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0151.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0151, List.all_append, Bool.and_self,
      w150D6Samples0151Chunk01_second, w150D6Samples0151Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0151_third {row : SampleRow 6} (h : row ∈ w150D6Samples0151) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0151.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0151, List.all_append, Bool.and_self,
      w150D6Samples0151Chunk01_third, w150D6Samples0151Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0151_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0151) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0151.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0151, List.all_append, Bool.and_self,
      w150D6Samples0151Chunk01_fourth, w150D6Samples0151Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0151_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0151) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0151.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0151, List.all_append, Bool.and_self,
      w150D6Samples0151Chunk01_fifth, w150D6Samples0151Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0152Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6074, 6350, 6488, 6628, 6812, 10848], 12⟩, ⟨⟨0, 82307788⟩, ⟨0, 192000000⟩, ⟨15538366, 0⟩, ⟨152666772, 0⟩, ⟨45961472, 0⟩⟩⟩]

theorem w150D6Samples0152Chunk01_first : w150D6Samples0152Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0152Chunk01_second : w150D6Samples0152Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0152Chunk01_third : w150D6Samples0152Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0152Chunk01_fourth : w150D6Samples0152Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0152Chunk01_fifth : w150D6Samples0152Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0152 : List (SampleRow 6) :=
  w150D6Samples0152Chunk01

theorem w150D6Samples0152_first {row : SampleRow 6} (h : row ∈ w150D6Samples0152) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0152.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0152, List.all_append, Bool.and_self,
      w150D6Samples0152Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0152_second {row : SampleRow 6} (h : row ∈ w150D6Samples0152) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0152.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0152, List.all_append, Bool.and_self,
      w150D6Samples0152Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0152_third {row : SampleRow 6} (h : row ∈ w150D6Samples0152) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0152.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0152, List.all_append, Bool.and_self,
      w150D6Samples0152Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0152_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0152) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0152.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0152, List.all_append, Bool.and_self,
      w150D6Samples0152Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0152_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0152) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0152.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0152, List.all_append, Bool.and_self,
      w150D6Samples0152Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0153Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4830, 5010, 5340, 5700, 6060, 9060], 10⟩, ⟨⟨0, 91077020⟩, ⟨0, 192000000⟩, ⟨0, 11692402⟩, ⟨157333442, 0⟩, ⟨69817880, 0⟩⟩⟩]

theorem w150D6Samples0153Chunk01_first : w150D6Samples0153Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0153Chunk01_second : w150D6Samples0153Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0153Chunk01_third : w150D6Samples0153Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0153Chunk01_fourth : w150D6Samples0153Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0153Chunk01_fifth : w150D6Samples0153Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0153 : List (SampleRow 6) :=
  w150D6Samples0153Chunk01

theorem w150D6Samples0153_first {row : SampleRow 6} (h : row ∈ w150D6Samples0153) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0153.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0153, List.all_append, Bool.and_self,
      w150D6Samples0153Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0153_second {row : SampleRow 6} (h : row ∈ w150D6Samples0153) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0153.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0153, List.all_append, Bool.and_self,
      w150D6Samples0153Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0153_third {row : SampleRow 6} (h : row ∈ w150D6Samples0153) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0153.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0153, List.all_append, Bool.and_self,
      w150D6Samples0153Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0153_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0153) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0153.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0153, List.all_append, Bool.and_self,
      w150D6Samples0153Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0153_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0153) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0153.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0153, List.all_append, Bool.and_self,
      w150D6Samples0153Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0154Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5876, 6140, 6320, 6896, 7120, 10848], 12⟩, ⟨⟨0, 90615480⟩, ⟨0, 192000000⟩, ⟨0, 1538556⟩, ⟨148000108, 0⟩, ⟨60293522, 0⟩⟩⟩]

theorem w150D6Samples0154Chunk01_first : w150D6Samples0154Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0154Chunk01_second : w150D6Samples0154Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0154Chunk01_third : w150D6Samples0154Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0154Chunk01_fourth : w150D6Samples0154Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0154Chunk01_fifth : w150D6Samples0154Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0154 : List (SampleRow 6) :=
  w150D6Samples0154Chunk01

theorem w150D6Samples0154_first {row : SampleRow 6} (h : row ∈ w150D6Samples0154) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0154.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0154, List.all_append, Bool.and_self,
      w150D6Samples0154Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0154_second {row : SampleRow 6} (h : row ∈ w150D6Samples0154) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0154.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0154, List.all_append, Bool.and_self,
      w150D6Samples0154Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0154_third {row : SampleRow 6} (h : row ∈ w150D6Samples0154) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0154.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0154, List.all_append, Bool.and_self,
      w150D6Samples0154Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0154_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0154) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0154.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0154, List.all_append, Bool.and_self,
      w150D6Samples0154Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0154_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0154) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0154.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0154, List.all_append, Bool.and_self,
      w150D6Samples0154Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0155Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5993, 6347, 6560, 6596, 6868, 10836], 12⟩, ⟨⟨0, 90153940⟩, ⟨0, 192000000⟩, ⟨8615290, 0⟩, ⟨138666774, 0⟩, ⟨50769164, 0⟩⟩⟩]

theorem w150D6Samples0155Chunk01_first : w150D6Samples0155Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0155Chunk01_second : w150D6Samples0155Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0155Chunk01_third : w150D6Samples0155Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0155Chunk01_fourth : w150D6Samples0155Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0155Chunk01_fifth : w150D6Samples0155Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0155 : List (SampleRow 6) :=
  w150D6Samples0155Chunk01

theorem w150D6Samples0155_first {row : SampleRow 6} (h : row ∈ w150D6Samples0155) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0155.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0155, List.all_append, Bool.and_self,
      w150D6Samples0155Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0155_second {row : SampleRow 6} (h : row ∈ w150D6Samples0155) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0155.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0155, List.all_append, Bool.and_self,
      w150D6Samples0155Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0155_third {row : SampleRow 6} (h : row ∈ w150D6Samples0155) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0155.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0155, List.all_append, Bool.and_self,
      w150D6Samples0155Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0155_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0155) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0155.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0155, List.all_append, Bool.and_self,
      w150D6Samples0155Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0155_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0155) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0155.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0155, List.all_append, Bool.and_self,
      w150D6Samples0155Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
