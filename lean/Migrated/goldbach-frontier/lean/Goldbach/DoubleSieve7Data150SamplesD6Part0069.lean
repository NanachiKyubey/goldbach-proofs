import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0287Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4614, 5472, 5652, 5724, 6660, 7878], 10⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 77538562⟩, ⟨77333406, 0⟩, ⟨82433920, 0⟩⟩⟩]

theorem w150D6Samples0287Chunk01_first : w150D6Samples0287Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0287Chunk01_second : w150D6Samples0287Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0287Chunk01_third : w150D6Samples0287Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0287Chunk01_fourth : w150D6Samples0287Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0287Chunk01_fifth : w150D6Samples0287Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0287 : List (SampleRow 6) :=
  w150D6Samples0287Chunk01

theorem w150D6Samples0287_first {row : SampleRow 6} (h : row ∈ w150D6Samples0287) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0287.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0287, List.all_append, Bool.and_self,
      w150D6Samples0287Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0287_second {row : SampleRow 6} (h : row ∈ w150D6Samples0287) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0287.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0287, List.all_append, Bool.and_self,
      w150D6Samples0287Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0287_third {row : SampleRow 6} (h : row ∈ w150D6Samples0287) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0287.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0287, List.all_append, Bool.and_self,
      w150D6Samples0287Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0287_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0287) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0287.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0287, List.all_append, Bool.and_self,
      w150D6Samples0287Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0287_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0287) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0287.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0287, List.all_append, Bool.and_self,
      w150D6Samples0287Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0288Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6546, 7704, 7812, 7956, 9324, 11058], 14⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 73230870⟩, ⟨77333406, 0⟩, ⟨75490972, 0⟩⟩⟩]

theorem w150D6Samples0288Chunk01_first : w150D6Samples0288Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0288Chunk01_second : w150D6Samples0288Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0288Chunk01_third : w150D6Samples0288Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0288Chunk01_fourth : w150D6Samples0288Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0288Chunk01_fifth : w150D6Samples0288Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0288 : List (SampleRow 6) :=
  w150D6Samples0288Chunk01

theorem w150D6Samples0288_first {row : SampleRow 6} (h : row ∈ w150D6Samples0288) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0288.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0288, List.all_append, Bool.and_self,
      w150D6Samples0288Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0288_second {row : SampleRow 6} (h : row ∈ w150D6Samples0288) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0288.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0288, List.all_append, Bool.and_self,
      w150D6Samples0288Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0288_third {row : SampleRow 6} (h : row ∈ w150D6Samples0288) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0288.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0288, List.all_append, Bool.and_self,
      w150D6Samples0288Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0288_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0288) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0288.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0288, List.all_append, Bool.and_self,
      w150D6Samples0288Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0288_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0288) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0288.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0288, List.all_append, Bool.and_self,
      w150D6Samples0288Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0289Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4578, 5508, 5670, 5706, 6660, 7878], 10⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 82461638⟩, ⟨60666740, 0⟩, ⟨86226868, 0⟩⟩⟩]

theorem w150D6Samples0289Chunk01_first : w150D6Samples0289Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0289Chunk01_second : w150D6Samples0289Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0289Chunk01_third : w150D6Samples0289Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0289Chunk01_fourth : w150D6Samples0289Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0289Chunk01_fifth : w150D6Samples0289Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0289 : List (SampleRow 6) :=
  w150D6Samples0289Chunk01

theorem w150D6Samples0289_first {row : SampleRow 6} (h : row ∈ w150D6Samples0289) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0289.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0289, List.all_append, Bool.and_self,
      w150D6Samples0289Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0289_second {row : SampleRow 6} (h : row ∈ w150D6Samples0289) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0289.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0289, List.all_append, Bool.and_self,
      w150D6Samples0289Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0289_third {row : SampleRow 6} (h : row ∈ w150D6Samples0289) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0289.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0289, List.all_append, Bool.and_self,
      w150D6Samples0289Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0289_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0289) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0289.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0289, List.all_append, Bool.and_self,
      w150D6Samples0289Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0289_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0289) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0289.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0289, List.all_append, Bool.and_self,
      w150D6Samples0289Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0290Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6438, 7788, 7878, 7914, 9324, 11058], 14⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 78153946⟩, ⟨60666740, 0⟩, ⟨79283920, 0⟩⟩⟩]

theorem w150D6Samples0290Chunk01_first : w150D6Samples0290Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0290Chunk01_second : w150D6Samples0290Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0290Chunk01_third : w150D6Samples0290Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0290Chunk01_fourth : w150D6Samples0290Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0290Chunk01_fifth : w150D6Samples0290Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0290 : List (SampleRow 6) :=
  w150D6Samples0290Chunk01

theorem w150D6Samples0290_first {row : SampleRow 6} (h : row ∈ w150D6Samples0290) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0290.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0290, List.all_append, Bool.and_self,
      w150D6Samples0290Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0290_second {row : SampleRow 6} (h : row ∈ w150D6Samples0290) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0290.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0290, List.all_append, Bool.and_self,
      w150D6Samples0290Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0290_third {row : SampleRow 6} (h : row ∈ w150D6Samples0290) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0290.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0290, List.all_append, Bool.and_self,
      w150D6Samples0290Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0290_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0290) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0290.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0290, List.all_append, Bool.and_self,
      w150D6Samples0290Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0290_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0290) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0290.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0290, List.all_append, Bool.and_self,
      w150D6Samples0290Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0291Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7590, 7884, 8184, 10410, 10656, 12876], 16⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 96923176⟩, ⟨78000074, 0⟩, ⟨102193534, 0⟩⟩⟩]

theorem w150D6Samples0291Chunk01_first : w150D6Samples0291Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0291Chunk01_second : w150D6Samples0291Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0291Chunk01_third : w150D6Samples0291Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0291Chunk01_fourth : w150D6Samples0291Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0291Chunk01_fifth : w150D6Samples0291Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0291 : List (SampleRow 6) :=
  w150D6Samples0291Chunk01

theorem w150D6Samples0291_first {row : SampleRow 6} (h : row ∈ w150D6Samples0291) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0291.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0291, List.all_append, Bool.and_self,
      w150D6Samples0291Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0291_second {row : SampleRow 6} (h : row ∈ w150D6Samples0291) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0291.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0291, List.all_append, Bool.and_self,
      w150D6Samples0291Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0291_third {row : SampleRow 6} (h : row ∈ w150D6Samples0291) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0291.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0291, List.all_append, Bool.and_self,
      w150D6Samples0291Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0291_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0291) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0291.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0291, List.all_append, Bool.and_self,
      w150D6Samples0291Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0291_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0291) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0291.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0291, List.all_append, Bool.and_self,
      w150D6Samples0291Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0292Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4850, 4916, 5048, 6534, 6660, 7992], 10⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 101230868⟩, ⟨78000074, 0⟩, ⟨109136482, 0⟩⟩⟩]

theorem w150D6Samples0292Chunk01_first : w150D6Samples0292Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0292Chunk01_second : w150D6Samples0292Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0292Chunk01_third : w150D6Samples0292Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0292Chunk01_fourth : w150D6Samples0292Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0292Chunk01_fifth : w150D6Samples0292Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0292 : List (SampleRow 6) :=
  w150D6Samples0292Chunk01

theorem w150D6Samples0292_first {row : SampleRow 6} (h : row ∈ w150D6Samples0292) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0292.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0292, List.all_append, Bool.and_self,
      w150D6Samples0292Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0292_second {row : SampleRow 6} (h : row ∈ w150D6Samples0292) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0292.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0292, List.all_append, Bool.and_self,
      w150D6Samples0292Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0292_third {row : SampleRow 6} (h : row ∈ w150D6Samples0292) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0292.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0292, List.all_append, Bool.and_self,
      w150D6Samples0292Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0292_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0292) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0292.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0292, List.all_append, Bool.and_self,
      w150D6Samples0292Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0292_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0292) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0292.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0292, List.all_append, Bool.and_self,
      w150D6Samples0292Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
