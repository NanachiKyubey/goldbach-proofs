import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0275Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6658, 6886, 7366, 8098, 9300, 12092], 14⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 83692410⟩, ⟨145333406, 0⟩, ⟨85952512, 0⟩⟩⟩]

theorem w150D6Samples0275Chunk01_first : w150D6Samples0275Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0275Chunk01_second : w150D6Samples0275Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0275Chunk01_third : w150D6Samples0275Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0275Chunk01_fourth : w150D6Samples0275Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0275Chunk01_fifth : w150D6Samples0275Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0275 : List (SampleRow 6) :=
  w150D6Samples0275Chunk01

theorem w150D6Samples0275_first {row : SampleRow 6} (h : row ∈ w150D6Samples0275) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0275.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0275, List.all_append, Bool.and_self,
      w150D6Samples0275Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0275_second {row : SampleRow 6} (h : row ∈ w150D6Samples0275) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0275.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0275, List.all_append, Bool.and_self,
      w150D6Samples0275Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0275_third {row : SampleRow 6} (h : row ∈ w150D6Samples0275) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0275.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0275, List.all_append, Bool.and_self,
      w150D6Samples0275Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0275_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0275) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0275.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0275, List.all_append, Bool.and_self,
      w150D6Samples0275Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0275_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0275) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0275.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0275, List.all_append, Bool.and_self,
      w150D6Samples0275Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0276Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9374, 9686, 9842, 11182, 12636, 15680], 19⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 73538564⟩, ⟨128000072, 0⟩, ⟨76928794, 0⟩⟩⟩]

theorem w150D6Samples0276Chunk01_first : w150D6Samples0276Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0276Chunk01_second : w150D6Samples0276Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0276Chunk01_third : w150D6Samples0276Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0276Chunk01_fourth : w150D6Samples0276Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0276Chunk01_fifth : w150D6Samples0276Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0276 : List (SampleRow 6) :=
  w150D6Samples0276Chunk01

theorem w150D6Samples0276_first {row : SampleRow 6} (h : row ∈ w150D6Samples0276) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0276.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0276, List.all_append, Bool.and_self,
      w150D6Samples0276Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0276_second {row : SampleRow 6} (h : row ∈ w150D6Samples0276) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0276.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0276, List.all_append, Bool.and_self,
      w150D6Samples0276Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0276_third {row : SampleRow 6} (h : row ∈ w150D6Samples0276) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0276.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0276, List.all_append, Bool.and_self,
      w150D6Samples0276Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0276_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0276) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0276.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0276, List.all_append, Bool.and_self,
      w150D6Samples0276Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0276_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0276) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0276.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0276, List.all_append, Bool.and_self,
      w150D6Samples0276Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0277Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10166, 10634, 10868, 11116, 13320, 15896], 20⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 63384718⟩, ⟨110666738, 0⟩, ⟨67905076, 0⟩⟩⟩]

theorem w150D6Samples0277Chunk01_first : w150D6Samples0277Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0277Chunk01_second : w150D6Samples0277Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0277Chunk01_third : w150D6Samples0277Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0277Chunk01_fourth : w150D6Samples0277Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0277Chunk01_fifth : w150D6Samples0277Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0277 : List (SampleRow 6) :=
  w150D6Samples0277Chunk01

theorem w150D6Samples0277_first {row : SampleRow 6} (h : row ∈ w150D6Samples0277) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0277.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0277, List.all_append, Bool.and_self,
      w150D6Samples0277Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0277_second {row : SampleRow 6} (h : row ∈ w150D6Samples0277) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0277.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0277, List.all_append, Bool.and_self,
      w150D6Samples0277Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0277_third {row : SampleRow 6} (h : row ∈ w150D6Samples0277) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0277.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0277, List.all_append, Bool.and_self,
      w150D6Samples0277Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0277_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0277) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0277.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0277, List.all_append, Bool.and_self,
      w150D6Samples0277Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0277_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0277) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0277.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0277, List.all_append, Bool.and_self,
      w150D6Samples0277Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0278Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7473, 7827, 9042, 9582, 10656, 13020], 16⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 92923178⟩, ⟨128666740, 0⟩, ⟨96688408, 0⟩⟩⟩]

theorem w150D6Samples0278Chunk01_first : w150D6Samples0278Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0278Chunk01_second : w150D6Samples0278Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0278Chunk01_third : w150D6Samples0278Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0278Chunk01_fourth : w150D6Samples0278Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0278Chunk01_fifth : w150D6Samples0278Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0278 : List (SampleRow 6) :=
  w150D6Samples0278Chunk01

theorem w150D6Samples0278_first {row : SampleRow 6} (h : row ∈ w150D6Samples0278) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0278.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0278, List.all_append, Bool.and_self,
      w150D6Samples0278Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0278_second {row : SampleRow 6} (h : row ∈ w150D6Samples0278) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0278.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0278, List.all_append, Bool.and_self,
      w150D6Samples0278Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0278_third {row : SampleRow 6} (h : row ∈ w150D6Samples0278) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0278.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0278, List.all_append, Bool.and_self,
      w150D6Samples0278Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0278_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0278) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0278.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0278, List.all_append, Bool.and_self,
      w150D6Samples0278Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0278_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0278) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0278.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0278, List.all_append, Bool.and_self,
      w150D6Samples0278Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0279Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9327, 9741, 10680, 11808, 13296, 17148], 20⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 88615486⟩, ⟨128666740, 0⟩, ⟨89745460, 0⟩⟩⟩]

theorem w150D6Samples0279Chunk01_first : w150D6Samples0279Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0279Chunk01_second : w150D6Samples0279Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0279Chunk01_third : w150D6Samples0279Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0279Chunk01_fourth : w150D6Samples0279Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0279Chunk01_fifth : w150D6Samples0279Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0279 : List (SampleRow 6) :=
  w150D6Samples0279Chunk01

theorem w150D6Samples0279_first {row : SampleRow 6} (h : row ∈ w150D6Samples0279) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0279.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0279, List.all_append, Bool.and_self,
      w150D6Samples0279Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0279_second {row : SampleRow 6} (h : row ∈ w150D6Samples0279) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0279.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0279, List.all_append, Bool.and_self,
      w150D6Samples0279Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0279_third {row : SampleRow 6} (h : row ∈ w150D6Samples0279) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0279.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0279, List.all_append, Bool.and_self,
      w150D6Samples0279Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0279_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0279) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0279.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0279, List.all_append, Bool.and_self,
      w150D6Samples0279Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0279_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0279) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0279.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0279, List.all_append, Bool.and_self,
      w150D6Samples0279Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0280Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8625, 9111, 9954, 10734, 11988, 14388], 18⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 82769332⟩, ⟨111333406, 0⟩, ⟨87664690, 0⟩⟩⟩]

theorem w150D6Samples0280Chunk01_first : w150D6Samples0280Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0280Chunk01_second : w150D6Samples0280Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0280Chunk01_third : w150D6Samples0280Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0280Chunk01_fourth : w150D6Samples0280Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0280Chunk01_fifth : w150D6Samples0280Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0280 : List (SampleRow 6) :=
  w150D6Samples0280Chunk01

theorem w150D6Samples0280_first {row : SampleRow 6} (h : row ∈ w150D6Samples0280) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0280.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0280, List.all_append, Bool.and_self,
      w150D6Samples0280Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0280_second {row : SampleRow 6} (h : row ∈ w150D6Samples0280) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0280.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0280, List.all_append, Bool.and_self,
      w150D6Samples0280Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0280_third {row : SampleRow 6} (h : row ∈ w150D6Samples0280) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0280.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0280, List.all_append, Bool.and_self,
      w150D6Samples0280Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0280_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0280) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0280.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0280, List.all_append, Bool.and_self,
      w150D6Samples0280Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0280_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0280) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0280.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0280, List.all_append, Bool.and_self,
      w150D6Samples0280Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
