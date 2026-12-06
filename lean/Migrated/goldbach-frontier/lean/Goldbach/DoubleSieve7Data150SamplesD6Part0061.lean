import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0241Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8994, 9498, 9606, 10698, 11988, 14016], 18⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 92615474⟩, ⟨89333428, 0⟩, ⟨93552730, 0⟩⟩⟩]

theorem w150D6Samples0241Chunk01_first : w150D6Samples0241Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0241Chunk01_second : w150D6Samples0241Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0241Chunk01_third : w150D6Samples0241Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0241Chunk01_fourth : w150D6Samples0241Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0241Chunk01_fifth : w150D6Samples0241Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0241 : List (SampleRow 6) :=
  w150D6Samples0241Chunk01

theorem w150D6Samples0241_first {row : SampleRow 6} (h : row ∈ w150D6Samples0241) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0241.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0241, List.all_append, Bool.and_self,
      w150D6Samples0241Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0241_second {row : SampleRow 6} (h : row ∈ w150D6Samples0241) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0241.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0241, List.all_append, Bool.and_self,
      w150D6Samples0241Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0241_third {row : SampleRow 6} (h : row ∈ w150D6Samples0241) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0241.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0241, List.all_append, Bool.and_self,
      w150D6Samples0241Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0241_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0241) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0241.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0241, List.all_append, Bool.and_self,
      w150D6Samples0241Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0241_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0241) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0241.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0241, List.all_append, Bool.and_self,
      w150D6Samples0241Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0242Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4840, 5356, 5692, 6152, 6660, 7300], 10⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 84153936⟩, ⟨90222316, 0⟩, ⟨90005936, 0⟩⟩⟩]

theorem w150D6Samples0242Chunk01_first : w150D6Samples0242Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0242Chunk01_second : w150D6Samples0242Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0242Chunk01_third : w150D6Samples0242Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0242Chunk01_fourth : w150D6Samples0242Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0242Chunk01_fifth : w150D6Samples0242Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0242 : List (SampleRow 6) :=
  w150D6Samples0242Chunk01

theorem w150D6Samples0242_first {row : SampleRow 6} (h : row ∈ w150D6Samples0242) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0242.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0242, List.all_append, Bool.and_self,
      w150D6Samples0242Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0242_second {row : SampleRow 6} (h : row ∈ w150D6Samples0242) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0242.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0242, List.all_append, Bool.and_self,
      w150D6Samples0242Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0242_third {row : SampleRow 6} (h : row ∈ w150D6Samples0242) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0242.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0242, List.all_append, Bool.and_self,
      w150D6Samples0242Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0242_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0242) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0242.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0242, List.all_append, Bool.and_self,
      w150D6Samples0242Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0242_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0242) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0242.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0242, List.all_append, Bool.and_self,
      w150D6Samples0242Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0243Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9764, 10544, 11504, 11920, 13320, 14948], 20⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 83307782⟩, ⟨83777872, 0⟩, ⟨86524526, 0⟩⟩⟩]

theorem w150D6Samples0243Chunk01_first : w150D6Samples0243Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0243Chunk01_second : w150D6Samples0243Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0243Chunk01_third : w150D6Samples0243Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0243Chunk01_fourth : w150D6Samples0243Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0243Chunk01_fifth : w150D6Samples0243Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0243 : List (SampleRow 6) :=
  w150D6Samples0243Chunk01

theorem w150D6Samples0243_first {row : SampleRow 6} (h : row ∈ w150D6Samples0243) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0243.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0243, List.all_append, Bool.and_self,
      w150D6Samples0243Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0243_second {row : SampleRow 6} (h : row ∈ w150D6Samples0243) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0243.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0243, List.all_append, Bool.and_self,
      w150D6Samples0243Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0243_third {row : SampleRow 6} (h : row ∈ w150D6Samples0243) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0243.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0243, List.all_append, Bool.and_self,
      w150D6Samples0243Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0243_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0243) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0243.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0243, List.all_append, Bool.and_self,
      w150D6Samples0243Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0243_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0243) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0243.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0243, List.all_append, Bool.and_self,
      w150D6Samples0243Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0244Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11124, 11964, 12108, 12696, 14652, 16656], 22⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 82461628⟩, ⟨77333428, 0⟩, ⟨83043116, 0⟩⟩⟩]

theorem w150D6Samples0244Chunk01_first : w150D6Samples0244Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0244Chunk01_second : w150D6Samples0244Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0244Chunk01_third : w150D6Samples0244Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0244Chunk01_fourth : w150D6Samples0244Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0244Chunk01_fifth : w150D6Samples0244Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0244 : List (SampleRow 6) :=
  w150D6Samples0244Chunk01

theorem w150D6Samples0244_first {row : SampleRow 6} (h : row ∈ w150D6Samples0244) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0244.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0244, List.all_append, Bool.and_self,
      w150D6Samples0244Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0244_second {row : SampleRow 6} (h : row ∈ w150D6Samples0244) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0244.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0244, List.all_append, Bool.and_self,
      w150D6Samples0244Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0244_third {row : SampleRow 6} (h : row ∈ w150D6Samples0244) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0244.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0244, List.all_append, Bool.and_self,
      w150D6Samples0244Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0244_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0244) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0244.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0244, List.all_append, Bool.and_self,
      w150D6Samples0244Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0244_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0244) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0244.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0244, List.all_append, Bool.and_self,
      w150D6Samples0244Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0245Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6408, 7840, 8528, 8872, 9264, 9488], 14⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 231615474⟩, ⟨216000094, 0⟩, ⟨254910850, 0⟩⟩⟩]

theorem w150D6Samples0245Chunk01_first : w150D6Samples0245Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0245Chunk01_second : w150D6Samples0245Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0245Chunk01_third : w150D6Samples0245Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0245Chunk01_fourth : w150D6Samples0245Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0245Chunk01_fifth : w150D6Samples0245Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0245 : List (SampleRow 6) :=
  w150D6Samples0245Chunk01

theorem w150D6Samples0245_first {row : SampleRow 6} (h : row ∈ w150D6Samples0245) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0245.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0245, List.all_append, Bool.and_self,
      w150D6Samples0245Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0245_second {row : SampleRow 6} (h : row ∈ w150D6Samples0245) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0245.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0245, List.all_append, Bool.and_self,
      w150D6Samples0245Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0245_third {row : SampleRow 6} (h : row ∈ w150D6Samples0245) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0245.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0245, List.all_append, Bool.and_self,
      w150D6Samples0245Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0245_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0245) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0245.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0245, List.all_append, Bool.and_self,
      w150D6Samples0245Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0245_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0245) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0245.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0245, List.all_append, Bool.and_self,
      w150D6Samples0245Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0246Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10420, 12252, 13144, 13590, 14664, 15130], 22⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 87615474⟩, ⟨80000094, 0⟩, ⟨96393542, 0⟩⟩⟩]

theorem w150D6Samples0246Chunk01_first : w150D6Samples0246Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0246Chunk01_second : w150D6Samples0246Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0246Chunk01_third : w150D6Samples0246Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0246Chunk01_fourth : w150D6Samples0246Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0246Chunk01_fifth : w150D6Samples0246Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0246 : List (SampleRow 6) :=
  w150D6Samples0246Chunk01

theorem w150D6Samples0246_first {row : SampleRow 6} (h : row ∈ w150D6Samples0246) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0246.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0246, List.all_append, Bool.and_self,
      w150D6Samples0246Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0246_second {row : SampleRow 6} (h : row ∈ w150D6Samples0246) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0246.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0246, List.all_append, Bool.and_self,
      w150D6Samples0246Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0246_third {row : SampleRow 6} (h : row ∈ w150D6Samples0246) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0246.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0246, List.all_append, Bool.and_self,
      w150D6Samples0246Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0246_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0246) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0246.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0246, List.all_append, Bool.and_self,
      w150D6Samples0246Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0246_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0246) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0246.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0246, List.all_append, Bool.and_self,
      w150D6Samples0246Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
