import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0133Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4706, 4874, 5753, 6011, 6538, 8118], 10⟩, ⟨⟨0, 157077030⟩, ⟨0, 240000000⟩, ⟨0, 79846258⟩, ⟨128666782, 0⟩, ⟨90767452, 0⟩⟩⟩]

theorem w150D6Samples0133Chunk01_first : w150D6Samples0133Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0133Chunk01_second : w150D6Samples0133Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0133Chunk01_third : w150D6Samples0133Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0133Chunk01_fourth : w150D6Samples0133Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0133Chunk01_fifth : w150D6Samples0133Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0133 : List (SampleRow 6) :=
  w150D6Samples0133Chunk01

theorem w150D6Samples0133_first {row : SampleRow 6} (h : row ∈ w150D6Samples0133) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0133.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0133, List.all_append, Bool.and_self,
      w150D6Samples0133Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0133_second {row : SampleRow 6} (h : row ∈ w150D6Samples0133) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0133.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0133, List.all_append, Bool.and_self,
      w150D6Samples0133Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0133_third {row : SampleRow 6} (h : row ∈ w150D6Samples0133) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0133.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0133, List.all_append, Bool.and_self,
      w150D6Samples0133Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0133_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0133) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0133.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0133, List.all_append, Bool.and_self,
      w150D6Samples0133Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0133_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0133) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0133.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0133, List.all_append, Bool.and_self,
      w150D6Samples0133Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0134Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7515, 7731, 8574, 9462, 10449, 13869], 16⟩, ⟨⟨0, 157077030⟩, ⟨0, 240000000⟩, ⟨0, 74923182⟩, ⟨131333448, 0⟩, ⟨84240956, 0⟩⟩⟩]

theorem w150D6Samples0134Chunk01_first : w150D6Samples0134Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0134Chunk01_second : w150D6Samples0134Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0134Chunk01_third : w150D6Samples0134Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0134Chunk01_fourth : w150D6Samples0134Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0134Chunk01_fifth : w150D6Samples0134Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0134 : List (SampleRow 6) :=
  w150D6Samples0134Chunk01

theorem w150D6Samples0134_first {row : SampleRow 6} (h : row ∈ w150D6Samples0134) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0134.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0134, List.all_append, Bool.and_self,
      w150D6Samples0134Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0134_second {row : SampleRow 6} (h : row ∈ w150D6Samples0134) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0134.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0134, List.all_append, Bool.and_self,
      w150D6Samples0134Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0134_third {row : SampleRow 6} (h : row ∈ w150D6Samples0134) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0134.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0134, List.all_append, Bool.and_self,
      w150D6Samples0134Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0134_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0134) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0134.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0134, List.all_append, Bool.and_self,
      w150D6Samples0134Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0134_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0134) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0134.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0134, List.all_append, Bool.and_self,
      w150D6Samples0134Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0135Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6791, 7013, 7919, 8438, 9067, 11172], 14⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 69692412⟩, ⟨111333448, 0⟩, ⟨81243094, 0⟩⟩⟩]

theorem w150D6Samples0135Chunk01_first : w150D6Samples0135Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0135Chunk01_second : w150D6Samples0135Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0135Chunk01_third : w150D6Samples0135Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0135Chunk01_fourth : w150D6Samples0135Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0135Chunk01_fifth : w150D6Samples0135Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0135 : List (SampleRow 6) :=
  w150D6Samples0135Chunk01

theorem w150D6Samples0135_first {row : SampleRow 6} (h : row ∈ w150D6Samples0135) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0135.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0135, List.all_append, Bool.and_self,
      w150D6Samples0135Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0135_second {row : SampleRow 6} (h : row ∈ w150D6Samples0135) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0135.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0135, List.all_append, Bool.and_self,
      w150D6Samples0135Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0135_third {row : SampleRow 6} (h : row ∈ w150D6Samples0135) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0135.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0135, List.all_append, Bool.and_self,
      w150D6Samples0135Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0135_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0135) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0135.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0135, List.all_append, Bool.and_self,
      w150D6Samples0135Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0135_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0135) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0135.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0135, List.all_append, Bool.and_self,
      w150D6Samples0135Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0136Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11239, 11527, 12106, 13898, 14919, 19111], 23⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 64769336⟩, ⟨114000114, 0⟩, ⟨74716598, 0⟩⟩⟩]

theorem w150D6Samples0136Chunk01_first : w150D6Samples0136Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0136Chunk01_second : w150D6Samples0136Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0136Chunk01_third : w150D6Samples0136Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0136Chunk01_fourth : w150D6Samples0136Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0136Chunk01_fifth : w150D6Samples0136Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0136 : List (SampleRow 6) :=
  w150D6Samples0136Chunk01

theorem w150D6Samples0136_first {row : SampleRow 6} (h : row ∈ w150D6Samples0136) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0136.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0136, List.all_append, Bool.and_self,
      w150D6Samples0136Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0136_second {row : SampleRow 6} (h : row ∈ w150D6Samples0136) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0136.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0136, List.all_append, Bool.and_self,
      w150D6Samples0136Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0136_third {row : SampleRow 6} (h : row ∈ w150D6Samples0136) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0136.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0136, List.all_append, Bool.and_self,
      w150D6Samples0136Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0136_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0136) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0136.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0136, List.all_append, Bool.and_self,
      w150D6Samples0136Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0136_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0136) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0136.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0136, List.all_append, Bool.and_self,
      w150D6Samples0136Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0137Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8348, 8702, 9821, 10031, 10870, 13428], 17⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 59538566⟩, ⟨94000114, 0⟩, ⟨71718736, 0⟩⟩⟩]

theorem w150D6Samples0137Chunk01_first : w150D6Samples0137Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0137Chunk01_second : w150D6Samples0137Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0137Chunk01_third : w150D6Samples0137Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0137Chunk01_fourth : w150D6Samples0137Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0137Chunk01_fifth : w150D6Samples0137Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0137 : List (SampleRow 6) :=
  w150D6Samples0137Chunk01

theorem w150D6Samples0137_first {row : SampleRow 6} (h : row ∈ w150D6Samples0137) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0137.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0137, List.all_append, Bool.and_self,
      w150D6Samples0137Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0137_second {row : SampleRow 6} (h : row ∈ w150D6Samples0137) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0137.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0137, List.all_append, Bool.and_self,
      w150D6Samples0137Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0137_third {row : SampleRow 6} (h : row ∈ w150D6Samples0137) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0137.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0137, List.all_append, Bool.and_self,
      w150D6Samples0137Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0137_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0137) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0137.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0137, List.all_append, Bool.and_self,
      w150D6Samples0137Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0137_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0137) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0137.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0137, List.all_append, Bool.and_self,
      w150D6Samples0137Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0138Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12610, 13096, 14071, 14474, 15828, 19921], 25⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 54615490⟩, ⟨96666780, 0⟩, ⟨65192240, 0⟩⟩⟩]

theorem w150D6Samples0138Chunk01_first : w150D6Samples0138Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0138Chunk01_second : w150D6Samples0138Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0138Chunk01_third : w150D6Samples0138Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0138Chunk01_fourth : w150D6Samples0138Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0138Chunk01_fifth : w150D6Samples0138Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0138 : List (SampleRow 6) :=
  w150D6Samples0138Chunk01

theorem w150D6Samples0138_first {row : SampleRow 6} (h : row ∈ w150D6Samples0138) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0138.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0138, List.all_append, Bool.and_self,
      w150D6Samples0138Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0138_second {row : SampleRow 6} (h : row ∈ w150D6Samples0138) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0138.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0138, List.all_append, Bool.and_self,
      w150D6Samples0138Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0138_third {row : SampleRow 6} (h : row ∈ w150D6Samples0138) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0138.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0138, List.all_append, Bool.and_self,
      w150D6Samples0138Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0138_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0138) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0138.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0138, List.all_append, Bool.and_self,
      w150D6Samples0138Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0138_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0138) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0138.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0138, List.all_append, Bool.and_self,
      w150D6Samples0138Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
