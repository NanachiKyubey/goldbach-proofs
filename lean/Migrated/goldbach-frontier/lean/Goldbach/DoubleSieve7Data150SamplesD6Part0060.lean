import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0235Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7744, 8044, 9130, 9662, 10656, 12364], 16⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 90846244⟩, ⟨112444538, 0⟩, ⟨94127944, 0⟩⟩⟩]

theorem w150D6Samples0235Chunk01_first : w150D6Samples0235Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0235Chunk01_second : w150D6Samples0235Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0235Chunk01_third : w150D6Samples0235Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0235Chunk01_fourth : w150D6Samples0235Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0235Chunk01_fifth : w150D6Samples0235Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0235 : List (SampleRow 6) :=
  w150D6Samples0235Chunk01

theorem w150D6Samples0235_first {row : SampleRow 6} (h : row ∈ w150D6Samples0235) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0235.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0235, List.all_append, Bool.and_self,
      w150D6Samples0235Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0235_second {row : SampleRow 6} (h : row ∈ w150D6Samples0235) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0235.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0235, List.all_append, Bool.and_self,
      w150D6Samples0235Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0235_third {row : SampleRow 6} (h : row ∈ w150D6Samples0235) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0235.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0235, List.all_append, Bool.and_self,
      w150D6Samples0235Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0235_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0235) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0235.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0235, List.all_append, Bool.and_self,
      w150D6Samples0235Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0235_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0235) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0235.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0235, List.all_append, Bool.and_self,
      w150D6Samples0235Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0236Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8108, 8336, 8594, 9406, 10656, 12500], 16⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 90000090⟩, ⟨106000094, 0⟩, ⟨90646534, 0⟩⟩⟩]

theorem w150D6Samples0236Chunk01_first : w150D6Samples0236Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0236Chunk01_second : w150D6Samples0236Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0236Chunk01_third : w150D6Samples0236Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0236Chunk01_fourth : w150D6Samples0236Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0236Chunk01_fifth : w150D6Samples0236Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0236 : List (SampleRow 6) :=
  w150D6Samples0236Chunk01

theorem w150D6Samples0236_first {row : SampleRow 6} (h : row ∈ w150D6Samples0236) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0236.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0236, List.all_append, Bool.and_self,
      w150D6Samples0236Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0236_second {row : SampleRow 6} (h : row ∈ w150D6Samples0236) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0236.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0236, List.all_append, Bool.and_self,
      w150D6Samples0236Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0236_third {row : SampleRow 6} (h : row ∈ w150D6Samples0236) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0236.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0236, List.all_append, Bool.and_self,
      w150D6Samples0236Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0236_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0236) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0236.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0236, List.all_append, Bool.and_self,
      w150D6Samples0236Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0236_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0236) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0236.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0236, List.all_append, Bool.and_self,
      w150D6Samples0236Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0237Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8860, 9328, 10330, 10526, 11988, 13768], 18⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 80692398⟩, ⟨100444538, 0⟩, ⟨83618330, 0⟩⟩⟩]

theorem w150D6Samples0237Chunk01_first : w150D6Samples0237Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0237Chunk01_second : w150D6Samples0237Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0237Chunk01_third : w150D6Samples0237Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0237Chunk01_fourth : w150D6Samples0237Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0237Chunk01_fifth : w150D6Samples0237Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0237 : List (SampleRow 6) :=
  w150D6Samples0237Chunk01

theorem w150D6Samples0237_first {row : SampleRow 6} (h : row ∈ w150D6Samples0237) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0237.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0237, List.all_append, Bool.and_self,
      w150D6Samples0237Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0237_second {row : SampleRow 6} (h : row ∈ w150D6Samples0237) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0237.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0237, List.all_append, Bool.and_self,
      w150D6Samples0237Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0237_third {row : SampleRow 6} (h : row ∈ w150D6Samples0237) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0237.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0237, List.all_append, Bool.and_self,
      w150D6Samples0237Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0237_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0237) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0237.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0237, List.all_append, Bool.and_self,
      w150D6Samples0237Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0237_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0237) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0237.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0237, List.all_append, Bool.and_self,
      w150D6Samples0237Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0238Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12200, 12764, 13262, 13738, 15984, 18452], 24⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 79846244⟩, ⟨94000094, 0⟩, ⟨80136920, 0⟩⟩⟩]

theorem w150D6Samples0238Chunk01_first : w150D6Samples0238Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0238Chunk01_second : w150D6Samples0238Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0238Chunk01_third : w150D6Samples0238Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0238Chunk01_fourth : w150D6Samples0238Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0238Chunk01_fifth : w150D6Samples0238Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0238 : List (SampleRow 6) :=
  w150D6Samples0238Chunk01

theorem w150D6Samples0238_first {row : SampleRow 6} (h : row ∈ w150D6Samples0238) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0238.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0238, List.all_append, Bool.and_self,
      w150D6Samples0238Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0238_second {row : SampleRow 6} (h : row ∈ w150D6Samples0238) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0238.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0238, List.all_append, Bool.and_self,
      w150D6Samples0238Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0238_third {row : SampleRow 6} (h : row ∈ w150D6Samples0238) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0238.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0238, List.all_append, Bool.and_self,
      w150D6Samples0238Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0238_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0238) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0238.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0238, List.all_append, Bool.and_self,
      w150D6Samples0238Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0238_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0238) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0238.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0238, List.all_append, Bool.and_self,
      w150D6Samples0238Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0239Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6580, 7252, 7756, 8876, 9324, 10612], 14⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 94307782⟩, ⟨102222316, 0⟩, ⟨100515550, 0⟩⟩⟩]

theorem w150D6Samples0239Chunk01_first : w150D6Samples0239Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0239Chunk01_second : w150D6Samples0239Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0239Chunk01_third : w150D6Samples0239Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0239Chunk01_fourth : w150D6Samples0239Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0239Chunk01_fifth : w150D6Samples0239Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0239 : List (SampleRow 6) :=
  w150D6Samples0239Chunk01

theorem w150D6Samples0239_first {row : SampleRow 6} (h : row ∈ w150D6Samples0239) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0239.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0239, List.all_append, Bool.and_self,
      w150D6Samples0239Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0239_second {row : SampleRow 6} (h : row ∈ w150D6Samples0239) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0239.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0239, List.all_append, Bool.and_self,
      w150D6Samples0239Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0239_third {row : SampleRow 6} (h : row ∈ w150D6Samples0239) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0239.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0239, List.all_append, Bool.and_self,
      w150D6Samples0239Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0239_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0239) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0239.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0239, List.all_append, Bool.and_self,
      w150D6Samples0239Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0239_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0239) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0239.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0239, List.all_append, Bool.and_self,
      w150D6Samples0239Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0240Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10490, 11138, 12470, 13594, 14652, 16856], 22⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 93461628⟩, ⟨95777872, 0⟩, ⟨97034140, 0⟩⟩⟩]

theorem w150D6Samples0240Chunk01_first : w150D6Samples0240Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0240Chunk01_second : w150D6Samples0240Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0240Chunk01_third : w150D6Samples0240Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0240Chunk01_fourth : w150D6Samples0240Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0240Chunk01_fifth : w150D6Samples0240Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0240 : List (SampleRow 6) :=
  w150D6Samples0240Chunk01

theorem w150D6Samples0240_first {row : SampleRow 6} (h : row ∈ w150D6Samples0240) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0240.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0240, List.all_append, Bool.and_self,
      w150D6Samples0240Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0240_second {row : SampleRow 6} (h : row ∈ w150D6Samples0240) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0240.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0240, List.all_append, Bool.and_self,
      w150D6Samples0240Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0240_third {row : SampleRow 6} (h : row ∈ w150D6Samples0240) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0240.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0240, List.all_append, Bool.and_self,
      w150D6Samples0240Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0240_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0240) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0240.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0240, List.all_append, Bool.and_self,
      w150D6Samples0240Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0240_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0240) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0240.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0240, List.all_append, Bool.and_self,
      w150D6Samples0240Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
