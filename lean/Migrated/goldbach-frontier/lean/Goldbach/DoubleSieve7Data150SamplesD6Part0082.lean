import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0359Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6536, 6872, 7176, 7784, 9448, 12584], 14⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 77641126⟩, ⟨176000104, 0⟩, ⟨80802486, 0⟩⟩⟩]

theorem w150D6Samples0359Chunk01_first : w150D6Samples0359Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0359Chunk01_second : w150D6Samples0359Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0359Chunk01_third : w150D6Samples0359Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0359Chunk01_fourth : w150D6Samples0359Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0359Chunk01_fifth : w150D6Samples0359Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0359 : List (SampleRow 6) :=
  w150D6Samples0359Chunk01

theorem w150D6Samples0359_first {row : SampleRow 6} (h : row ∈ w150D6Samples0359) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0359.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0359, List.all_append, Bool.and_self,
      w150D6Samples0359Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0359_second {row : SampleRow 6} (h : row ∈ w150D6Samples0359) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0359.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0359, List.all_append, Bool.and_self,
      w150D6Samples0359Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0359_third {row : SampleRow 6} (h : row ∈ w150D6Samples0359) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0359.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0359, List.all_append, Bool.and_self,
      w150D6Samples0359Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0359_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0359) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0359.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0359, List.all_append, Bool.and_self,
      w150D6Samples0359Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0359_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0359) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0359.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0359, List.all_append, Bool.and_self,
      w150D6Samples0359Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0360Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7485, 7863, 8946, 9518, 10784, 13004], 16⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 92923178⟩, ⟨128666770, 0⟩, ⟨95641376, 0⟩⟩⟩]

theorem w150D6Samples0360Chunk01_first : w150D6Samples0360Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0360Chunk01_second : w150D6Samples0360Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0360Chunk01_third : w150D6Samples0360Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0360Chunk01_fourth : w150D6Samples0360Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0360Chunk01_fifth : w150D6Samples0360Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0360 : List (SampleRow 6) :=
  w150D6Samples0360Chunk01

theorem w150D6Samples0360_first {row : SampleRow 6} (h : row ∈ w150D6Samples0360) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0360.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0360, List.all_append, Bool.and_self,
      w150D6Samples0360Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0360_second {row : SampleRow 6} (h : row ∈ w150D6Samples0360) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0360.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0360, List.all_append, Bool.and_self,
      w150D6Samples0360Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0360_third {row : SampleRow 6} (h : row ∈ w150D6Samples0360) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0360.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0360, List.all_append, Bool.and_self,
      w150D6Samples0360Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0360_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0360) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0360.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0360, List.all_append, Bool.and_self,
      w150D6Samples0360Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0360_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0360) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0360.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0360, List.all_append, Bool.and_self,
      w150D6Samples0360Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0361Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7495, 7893, 8570, 9366, 10784, 13492], 16⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 88615486⟩, ⟨128666770, 0⟩, ⟨89884538, 0⟩⟩⟩]

theorem w150D6Samples0361Chunk01_first : w150D6Samples0361Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0361Chunk01_second : w150D6Samples0361Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0361Chunk01_third : w150D6Samples0361Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0361Chunk01_fourth : w150D6Samples0361Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0361Chunk01_fifth : w150D6Samples0361Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0361 : List (SampleRow 6) :=
  w150D6Samples0361Chunk01

theorem w150D6Samples0361_first {row : SampleRow 6} (h : row ∈ w150D6Samples0361) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0361.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0361, List.all_append, Bool.and_self,
      w150D6Samples0361Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0361_second {row : SampleRow 6} (h : row ∈ w150D6Samples0361) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0361.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0361, List.all_append, Bool.and_self,
      w150D6Samples0361Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0361_third {row : SampleRow 6} (h : row ∈ w150D6Samples0361) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0361.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0361, List.all_append, Bool.and_self,
      w150D6Samples0361Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0361_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0361) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0361.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0361, List.all_append, Bool.and_self,
      w150D6Samples0361Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0361_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0361) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0361.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0361, List.all_append, Bool.and_self,
      w150D6Samples0361Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0362Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8621, 9163, 9858, 10654, 12132, 14372], 18⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 82769332⟩, ⟨111333436, 0⟩, ⟨86290094, 0⟩⟩⟩]

theorem w150D6Samples0362Chunk01_first : w150D6Samples0362Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0362Chunk01_second : w150D6Samples0362Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0362Chunk01_third : w150D6Samples0362Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0362Chunk01_fourth : w150D6Samples0362Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0362Chunk01_fifth : w150D6Samples0362Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0362 : List (SampleRow 6) :=
  w150D6Samples0362Chunk01

theorem w150D6Samples0362_first {row : SampleRow 6} (h : row ∈ w150D6Samples0362) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0362.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0362, List.all_append, Bool.and_self,
      w150D6Samples0362Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0362_second {row : SampleRow 6} (h : row ∈ w150D6Samples0362) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0362.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0362, List.all_append, Bool.and_self,
      w150D6Samples0362Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0362_third {row : SampleRow 6} (h : row ∈ w150D6Samples0362) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0362.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0362, List.all_append, Bool.and_self,
      w150D6Samples0362Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0362_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0362) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0362.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0362, List.all_append, Bool.and_self,
      w150D6Samples0362Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0362_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0362) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0362.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0362, List.all_append, Bool.and_self,
      w150D6Samples0362Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0363Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11631, 12337, 12810, 14094, 16176, 19352], 24⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 78461640⟩, ⟨111333436, 0⟩, ⟨80533256, 0⟩⟩⟩]

theorem w150D6Samples0363Chunk01_first : w150D6Samples0363Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0363Chunk01_second : w150D6Samples0363Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0363Chunk01_third : w150D6Samples0363Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0363Chunk01_fourth : w150D6Samples0363Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0363Chunk01_fifth : w150D6Samples0363Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0363 : List (SampleRow 6) :=
  w150D6Samples0363Chunk01

theorem w150D6Samples0363_first {row : SampleRow 6} (h : row ∈ w150D6Samples0363) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0363.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0363, List.all_append, Bool.and_self,
      w150D6Samples0363Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0363_second {row : SampleRow 6} (h : row ∈ w150D6Samples0363) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0363.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0363, List.all_append, Bool.and_self,
      w150D6Samples0363Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0363_third {row : SampleRow 6} (h : row ∈ w150D6Samples0363) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0363.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0363, List.all_append, Bool.and_self,
      w150D6Samples0363Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0363_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0363) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0363.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0363, List.all_append, Bool.and_self,
      w150D6Samples0363Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0363_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0363) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0363.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0363, List.all_append, Bool.and_self,
      w150D6Samples0363Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0364Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7719, 8445, 9008, 9048, 10784, 12596], 16⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 72615486⟩, ⟨94000102, 0⟩, ⟨76938812, 0⟩⟩⟩]

theorem w150D6Samples0364Chunk01_first : w150D6Samples0364Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0364Chunk01_second : w150D6Samples0364Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0364Chunk01_third : w150D6Samples0364Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0364Chunk01_fourth : w150D6Samples0364Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0364Chunk01_fifth : w150D6Samples0364Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0364 : List (SampleRow 6) :=
  w150D6Samples0364Chunk01

theorem w150D6Samples0364_first {row : SampleRow 6} (h : row ∈ w150D6Samples0364) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0364.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0364, List.all_append, Bool.and_self,
      w150D6Samples0364Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0364_second {row : SampleRow 6} (h : row ∈ w150D6Samples0364) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0364.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0364, List.all_append, Bool.and_self,
      w150D6Samples0364Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0364_third {row : SampleRow 6} (h : row ∈ w150D6Samples0364) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0364.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0364, List.all_append, Bool.and_self,
      w150D6Samples0364Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0364_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0364) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0364.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0364, List.all_append, Bool.and_self,
      w150D6Samples0364Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0364_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0364) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0364.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0364, List.all_append, Bool.and_self,
      w150D6Samples0364Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
