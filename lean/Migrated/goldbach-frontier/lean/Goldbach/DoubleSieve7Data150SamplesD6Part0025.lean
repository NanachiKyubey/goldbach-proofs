import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0116Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4622, 4889, 5822, 6080, 6439, 8148], 10⟩, ⟨⟨0, 149230878⟩, ⟨0, 240000000⟩, ⟨0, 72923182⟩, ⟨142666780, 0⟩, ⟨85959760, 0⟩⟩⟩]

theorem w150D6Samples0116Chunk01_first : w150D6Samples0116Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0116Chunk01_second : w150D6Samples0116Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0116Chunk01_third : w150D6Samples0116Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0116Chunk01_fourth : w150D6Samples0116Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0116Chunk01_fifth : w150D6Samples0116Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0116 : List (SampleRow 6) :=
  w150D6Samples0116Chunk01

theorem w150D6Samples0116_first {row : SampleRow 6} (h : row ∈ w150D6Samples0116) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0116.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0116, List.all_append, Bool.and_self,
      w150D6Samples0116Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0116_second {row : SampleRow 6} (h : row ∈ w150D6Samples0116) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0116.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0116, List.all_append, Bool.and_self,
      w150D6Samples0116Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0116_third {row : SampleRow 6} (h : row ∈ w150D6Samples0116) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0116.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0116, List.all_append, Bool.and_self,
      w150D6Samples0116Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0116_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0116) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0116.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0116, List.all_append, Bool.and_self,
      w150D6Samples0116Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0116_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0116) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0116.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0116, List.all_append, Bool.and_self,
      w150D6Samples0116Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0117Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7419, 7971, 8700, 9408, 10113, 13989], 16⟩, ⟨⟨0, 149230878⟩, ⟨0, 240000000⟩, ⟨0, 68000106⟩, ⟨145333446, 0⟩, ⟨79433264, 0⟩⟩⟩]

theorem w150D6Samples0117Chunk01_first : w150D6Samples0117Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0117Chunk01_second : w150D6Samples0117Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0117Chunk01_third : w150D6Samples0117Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0117Chunk01_fourth : w150D6Samples0117Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0117Chunk01_fifth : w150D6Samples0117Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0117 : List (SampleRow 6) :=
  w150D6Samples0117Chunk01

theorem w150D6Samples0117_first {row : SampleRow 6} (h : row ∈ w150D6Samples0117) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0117.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0117, List.all_append, Bool.and_self,
      w150D6Samples0117Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0117_second {row : SampleRow 6} (h : row ∈ w150D6Samples0117) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0117.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0117, List.all_append, Bool.and_self,
      w150D6Samples0117Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0117_third {row : SampleRow 6} (h : row ∈ w150D6Samples0117) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0117.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0117, List.all_append, Bool.and_self,
      w150D6Samples0117Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0117_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0117) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0117.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0117, List.all_append, Bool.and_self,
      w150D6Samples0117Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0117_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0117) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0117.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0117, List.all_append, Bool.and_self,
      w150D6Samples0117Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0118Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4706, 4973, 5783, 6125, 6355, 8058], 10⟩, ⟨⟨0, 148769338⟩, ⟨0, 240000000⟩, ⟨0, 62769336⟩, ⟨125333446, 0⟩, ⟨76435402, 0⟩⟩⟩]

theorem w150D6Samples0118Chunk01_first : w150D6Samples0118Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0118Chunk01_second : w150D6Samples0118Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0118Chunk01_third : w150D6Samples0118Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0118Chunk01_fourth : w150D6Samples0118Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0118Chunk01_fifth : w150D6Samples0118Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0118 : List (SampleRow 6) :=
  w150D6Samples0118Chunk01

theorem w150D6Samples0118_first {row : SampleRow 6} (h : row ∈ w150D6Samples0118) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0118.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0118, List.all_append, Bool.and_self,
      w150D6Samples0118Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0118_second {row : SampleRow 6} (h : row ∈ w150D6Samples0118) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0118.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0118, List.all_append, Bool.and_self,
      w150D6Samples0118Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0118_third {row : SampleRow 6} (h : row ∈ w150D6Samples0118) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0118.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0118, List.all_append, Bool.and_self,
      w150D6Samples0118Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0118_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0118) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0118.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0118, List.all_append, Bool.and_self,
      w150D6Samples0118Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0118_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0118) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0118.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0118, List.all_append, Bool.and_self,
      w150D6Samples0118Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0119Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7544, 8168, 8564, 9577, 9904, 13843], 16⟩, ⟨⟨0, 148769338⟩, ⟨0, 240000000⟩, ⟨0, 57846260⟩, ⟨128000112, 0⟩, ⟨69908906, 0⟩⟩⟩]

theorem w150D6Samples0119Chunk01_first : w150D6Samples0119Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0119Chunk01_second : w150D6Samples0119Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0119Chunk01_third : w150D6Samples0119Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0119Chunk01_fourth : w150D6Samples0119Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0119Chunk01_fifth : w150D6Samples0119Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0119 : List (SampleRow 6) :=
  w150D6Samples0119Chunk01

theorem w150D6Samples0119_first {row : SampleRow 6} (h : row ∈ w150D6Samples0119) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0119.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0119, List.all_append, Bool.and_self,
      w150D6Samples0119Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0119_second {row : SampleRow 6} (h : row ∈ w150D6Samples0119) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0119.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0119, List.all_append, Bool.and_self,
      w150D6Samples0119Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0119_third {row : SampleRow 6} (h : row ∈ w150D6Samples0119) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0119.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0119, List.all_append, Bool.and_self,
      w150D6Samples0119Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0119_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0119) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0119.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0119, List.all_append, Bool.and_self,
      w150D6Samples0119Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0119_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0119) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0119.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0119, List.all_append, Bool.and_self,
      w150D6Samples0119Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0120Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6293, 6632, 7676, 7787, 8098, 10314], 13⟩, ⟨⟨0, 148307798⟩, ⟨0, 240000000⟩, ⟨0, 52615490⟩, ⟨108000112, 0⟩, ⟨66911044, 0⟩⟩⟩]

theorem w150D6Samples0120Chunk01_first : w150D6Samples0120Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0120Chunk01_second : w150D6Samples0120Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0120Chunk01_third : w150D6Samples0120Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0120Chunk01_fourth : w150D6Samples0120Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0120Chunk01_fifth : w150D6Samples0120Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0120 : List (SampleRow 6) :=
  w150D6Samples0120Chunk01

theorem w150D6Samples0120_first {row : SampleRow 6} (h : row ∈ w150D6Samples0120) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0120.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0120, List.all_append, Bool.and_self,
      w150D6Samples0120Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0120_second {row : SampleRow 6} (h : row ∈ w150D6Samples0120) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0120.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0120, List.all_append, Bool.and_self,
      w150D6Samples0120Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0120_third {row : SampleRow 6} (h : row ∈ w150D6Samples0120) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0120.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0120, List.all_append, Bool.and_self,
      w150D6Samples0120Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0120_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0120) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0120.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0120, List.all_append, Bool.and_self,
      w150D6Samples0120Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0120_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0120) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0120.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0120, List.all_append, Bool.and_self,
      w150D6Samples0120Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0121Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9299, 10073, 10853, 11005, 11389, 15781], 19⟩, ⟨⟨0, 148307798⟩, ⟨0, 240000000⟩, ⟨0, 47692414⟩, ⟨110666778, 0⟩, ⟨60384548, 0⟩⟩⟩]

theorem w150D6Samples0121Chunk01_first : w150D6Samples0121Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0121Chunk01_second : w150D6Samples0121Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0121Chunk01_third : w150D6Samples0121Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0121Chunk01_fourth : w150D6Samples0121Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0121Chunk01_fifth : w150D6Samples0121Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0121 : List (SampleRow 6) :=
  w150D6Samples0121Chunk01

theorem w150D6Samples0121_first {row : SampleRow 6} (h : row ∈ w150D6Samples0121) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0121.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0121, List.all_append, Bool.and_self,
      w150D6Samples0121Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0121_second {row : SampleRow 6} (h : row ∈ w150D6Samples0121) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0121.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0121, List.all_append, Bool.and_self,
      w150D6Samples0121Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0121_third {row : SampleRow 6} (h : row ∈ w150D6Samples0121) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0121.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0121, List.all_append, Bool.and_self,
      w150D6Samples0121Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0121_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0121) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0121.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0121, List.all_append, Bool.and_self,
      w150D6Samples0121Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0121_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0121) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0121.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0121, List.all_append, Bool.and_self,
      w150D6Samples0121Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
