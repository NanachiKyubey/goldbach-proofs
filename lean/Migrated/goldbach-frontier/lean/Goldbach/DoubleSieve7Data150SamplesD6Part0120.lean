import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0518Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10828, 11061, 11527, 15324, 15516, 18544], 23⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102153944⟩, ⟨78000058, 0⟩, ⟨104918526, 0⟩⟩⟩]

theorem w150D6Samples0518Chunk01_first : w150D6Samples0518Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0518Chunk01_second : w150D6Samples0518Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0518Chunk01_third : w150D6Samples0518Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0518Chunk01_fourth : w150D6Samples0518Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0518Chunk01_fifth : w150D6Samples0518Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0518 : List (SampleRow 6) :=
  w150D6Samples0518Chunk01

theorem w150D6Samples0518_first {row : SampleRow 6} (h : row ∈ w150D6Samples0518) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0518.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0518, List.all_append, Bool.and_self,
      w150D6Samples0518Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0518_second {row : SampleRow 6} (h : row ∈ w150D6Samples0518) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0518.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0518, List.all_append, Bool.and_self,
      w150D6Samples0518Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0518_third {row : SampleRow 6} (h : row ∈ w150D6Samples0518) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0518.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0518, List.all_append, Bool.and_self,
      w150D6Samples0518Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0518_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0518) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0518.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0518, List.all_append, Bool.and_self,
      w150D6Samples0518Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0518_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0518) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0518.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0518, List.all_append, Bool.and_self,
      w150D6Samples0518Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0519Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7336, 7376, 8172, 10600, 10784, 13332], 16⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102769332⟩, ⟨350000058, 0⟩, ⟨410977074, 0⟩⟩⟩]

theorem w150D6Samples0519Chunk01_first : w150D6Samples0519Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0519Chunk01_second : w150D6Samples0519Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0519Chunk01_third : w150D6Samples0519Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0519Chunk01_fourth : w150D6Samples0519Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0519Chunk01_fifth : w150D6Samples0519Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0519 : List (SampleRow 6) :=
  w150D6Samples0519Chunk01

theorem w150D6Samples0519_first {row : SampleRow 6} (h : row ∈ w150D6Samples0519) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0519.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0519, List.all_append, Bool.and_self,
      w150D6Samples0519Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0519_second {row : SampleRow 6} (h : row ∈ w150D6Samples0519) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0519.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0519, List.all_append, Bool.and_self,
      w150D6Samples0519Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0519_third {row : SampleRow 6} (h : row ∈ w150D6Samples0519) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0519.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0519, List.all_append, Bool.and_self,
      w150D6Samples0519Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0519_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0519) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0519.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0519, List.all_append, Bool.and_self,
      w150D6Samples0519Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0519_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0519) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0519.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0519, List.all_append, Bool.and_self,
      w150D6Samples0519Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0520Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4580, 4600, 4620, 6620, 6740, 8840], 10⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 103077026⟩, ⟨486000058, 0⟩, ⟨564006348, 0⟩⟩⟩]

theorem w150D6Samples0520Chunk01_first : w150D6Samples0520Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0520Chunk01_second : w150D6Samples0520Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0520Chunk01_third : w150D6Samples0520Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0520Chunk01_fourth : w150D6Samples0520Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0520Chunk01_fifth : w150D6Samples0520Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0520 : List (SampleRow 6) :=
  w150D6Samples0520Chunk01

theorem w150D6Samples0520_first {row : SampleRow 6} (h : row ∈ w150D6Samples0520) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0520.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0520, List.all_append, Bool.and_self,
      w150D6Samples0520Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0520_second {row : SampleRow 6} (h : row ∈ w150D6Samples0520) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0520.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0520, List.all_append, Bool.and_self,
      w150D6Samples0520Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0520_third {row : SampleRow 6} (h : row ∈ w150D6Samples0520) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0520.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0520, List.all_append, Bool.and_self,
      w150D6Samples0520Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0520_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0520) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0520.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0520, List.all_append, Bool.and_self,
      w150D6Samples0520Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0520_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0520) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0520.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0520, List.all_append, Bool.and_self,
      w150D6Samples0520Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0521Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7328, 7940, 9100, 10592, 10848, 11792], 16⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 244692388⟩, ⟨224222312, 0⟩, ⟨263576042, 0⟩⟩⟩]

theorem w150D6Samples0521Chunk01_first : w150D6Samples0521Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0521Chunk01_second : w150D6Samples0521Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0521Chunk01_third : w150D6Samples0521Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0521Chunk01_fourth : w150D6Samples0521Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0521Chunk01_fifth : w150D6Samples0521Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0521 : List (SampleRow 6) :=
  w150D6Samples0521Chunk01

theorem w150D6Samples0521_first {row : SampleRow 6} (h : row ∈ w150D6Samples0521) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0521.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0521, List.all_append, Bool.and_self,
      w150D6Samples0521Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0521_second {row : SampleRow 6} (h : row ∈ w150D6Samples0521) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0521.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0521, List.all_append, Bool.and_self,
      w150D6Samples0521Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0521_third {row : SampleRow 6} (h : row ∈ w150D6Samples0521) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0521.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0521, List.all_append, Bool.and_self,
      w150D6Samples0521Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0521_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0521) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0521.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0521, List.all_append, Bool.and_self,
      w150D6Samples0521Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0521_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0521) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0521.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0521, List.all_append, Bool.and_self,
      w150D6Samples0521Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0522Chunk01 : List (SampleRow 6) := [
  ⟨⟨![14648, 15340, 16724, 20648, 21314, 22926], 31⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102153926⟩, ⟨92000090, 0⟩, ⟨108123692, 0⟩⟩⟩]

theorem w150D6Samples0522Chunk01_first : w150D6Samples0522Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0522Chunk01_second : w150D6Samples0522Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0522Chunk01_third : w150D6Samples0522Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0522Chunk01_fourth : w150D6Samples0522Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0522Chunk01_fifth : w150D6Samples0522Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0522 : List (SampleRow 6) :=
  w150D6Samples0522Chunk01

theorem w150D6Samples0522_first {row : SampleRow 6} (h : row ∈ w150D6Samples0522) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0522.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0522, List.all_append, Bool.and_self,
      w150D6Samples0522Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0522_second {row : SampleRow 6} (h : row ∈ w150D6Samples0522) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0522.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0522, List.all_append, Bool.and_self,
      w150D6Samples0522Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0522_third {row : SampleRow 6} (h : row ∈ w150D6Samples0522) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0522.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0522, List.all_append, Bool.and_self,
      w150D6Samples0522Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0522_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0522) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0522.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0522, List.all_append, Bool.and_self,
      w150D6Samples0522Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0522_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0522) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0522.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0522, List.all_append, Bool.and_self,
      w150D6Samples0522Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
