import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0475Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9804, 9984, 13728, 13918, 14002, 14164], 21⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨24922980, 0⟩, ⟨0, 106666636⟩, ⟨106447810, 0⟩⟩⟩]

theorem w150D6Samples0475Chunk01_first : w150D6Samples0475Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0475Chunk01_second : w150D6Samples0475Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0475Chunk01_third : w150D6Samples0475Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0475Chunk01_fourth : w150D6Samples0475Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0475Chunk01_fifth : w150D6Samples0475Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0475 : List (SampleRow 6) :=
  w150D6Samples0475Chunk01

theorem w150D6Samples0475_first {row : SampleRow 6} (h : row ∈ w150D6Samples0475) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0475.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0475, List.all_append, Bool.and_self,
      w150D6Samples0475Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0475_second {row : SampleRow 6} (h : row ∈ w150D6Samples0475) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0475.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0475, List.all_append, Bool.and_self,
      w150D6Samples0475Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0475_third {row : SampleRow 6} (h : row ∈ w150D6Samples0475) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0475.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0475, List.all_append, Bool.and_self,
      w150D6Samples0475Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0475_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0475) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0475.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0475, List.all_append, Bool.and_self,
      w150D6Samples0475Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0475_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0475) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0475.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0475, List.all_append, Bool.and_self,
      w150D6Samples0475Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0476Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9890, 9950, 13624, 13950, 14030, 14156], 21⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨29538366, 0⟩, ⟨0, 106666636⟩, ⟨102490972, 0⟩⟩⟩]

theorem w150D6Samples0476Chunk01_first : w150D6Samples0476Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0476Chunk01_second : w150D6Samples0476Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0476Chunk01_third : w150D6Samples0476Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0476Chunk01_fourth : w150D6Samples0476Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0476Chunk01_fifth : w150D6Samples0476Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0476 : List (SampleRow 6) :=
  w150D6Samples0476Chunk01

theorem w150D6Samples0476_first {row : SampleRow 6} (h : row ∈ w150D6Samples0476) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0476.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0476, List.all_append, Bool.and_self,
      w150D6Samples0476Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0476_second {row : SampleRow 6} (h : row ∈ w150D6Samples0476) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0476.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0476, List.all_append, Bool.and_self,
      w150D6Samples0476Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0476_third {row : SampleRow 6} (h : row ∈ w150D6Samples0476) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0476.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0476, List.all_append, Bool.and_self,
      w150D6Samples0476Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0476_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0476) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0476.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0476, List.all_append, Bool.and_self,
      w150D6Samples0476Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0476_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0476) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0476.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0476, List.all_append, Bool.and_self,
      w150D6Samples0476Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0477Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6100, 6132, 8548, 8598, 8654, 8768], 13⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨20307594, 0⟩, ⟨0, 106666636⟩, ⟨110404648, 0⟩⟩⟩]

theorem w150D6Samples0477Chunk01_first : w150D6Samples0477Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0477Chunk01_second : w150D6Samples0477Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0477Chunk01_third : w150D6Samples0477Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0477Chunk01_fourth : w150D6Samples0477Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0477Chunk01_fifth : w150D6Samples0477Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0477 : List (SampleRow 6) :=
  w150D6Samples0477Chunk01

theorem w150D6Samples0477_first {row : SampleRow 6} (h : row ∈ w150D6Samples0477) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0477.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0477, List.all_append, Bool.and_self,
      w150D6Samples0477Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0477_second {row : SampleRow 6} (h : row ∈ w150D6Samples0477) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0477.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0477, List.all_append, Bool.and_self,
      w150D6Samples0477Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0477_third {row : SampleRow 6} (h : row ∈ w150D6Samples0477) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0477.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0477, List.all_append, Bool.and_self,
      w150D6Samples0477Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0477_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0477) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0477.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0477, List.all_append, Bool.and_self,
      w150D6Samples0477Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0477_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0477) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0477.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0477, List.all_append, Bool.and_self,
      w150D6Samples0477Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0478Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9264, 10029, 11271, 13248, 13344, 14844], 20⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102461628⟩, ⟨85555606, 0⟩, ⟨110908950, 0⟩⟩⟩]

theorem w150D6Samples0478Chunk01_first : w150D6Samples0478Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0478Chunk01_second : w150D6Samples0478Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0478Chunk01_third : w150D6Samples0478Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0478Chunk01_fourth : w150D6Samples0478Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0478Chunk01_fifth : w150D6Samples0478Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0478 : List (SampleRow 6) :=
  w150D6Samples0478Chunk01

theorem w150D6Samples0478_first {row : SampleRow 6} (h : row ∈ w150D6Samples0478) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0478.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0478, List.all_append, Bool.and_self,
      w150D6Samples0478Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0478_second {row : SampleRow 6} (h : row ∈ w150D6Samples0478) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0478.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0478, List.all_append, Bool.and_self,
      w150D6Samples0478Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0478_third {row : SampleRow 6} (h : row ∈ w150D6Samples0478) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0478.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0478, List.all_append, Bool.and_self,
      w150D6Samples0478Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0478_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0478) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0478.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0478, List.all_append, Bool.and_self,
      w150D6Samples0478Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0478_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0478) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0478.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0478, List.all_append, Bool.and_self,
      w150D6Samples0478Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0479Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8670, 9039, 9777, 11952, 12024, 13338], 18⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 98692396⟩, ⟨92000050, 0⟩, ⟨109247412, 0⟩⟩⟩]

theorem w150D6Samples0479Chunk01_first : w150D6Samples0479Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0479Chunk01_second : w150D6Samples0479Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0479Chunk01_third : w150D6Samples0479Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0479Chunk01_fourth : w150D6Samples0479Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0479Chunk01_fifth : w150D6Samples0479Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0479 : List (SampleRow 6) :=
  w150D6Samples0479Chunk01

theorem w150D6Samples0479_first {row : SampleRow 6} (h : row ∈ w150D6Samples0479) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0479.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0479, List.all_append, Bool.and_self,
      w150D6Samples0479Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0479_second {row : SampleRow 6} (h : row ∈ w150D6Samples0479) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0479.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0479, List.all_append, Bool.and_self,
      w150D6Samples0479Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0479_third {row : SampleRow 6} (h : row ∈ w150D6Samples0479) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0479.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0479, List.all_append, Bool.and_self,
      w150D6Samples0479Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0479_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0479) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0479.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0479, List.all_append, Bool.and_self,
      w150D6Samples0479Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0479_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0479) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0479.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0479, List.all_append, Bool.and_self,
      w150D6Samples0479Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0480Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6456, 6528, 8418, 9264, 9336, 10398], 14⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 106230860⟩, ⟨79111162, 0⟩, ⟨112570488, 0⟩⟩⟩]

theorem w150D6Samples0480Chunk01_first : w150D6Samples0480Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0480Chunk01_second : w150D6Samples0480Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0480Chunk01_third : w150D6Samples0480Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0480Chunk01_fourth : w150D6Samples0480Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0480Chunk01_fifth : w150D6Samples0480Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0480 : List (SampleRow 6) :=
  w150D6Samples0480Chunk01

theorem w150D6Samples0480_first {row : SampleRow 6} (h : row ∈ w150D6Samples0480) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0480.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0480, List.all_append, Bool.and_self,
      w150D6Samples0480Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0480_second {row : SampleRow 6} (h : row ∈ w150D6Samples0480) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0480.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0480, List.all_append, Bool.and_self,
      w150D6Samples0480Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0480_third {row : SampleRow 6} (h : row ∈ w150D6Samples0480) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0480.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0480, List.all_append, Bool.and_self,
      w150D6Samples0480Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0480_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0480) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0480.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0480, List.all_append, Bool.and_self,
      w150D6Samples0480Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0480_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0480) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0480.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0480, List.all_append, Bool.and_self,
      w150D6Samples0480Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
