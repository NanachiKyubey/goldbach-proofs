import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0319Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8784, 9132, 10114, 10782, 12136, 13852], 18⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 90846244⟩, ⟨112444568, 0⟩, ⟨99159328, 0⟩⟩⟩]

theorem w150D6Samples0319Chunk01_first : w150D6Samples0319Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0319Chunk01_second : w150D6Samples0319Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0319Chunk01_third : w150D6Samples0319Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0319Chunk01_fourth : w150D6Samples0319Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0319Chunk01_fifth : w150D6Samples0319Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0319 : List (SampleRow 6) :=
  w150D6Samples0319Chunk01

theorem w150D6Samples0319_first {row : SampleRow 6} (h : row ∈ w150D6Samples0319) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0319.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0319, List.all_append, Bool.and_self,
      w150D6Samples0319Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0319_second {row : SampleRow 6} (h : row ∈ w150D6Samples0319) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0319.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0319, List.all_append, Bool.and_self,
      w150D6Samples0319Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0319_third {row : SampleRow 6} (h : row ∈ w150D6Samples0319) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0319.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0319, List.all_append, Bool.and_self,
      w150D6Samples0319Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0319_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0319) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0319.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0319, List.all_append, Bool.and_self,
      w150D6Samples0319Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0319_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0319) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0319.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0319, List.all_append, Bool.and_self,
      w150D6Samples0319Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0320Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9092, 9400, 9650, 10534, 12136, 13988], 18⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 90000090⟩, ⟨106000124, 0⟩, ⟨96864028, 0⟩⟩⟩]

theorem w150D6Samples0320Chunk01_first : w150D6Samples0320Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0320Chunk01_second : w150D6Samples0320Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0320Chunk01_third : w150D6Samples0320Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0320Chunk01_fourth : w150D6Samples0320Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0320Chunk01_fifth : w150D6Samples0320Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0320 : List (SampleRow 6) :=
  w150D6Samples0320Chunk01

theorem w150D6Samples0320_first {row : SampleRow 6} (h : row ∈ w150D6Samples0320) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0320.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0320, List.all_append, Bool.and_self,
      w150D6Samples0320Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0320_second {row : SampleRow 6} (h : row ∈ w150D6Samples0320) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0320.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0320, List.all_append, Bool.and_self,
      w150D6Samples0320Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0320_third {row : SampleRow 6} (h : row ∈ w150D6Samples0320) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0320.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0320, List.all_append, Bool.and_self,
      w150D6Samples0320Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0320_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0320) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0320.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0320, List.all_append, Bool.and_self,
      w150D6Samples0320Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0320_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0320) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0320.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0320, List.all_append, Bool.and_self,
      w150D6Samples0320Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0321Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9900, 10432, 11322, 11622, 13484, 15240], 20⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 80692398⟩, ⟨100444568, 0⟩, ⟨88743944, 0⟩⟩⟩]

theorem w150D6Samples0321Chunk01_first : w150D6Samples0321Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0321Chunk01_second : w150D6Samples0321Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0321Chunk01_third : w150D6Samples0321Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0321Chunk01_fourth : w150D6Samples0321Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0321Chunk01_fifth : w150D6Samples0321Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0321 : List (SampleRow 6) :=
  w150D6Samples0321Chunk01

theorem w150D6Samples0321_first {row : SampleRow 6} (h : row ∈ w150D6Samples0321) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0321.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0321, List.all_append, Bool.and_self,
      w150D6Samples0321Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0321_second {row : SampleRow 6} (h : row ∈ w150D6Samples0321) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0321.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0321, List.all_append, Bool.and_self,
      w150D6Samples0321Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0321_third {row : SampleRow 6} (h : row ∈ w150D6Samples0321) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0321.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0321, List.all_append, Bool.and_self,
      w150D6Samples0321Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0321_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0321) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0321.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0321, List.all_append, Bool.and_self,
      w150D6Samples0321Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0321_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0321) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0321.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0321, List.all_append, Bool.and_self,
      w150D6Samples0321Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0322Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13168, 13844, 14318, 14834, 17528, 19908], 26⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 79846244⟩, ⟨94000124, 0⟩, ⟨86448644, 0⟩⟩⟩]

theorem w150D6Samples0322Chunk01_first : w150D6Samples0322Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0322Chunk01_second : w150D6Samples0322Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0322Chunk01_third : w150D6Samples0322Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0322Chunk01_fourth : w150D6Samples0322Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0322Chunk01_fifth : w150D6Samples0322Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0322 : List (SampleRow 6) :=
  w150D6Samples0322Chunk01

theorem w150D6Samples0322_first {row : SampleRow 6} (h : row ∈ w150D6Samples0322) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0322.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0322, List.all_append, Bool.and_self,
      w150D6Samples0322Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0322_second {row : SampleRow 6} (h : row ∈ w150D6Samples0322) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0322.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0322, List.all_append, Bool.and_self,
      w150D6Samples0322Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0322_third {row : SampleRow 6} (h : row ∈ w150D6Samples0322) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0322.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0322, List.all_append, Bool.and_self,
      w150D6Samples0322Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0322_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0322) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0322.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0322, List.all_append, Bool.and_self,
      w150D6Samples0322Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0322_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0322) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0322.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0322, List.all_append, Bool.and_self,
      w150D6Samples0322Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0323Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7636, 8252, 8804, 10036, 10788, 12084], 16⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 94307782⟩, ⟨102222346, 0⟩, ⟨104455056, 0⟩⟩⟩]

theorem w150D6Samples0323Chunk01_first : w150D6Samples0323Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0323Chunk01_second : w150D6Samples0323Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0323Chunk01_third : w150D6Samples0323Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0323Chunk01_fourth : w150D6Samples0323Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0323Chunk01_fifth : w150D6Samples0323Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0323 : List (SampleRow 6) :=
  w150D6Samples0323Chunk01

theorem w150D6Samples0323_first {row : SampleRow 6} (h : row ∈ w150D6Samples0323) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0323.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0323, List.all_append, Bool.and_self,
      w150D6Samples0323Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0323_second {row : SampleRow 6} (h : row ∈ w150D6Samples0323) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0323.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0323, List.all_append, Bool.and_self,
      w150D6Samples0323Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0323_third {row : SampleRow 6} (h : row ∈ w150D6Samples0323) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0323.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0323, List.all_append, Bool.and_self,
      w150D6Samples0323Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0323_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0323) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0323.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0323, List.all_append, Bool.and_self,
      w150D6Samples0323Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0323_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0323) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0323.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0323, List.all_append, Bool.and_self,
      w150D6Samples0323Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0324Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12578, 13226, 14526, 15906, 17532, 19832], 26⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 93461628⟩, ⟨95777902, 0⟩, ⟨102159756, 0⟩⟩⟩]

theorem w150D6Samples0324Chunk01_first : w150D6Samples0324Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0324Chunk01_second : w150D6Samples0324Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0324Chunk01_third : w150D6Samples0324Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0324Chunk01_fourth : w150D6Samples0324Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0324Chunk01_fifth : w150D6Samples0324Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0324 : List (SampleRow 6) :=
  w150D6Samples0324Chunk01

theorem w150D6Samples0324_first {row : SampleRow 6} (h : row ∈ w150D6Samples0324) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0324.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0324, List.all_append, Bool.and_self,
      w150D6Samples0324Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0324_second {row : SampleRow 6} (h : row ∈ w150D6Samples0324) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0324.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0324, List.all_append, Bool.and_self,
      w150D6Samples0324Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0324_third {row : SampleRow 6} (h : row ∈ w150D6Samples0324) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0324.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0324, List.all_append, Bool.and_self,
      w150D6Samples0324Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0324_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0324) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0324.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0324, List.all_append, Bool.and_self,
      w150D6Samples0324Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0324_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0324) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0324.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0324, List.all_append, Bool.and_self,
      w150D6Samples0324Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
