import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0004Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4110, 4890, 5328, 14472], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7692298, 0⟩, ⟨4, 0⟩, ⟨9161748, 0⟩⟩⟩,
  ⟨⟨![5088, 5814, 6660, 18438], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333338, 0⟩, ⟨8573928, 0⟩⟩⟩,
  ⟨⟨![4998, 5544, 6660, 18798], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333338, 0⟩, ⟨8573928, 0⟩⟩⟩,
  ⟨⟨![4770, 5088, 6660, 19482], 10⟩, ⟨⟨0, 5230780⟩, ⟨0, 0⟩, ⟨5076914, 0⟩, ⟨7333338, 0⟩, ⟨8573928, 0⟩⟩⟩,
  ⟨⟨![3750, 3852, 5328, 15870], 8⟩, ⟨⟨0, 7846164⟩, ⟨0, 24000000⟩, ⟨2461530, 0⟩, ⟨31333338, 0⟩, ⟨8573928, 0⟩⟩⟩]

theorem w150D4Samples0004Chunk01_first : w150D4Samples0004Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0004Chunk01_second : w150D4Samples0004Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0004Chunk01_third : w150D4Samples0004Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0004Chunk01_fourth : w150D4Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0004Chunk01_fifth : w150D4Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0004Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5188, 5234, 5392, 12986], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨10, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![6268, 6474, 6740, 16518], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨10, 0⟩, ⟨2307684, 0⟩⟩⟩]

theorem w150D4Samples0004Chunk02_first : w150D4Samples0004Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0004Chunk02_second : w150D4Samples0004Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0004Chunk02_third : w150D4Samples0004Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0004Chunk02_fourth : w150D4Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0004Chunk02_fifth : w150D4Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0004 : List (SampleRow 4) :=
  w150D4Samples0004Chunk01 ++ w150D4Samples0004Chunk02

theorem w150D4Samples0004_first {row : SampleRow 4} (h : row ∈ w150D4Samples0004) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0004.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0004, List.all_append, Bool.and_self,
      w150D4Samples0004Chunk01_first, w150D4Samples0004Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0004_second {row : SampleRow 4} (h : row ∈ w150D4Samples0004) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0004.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0004, List.all_append, Bool.and_self,
      w150D4Samples0004Chunk01_second, w150D4Samples0004Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0004_third {row : SampleRow 4} (h : row ∈ w150D4Samples0004) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0004.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0004, List.all_append, Bool.and_self,
      w150D4Samples0004Chunk01_third, w150D4Samples0004Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0004_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0004) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0004.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0004, List.all_append, Bool.and_self,
      w150D4Samples0004Chunk01_fourth, w150D4Samples0004Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0004_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0004) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0004.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0004, List.all_append, Bool.and_self,
      w150D4Samples0004Chunk01_fifth, w150D4Samples0004Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0005Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5812, 6246, 6740, 17202], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![5542, 6156, 6740, 17562], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![4188, 4916, 5392, 14304], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![4042, 4830, 5392, 14536], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333344, 0⟩, ⟨9010674, 0⟩⟩⟩,
  ⟨⟨![4086, 4882, 5392, 14440], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7692298, 0⟩, ⟨10, 0⟩, ⟨9692726, 0⟩⟩⟩]

theorem w150D4Samples0005Chunk01_first : w150D4Samples0005Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0005Chunk01_second : w150D4Samples0005Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0005Chunk01_third : w150D4Samples0005Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0005Chunk01_fourth : w150D4Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0005Chunk01_fifth : w150D4Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0005Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5064, 5758, 6740, 18438], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333344, 0⟩, ⟨9010674, 0⟩⟩⟩]

theorem w150D4Samples0005Chunk02_first : w150D4Samples0005Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0005Chunk02_second : w150D4Samples0005Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0005Chunk02_third : w150D4Samples0005Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0005Chunk02_fourth : w150D4Samples0005Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0005Chunk02_fifth : w150D4Samples0005Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0005 : List (SampleRow 4) :=
  w150D4Samples0005Chunk01 ++ w150D4Samples0005Chunk02

theorem w150D4Samples0005_first {row : SampleRow 4} (h : row ∈ w150D4Samples0005) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0005.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0005, List.all_append, Bool.and_self,
      w150D4Samples0005Chunk01_first, w150D4Samples0005Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0005_second {row : SampleRow 4} (h : row ∈ w150D4Samples0005) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0005.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0005, List.all_append, Bool.and_self,
      w150D4Samples0005Chunk01_second, w150D4Samples0005Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0005_third {row : SampleRow 4} (h : row ∈ w150D4Samples0005) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0005.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0005, List.all_append, Bool.and_self,
      w150D4Samples0005Chunk01_third, w150D4Samples0005Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0005_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0005) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0005.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0005, List.all_append, Bool.and_self,
      w150D4Samples0005Chunk01_fourth, w150D4Samples0005Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0005_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0005) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0005.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0005, List.all_append, Bool.and_self,
      w150D4Samples0005Chunk01_fifth, w150D4Samples0005Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0006Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4974, 5488, 6740, 18798], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333344, 0⟩, ⟨9010674, 0⟩⟩⟩,
  ⟨⟨![4746, 5032, 6740, 19482], 10⟩, ⟨⟨0, 5230780⟩, ⟨0, 0⟩, ⟨5076914, 0⟩, ⟨7333344, 0⟩, ⟨9010674, 0⟩⟩⟩,
  ⟨⟨![3734, 3820, 5392, 15854], 8⟩, ⟨⟨0, 7846164⟩, ⟨0, 24000000⟩, ⟨2461530, 0⟩, ⟨31333344, 0⟩, ⟨9010674, 0⟩⟩⟩,
  ⟨⟨![2523, 2601, 3066, 6210], 4⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2666678, 0⟩, ⟨12038458, 0⟩⟩⟩,
  ⟨⟨![6163, 6401, 7342, 16094], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0006Chunk01_first : w150D4Samples0006Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0006Chunk01_second : w150D4Samples0006Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0006Chunk01_third : w150D4Samples0006Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0006Chunk01_fourth : w150D4Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0006Chunk01_fifth : w150D4Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0006Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5869, 6303, 7310, 16518], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![3555, 4122, 5412, 12111], 7⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨886748, 0⟩⟩⟩]

theorem w150D4Samples0006Chunk02_first : w150D4Samples0006Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0006Chunk02_second : w150D4Samples0006Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0006Chunk02_third : w150D4Samples0006Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0006Chunk02_fourth : w150D4Samples0006Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0006Chunk02_fifth : w150D4Samples0006Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0006 : List (SampleRow 4) :=
  w150D4Samples0006Chunk01 ++ w150D4Samples0006Chunk02

theorem w150D4Samples0006_first {row : SampleRow 4} (h : row ∈ w150D4Samples0006) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0006.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0006, List.all_append, Bool.and_self,
      w150D4Samples0006Chunk01_first, w150D4Samples0006Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0006_second {row : SampleRow 4} (h : row ∈ w150D4Samples0006) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0006.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0006, List.all_append, Bool.and_self,
      w150D4Samples0006Chunk01_second, w150D4Samples0006Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0006_third {row : SampleRow 4} (h : row ∈ w150D4Samples0006) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0006.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0006, List.all_append, Bool.and_self,
      w150D4Samples0006Chunk01_third, w150D4Samples0006Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0006_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0006) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0006.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0006, List.all_append, Bool.and_self,
      w150D4Samples0006Chunk01_fourth, w150D4Samples0006Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0006_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0006) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0006.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0006, List.all_append, Bool.and_self,
      w150D4Samples0006Chunk01_fifth, w150D4Samples0006Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0007Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5959, 6780, 8006, 18855], 11⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨12, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![4530, 5223, 6828, 15819], 9⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨886748, 0⟩⟩⟩,
  ⟨⟨![4792, 5511, 6278, 15819], 9⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨12, 0⟩, ⟨0, 4⟩⟩⟩,
  ⟨⟨![3966, 4602, 5928, 14304], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨886748, 0⟩⟩⟩,
  ⟨⟨![4116, 4892, 5488, 14304], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨12, 0⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0007Chunk01_first : w150D4Samples0007Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0007Chunk01_second : w150D4Samples0007Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0007Chunk01_third : w150D4Samples0007Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0007Chunk01_fourth : w150D4Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0007Chunk01_fifth : w150D4Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0007Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4948, 5724, 7216, 18112], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨6846148, 0⟩, ⟨6444456, 0⟩, ⟨10567090, 0⟩⟩⟩]

theorem w150D4Samples0007Chunk02_first : w150D4Samples0007Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0007Chunk02_second : w150D4Samples0007Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0007Chunk02_third : w150D4Samples0007Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0007Chunk02_fourth : w150D4Samples0007Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0007Chunk02_fifth : w150D4Samples0007Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0007 : List (SampleRow 4) :=
  w150D4Samples0007Chunk01 ++ w150D4Samples0007Chunk02

theorem w150D4Samples0007_first {row : SampleRow 4} (h : row ∈ w150D4Samples0007) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0007.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0007, List.all_append, Bool.and_self,
      w150D4Samples0007Chunk01_first, w150D4Samples0007Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0007_second {row : SampleRow 4} (h : row ∈ w150D4Samples0007) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0007.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0007, List.all_append, Bool.and_self,
      w150D4Samples0007Chunk01_second, w150D4Samples0007Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0007_third {row : SampleRow 4} (h : row ∈ w150D4Samples0007) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0007.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0007, List.all_append, Bool.and_self,
      w150D4Samples0007Chunk01_third, w150D4Samples0007Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0007_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0007) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0007.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0007, List.all_append, Bool.and_self,
      w150D4Samples0007Chunk01_fourth, w150D4Samples0007Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0007_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0007) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0007.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0007, List.all_append, Bool.and_self,
      w150D4Samples0007Chunk01_fifth, w150D4Samples0007Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
