import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0082Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6639, 6690, 6809, 7081, 7183, 7387, 8611], 14⟩, ⟨⟨0, 269077238⟩, ⟨0, 288000000⟩, ⟨0, 93128452⟩, ⟨653333656, 0⟩, ⟨182319016, 0⟩⟩⟩]

theorem w150D7Samples0082Chunk01_first : w150D7Samples0082Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0082Chunk01_second : w150D7Samples0082Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0082Chunk01_third : w150D7Samples0082Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0082Chunk01_fourth : w150D7Samples0082Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0082Chunk01_fifth : w150D7Samples0082Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0082Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8667, 8718, 8769, 9041, 9143, 9347, 11115], 18⟩, ⟨⟨0, 244231084⟩, ⟨0, 240000000⟩, ⟨0, 66154092⟩, ⟨640000322, 0⟩, ⟨159525428, 0⟩⟩⟩]

theorem w150D7Samples0082Chunk02_first : w150D7Samples0082Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0082Chunk02_second : w150D7Samples0082Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0082Chunk02_third : w150D7Samples0082Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0082Chunk02_fourth : w150D7Samples0082Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0082Chunk02_fifth : w150D7Samples0082Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0082 : List (SampleRow 7) :=
  w150D7Samples0082Chunk01 ++ w150D7Samples0082Chunk02

theorem w150D7Samples0082_first {row : SampleRow 7} (h : row ∈ w150D7Samples0082) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0082.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0082, List.all_append, Bool.and_self,
      w150D7Samples0082Chunk01_first, w150D7Samples0082Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0082_second {row : SampleRow 7} (h : row ∈ w150D7Samples0082) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0082.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0082, List.all_append, Bool.and_self,
      w150D7Samples0082Chunk01_second, w150D7Samples0082Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0082_third {row : SampleRow 7} (h : row ∈ w150D7Samples0082) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0082.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0082, List.all_append, Bool.and_self,
      w150D7Samples0082Chunk01_third, w150D7Samples0082Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0082_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0082) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0082.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0082, List.all_append, Bool.and_self,
      w150D7Samples0082Chunk01_fourth, w150D7Samples0082Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0082_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0082) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0082.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0082, List.all_append, Bool.and_self,
      w150D7Samples0082Chunk01_fifth, w150D7Samples0082Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0083Chunk01 : List (SampleRow 7) := [
  ⟨⟨![3699, 3750, 3920, 3988, 4090, 4294, 5059], 8⟩, ⟨⟨0, 282154158⟩, ⟨0, 288000000⟩, ⟨0, 104666912⟩, ⟨630000326, 0⟩, ⟨190331836, 0⟩⟩⟩]

theorem w150D7Samples0083Chunk01_first : w150D7Samples0083Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0083Chunk01_second : w150D7Samples0083Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0083Chunk01_third : w150D7Samples0083Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0083Chunk01_fourth : w150D7Samples0083Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0083Chunk01_fifth : w150D7Samples0083Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0083Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5727, 5778, 5880, 5948, 6050, 6254, 7563], 12⟩, ⟨⟨0, 257308004⟩, ⟨0, 240000000⟩, ⟨0, 77692552⟩, ⟨616666992, 0⟩, ⟨167538248, 0⟩⟩⟩]

theorem w150D7Samples0083Chunk02_first : w150D7Samples0083Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0083Chunk02_second : w150D7Samples0083Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0083Chunk02_third : w150D7Samples0083Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0083Chunk02_fourth : w150D7Samples0083Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0083Chunk02_fifth : w150D7Samples0083Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0083 : List (SampleRow 7) :=
  w150D7Samples0083Chunk01 ++ w150D7Samples0083Chunk02

theorem w150D7Samples0083_first {row : SampleRow 7} (h : row ∈ w150D7Samples0083) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0083.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0083, List.all_append, Bool.and_self,
      w150D7Samples0083Chunk01_first, w150D7Samples0083Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0083_second {row : SampleRow 7} (h : row ∈ w150D7Samples0083) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0083.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0083, List.all_append, Bool.and_self,
      w150D7Samples0083Chunk01_second, w150D7Samples0083Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0083_third {row : SampleRow 7} (h : row ∈ w150D7Samples0083) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0083.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0083, List.all_append, Bool.and_self,
      w150D7Samples0083Chunk01_third, w150D7Samples0083Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0083_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0083) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0083.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0083, List.all_append, Bool.and_self,
      w150D7Samples0083Chunk01_fourth, w150D7Samples0083Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0083_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0083) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0083.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0083, List.all_append, Bool.and_self,
      w150D7Samples0083Chunk01_fifth, w150D7Samples0083Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
