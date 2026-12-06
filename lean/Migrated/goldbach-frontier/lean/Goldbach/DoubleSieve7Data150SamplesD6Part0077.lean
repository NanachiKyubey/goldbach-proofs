import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0331Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10614, 11684, 12938, 12998, 14828, 16138], 22⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85923166⟩, ⟨67111236, 0⟩, ⟨94744800, 0⟩⟩⟩]

theorem w150D6Samples0331Chunk01_first : w150D6Samples0331Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0331Chunk01_second : w150D6Samples0331Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0331Chunk01_third : w150D6Samples0331Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0331Chunk01_fourth : w150D6Samples0331Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0331Chunk01_fifth : w150D6Samples0331Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0331 : List (SampleRow 6) :=
  w150D6Samples0331Chunk01

theorem w150D6Samples0331_first {row : SampleRow 6} (h : row ∈ w150D6Samples0331) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0331.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0331, List.all_append, Bool.and_self,
      w150D6Samples0331Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0331_second {row : SampleRow 6} (h : row ∈ w150D6Samples0331) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0331.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0331, List.all_append, Bool.and_self,
      w150D6Samples0331Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0331_third {row : SampleRow 6} (h : row ∈ w150D6Samples0331) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0331.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0331, List.all_append, Bool.and_self,
      w150D6Samples0331Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0331_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0331) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0331.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0331, List.all_append, Bool.and_self,
      w150D6Samples0331Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0331_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0331) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0331.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0331, List.all_append, Bool.and_self,
      w150D6Samples0331Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0332Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10838, 12288, 12338, 12378, 14832, 16526], 22⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 85077012⟩, ⟨60666792, 0⟩, ⟨92449500, 0⟩⟩⟩]

theorem w150D6Samples0332Chunk01_first : w150D6Samples0332Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0332Chunk01_second : w150D6Samples0332Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0332Chunk01_third : w150D6Samples0332Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0332Chunk01_fourth : w150D6Samples0332Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0332Chunk01_fifth : w150D6Samples0332Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0332 : List (SampleRow 6) :=
  w150D6Samples0332Chunk01

theorem w150D6Samples0332_first {row : SampleRow 6} (h : row ∈ w150D6Samples0332) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0332.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0332, List.all_append, Bool.and_self,
      w150D6Samples0332Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0332_second {row : SampleRow 6} (h : row ∈ w150D6Samples0332) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0332.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0332, List.all_append, Bool.and_self,
      w150D6Samples0332Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0332_third {row : SampleRow 6} (h : row ∈ w150D6Samples0332) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0332.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0332, List.all_append, Bool.and_self,
      w150D6Samples0332Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0332_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0332) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0332.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0332, List.all_append, Bool.and_self,
      w150D6Samples0332Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0332_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0332) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0332.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0332, List.all_append, Bool.and_self,
      w150D6Samples0332Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0333Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12514, 13182, 14246, 16622, 17528, 19508], 26⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 96923166⟩, ⟨85555680, 0⟩, ⟨107455484, 0⟩⟩⟩]

theorem w150D6Samples0333Chunk01_first : w150D6Samples0333Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0333Chunk01_second : w150D6Samples0333Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0333Chunk01_third : w150D6Samples0333Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0333Chunk01_fourth : w150D6Samples0333Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0333Chunk01_fifth : w150D6Samples0333Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0333 : List (SampleRow 6) :=
  w150D6Samples0333Chunk01

theorem w150D6Samples0333_first {row : SampleRow 6} (h : row ∈ w150D6Samples0333) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0333.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0333, List.all_append, Bool.and_self,
      w150D6Samples0333Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0333_second {row : SampleRow 6} (h : row ∈ w150D6Samples0333) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0333.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0333, List.all_append, Bool.and_self,
      w150D6Samples0333Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0333_third {row : SampleRow 6} (h : row ∈ w150D6Samples0333) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0333.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0333, List.all_append, Bool.and_self,
      w150D6Samples0333Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0333_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0333) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0333.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0333, List.all_append, Bool.and_self,
      w150D6Samples0333Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0333_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0333) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0333.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0333, List.all_append, Bool.and_self,
      w150D6Samples0333Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0334Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8810, 9066, 9578, 11682, 12136, 13528], 18⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 97769320⟩, ⟨92000124, 0⟩, ⟨109750784, 0⟩⟩⟩]

theorem w150D6Samples0334Chunk01_first : w150D6Samples0334Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0334Chunk01_second : w150D6Samples0334Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0334Chunk01_third : w150D6Samples0334Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0334Chunk01_fourth : w150D6Samples0334Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0334Chunk01_fifth : w150D6Samples0334Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0334 : List (SampleRow 6) :=
  w150D6Samples0334Chunk01

theorem w150D6Samples0334_first {row : SampleRow 6} (h : row ∈ w150D6Samples0334) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0334.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0334, List.all_append, Bool.and_self,
      w150D6Samples0334Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0334_second {row : SampleRow 6} (h : row ∈ w150D6Samples0334) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0334.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0334, List.all_append, Bool.and_self,
      w150D6Samples0334Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0334_third {row : SampleRow 6} (h : row ∈ w150D6Samples0334) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0334.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0334, List.all_append, Bool.and_self,
      w150D6Samples0334Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0334_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0334) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0334.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0334, List.all_append, Bool.and_self,
      w150D6Samples0334Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0334_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0334) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0334.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0334, List.all_append, Bool.and_self,
      w150D6Samples0334Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0335Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13748, 13844, 15596, 17580, 18880, 21152], 28⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 96077012⟩, ⟨79111236, 0⟩, ⟨105160184, 0⟩⟩⟩]

theorem w150D6Samples0335Chunk01_first : w150D6Samples0335Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0335Chunk01_second : w150D6Samples0335Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0335Chunk01_third : w150D6Samples0335Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0335Chunk01_fourth : w150D6Samples0335Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0335Chunk01_fifth : w150D6Samples0335Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0335 : List (SampleRow 6) :=
  w150D6Samples0335Chunk01

theorem w150D6Samples0335_first {row : SampleRow 6} (h : row ∈ w150D6Samples0335) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0335.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0335, List.all_append, Bool.and_self,
      w150D6Samples0335Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0335_second {row : SampleRow 6} (h : row ∈ w150D6Samples0335) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0335.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0335, List.all_append, Bool.and_self,
      w150D6Samples0335Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0335_third {row : SampleRow 6} (h : row ∈ w150D6Samples0335) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0335.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0335, List.all_append, Bool.and_self,
      w150D6Samples0335Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0335_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0335) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0335.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0335, List.all_append, Bool.and_self,
      w150D6Samples0335Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0335_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0335) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0335.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0335, List.all_append, Bool.and_self,
      w150D6Samples0335Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0336Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10308, 10364, 10420, 12052, 13488, 15368], 20⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 95230858⟩, ⟨72666792, 0⟩, ⟨102864884, 0⟩⟩⟩]

theorem w150D6Samples0336Chunk01_first : w150D6Samples0336Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0336Chunk01_second : w150D6Samples0336Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0336Chunk01_third : w150D6Samples0336Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0336Chunk01_fourth : w150D6Samples0336Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0336Chunk01_fifth : w150D6Samples0336Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0336 : List (SampleRow 6) :=
  w150D6Samples0336Chunk01

theorem w150D6Samples0336_first {row : SampleRow 6} (h : row ∈ w150D6Samples0336) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0336.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0336, List.all_append, Bool.and_self,
      w150D6Samples0336Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0336_second {row : SampleRow 6} (h : row ∈ w150D6Samples0336) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0336.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0336, List.all_append, Bool.and_self,
      w150D6Samples0336Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0336_third {row : SampleRow 6} (h : row ∈ w150D6Samples0336) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0336.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0336, List.all_append, Bool.and_self,
      w150D6Samples0336Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0336_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0336) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0336.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0336, List.all_append, Bool.and_self,
      w150D6Samples0336Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0336_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0336) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0336.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0336, List.all_append, Bool.and_self,
      w150D6Samples0336Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
