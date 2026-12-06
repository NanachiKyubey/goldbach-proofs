import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0084Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7044, 7299, 7350, 7418, 7520, 7724, 9645], 15⟩, ⟨⟨0, 270384924⟩, ⟨0, 240000000⟩, ⟨0, 89231012⟩, ⟨593333662, 0⟩, ⟨175551068, 0⟩⟩⟩]

theorem w150D7Samples0084Chunk01_first : w150D7Samples0084Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0084Chunk01_second : w150D7Samples0084Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0084Chunk01_third : w150D7Samples0084Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0084Chunk01_fourth : w150D7Samples0084Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0084Chunk01_fifth : w150D7Samples0084Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0084Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7078, 7282, 7333, 7401, 7503, 7707, 9696], 15⟩, ⟨⟨0, 283461844⟩, ⟨0, 240000000⟩, ⟨0, 100769472⟩, ⟨570000332, 0⟩, ⟨183563888, 0⟩⟩⟩]

theorem w150D7Samples0084Chunk02_first : w150D7Samples0084Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0084Chunk02_second : w150D7Samples0084Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0084Chunk02_third : w150D7Samples0084Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0084Chunk02_fourth : w150D7Samples0084Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0084Chunk02_fifth : w150D7Samples0084Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0084 : List (SampleRow 7) :=
  w150D7Samples0084Chunk01 ++ w150D7Samples0084Chunk02

theorem w150D7Samples0084_first {row : SampleRow 7} (h : row ∈ w150D7Samples0084) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0084.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0084, List.all_append, Bool.and_self,
      w150D7Samples0084Chunk01_first, w150D7Samples0084Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0084_second {row : SampleRow 7} (h : row ∈ w150D7Samples0084) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0084.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0084, List.all_append, Bool.and_self,
      w150D7Samples0084Chunk01_second, w150D7Samples0084Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0084_third {row : SampleRow 7} (h : row ∈ w150D7Samples0084) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0084.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0084, List.all_append, Bool.and_self,
      w150D7Samples0084Chunk01_third, w150D7Samples0084Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0084_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0084) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0084.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0084, List.all_append, Bool.and_self,
      w150D7Samples0084Chunk01_fourth, w150D7Samples0084Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0084_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0084) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0084.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0084, List.all_append, Bool.and_self,
      w150D7Samples0084Chunk01_fifth, w150D7Samples0084Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0085Chunk01 : List (SampleRow 7) := [
  ⟨⟨![9186, 9582, 9681, 9813, 10011, 10407, 13320], 20⟩, ⟨⟨0, 322692592⟩, ⟨0, 240000000⟩, ⟨0, 140000232⟩, ⟨570000250, 0⟩, ⟨197358800, 0⟩⟩⟩]

theorem w150D7Samples0085Chunk01_first : w150D7Samples0085Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0085Chunk01_second : w150D7Samples0085Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0085Chunk01_third : w150D7Samples0085Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0085Chunk01_fourth : w150D7Samples0085Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0085Chunk01_fifth : w150D7Samples0085Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0085 : List (SampleRow 7) :=
  w150D7Samples0085Chunk01

theorem w150D7Samples0085_first {row : SampleRow 7} (h : row ∈ w150D7Samples0085) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0085.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0085, List.all_append, Bool.and_self,
      w150D7Samples0085Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0085_second {row : SampleRow 7} (h : row ∈ w150D7Samples0085) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0085.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0085, List.all_append, Bool.and_self,
      w150D7Samples0085Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0085_third {row : SampleRow 7} (h : row ∈ w150D7Samples0085) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0085.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0085, List.all_append, Bool.and_self,
      w150D7Samples0085Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0085_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0085) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0085.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0085, List.all_append, Bool.and_self,
      w150D7Samples0085Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0085_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0085) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0085.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0085, List.all_append, Bool.and_self,
      w150D7Samples0085Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0086Chunk01 : List (SampleRow 7) := [
  ⟨⟨![11070, 11450, 11545, 11797, 11987, 12367, 16184], 24⟩, ⟨⟨0, 322692592⟩, ⟨0, 240000000⟩, ⟨0, 140000232⟩, ⟨570000312, 0⟩, ⟨196416438, 0⟩⟩⟩]

theorem w150D7Samples0086Chunk01_first : w150D7Samples0086Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0086Chunk01_second : w150D7Samples0086Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0086Chunk01_third : w150D7Samples0086Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0086Chunk01_fourth : w150D7Samples0086Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0086Chunk01_fifth : w150D7Samples0086Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0086 : List (SampleRow 7) :=
  w150D7Samples0086Chunk01

theorem w150D7Samples0086_first {row : SampleRow 7} (h : row ∈ w150D7Samples0086) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0086.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0086, List.all_append, Bool.and_self,
      w150D7Samples0086Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0086_second {row : SampleRow 7} (h : row ∈ w150D7Samples0086) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0086.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0086, List.all_append, Bool.and_self,
      w150D7Samples0086Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0086_third {row : SampleRow 7} (h : row ∈ w150D7Samples0086) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0086.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0086, List.all_append, Bool.and_self,
      w150D7Samples0086Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0086_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0086) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0086.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0086, List.all_append, Bool.and_self,
      w150D7Samples0086Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0086_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0086) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0086.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0086, List.all_append, Bool.and_self,
      w150D7Samples0086Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
