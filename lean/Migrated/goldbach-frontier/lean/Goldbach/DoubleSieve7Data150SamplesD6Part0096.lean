import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0419Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5880, 6360, 7128, 7536, 8136, 8160], 12⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨68000134, 0⟩, ⟨90218756, 0⟩⟩⟩]

theorem w150D6Samples0419Chunk01_first : w150D6Samples0419Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0419Chunk01_second : w150D6Samples0419Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0419Chunk01_third : w150D6Samples0419Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0419Chunk01_fourth : w150D6Samples0419Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0419Chunk01_fifth : w150D6Samples0419Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0419 : List (SampleRow 6) :=
  w150D6Samples0419Chunk01

theorem w150D6Samples0419_first {row : SampleRow 6} (h : row ∈ w150D6Samples0419) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0419.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0419, List.all_append, Bool.and_self,
      w150D6Samples0419Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0419_second {row : SampleRow 6} (h : row ∈ w150D6Samples0419) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0419.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0419, List.all_append, Bool.and_self,
      w150D6Samples0419Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0419_third {row : SampleRow 6} (h : row ∈ w150D6Samples0419) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0419.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0419, List.all_append, Bool.and_self,
      w150D6Samples0419Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0419_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0419) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0419.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0419, List.all_append, Bool.and_self,
      w150D6Samples0419Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0419_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0419) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0419.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0419, List.all_append, Bool.and_self,
      w150D6Samples0419Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0420Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7366, 7916, 8872, 9422, 10164, 10260], 15⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨68000134, 0⟩, ⟨90218756, 0⟩⟩⟩]

theorem w150D6Samples0420Chunk01_first : w150D6Samples0420Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0420Chunk01_second : w150D6Samples0420Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0420Chunk01_third : w150D6Samples0420Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0420Chunk01_fourth : w150D6Samples0420Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0420Chunk01_fifth : w150D6Samples0420Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0420 : List (SampleRow 6) :=
  w150D6Samples0420Chunk01

theorem w150D6Samples0420_first {row : SampleRow 6} (h : row ∈ w150D6Samples0420) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0420.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0420, List.all_append, Bool.and_self,
      w150D6Samples0420Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0420_second {row : SampleRow 6} (h : row ∈ w150D6Samples0420) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0420.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0420, List.all_append, Bool.and_self,
      w150D6Samples0420Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0420_third {row : SampleRow 6} (h : row ∈ w150D6Samples0420) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0420.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0420, List.all_append, Bool.and_self,
      w150D6Samples0420Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0420_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0420) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0420.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0420, List.all_append, Bool.and_self,
      w150D6Samples0420Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0420_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0420) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0420.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0420, List.all_append, Bool.and_self,
      w150D6Samples0420Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0421Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5940, 6336, 7080, 7548, 8136, 8160], 12⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨68000134, 0⟩, ⟨90218756, 0⟩⟩⟩]

theorem w150D6Samples0421Chunk01_first : w150D6Samples0421Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0421Chunk01_second : w150D6Samples0421Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0421Chunk01_third : w150D6Samples0421Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0421Chunk01_fourth : w150D6Samples0421Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0421Chunk01_fifth : w150D6Samples0421Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0421 : List (SampleRow 6) :=
  w150D6Samples0421Chunk01

theorem w150D6Samples0421_first {row : SampleRow 6} (h : row ∈ w150D6Samples0421) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0421.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0421, List.all_append, Bool.and_self,
      w150D6Samples0421Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0421_second {row : SampleRow 6} (h : row ∈ w150D6Samples0421) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0421.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0421, List.all_append, Bool.and_self,
      w150D6Samples0421Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0421_third {row : SampleRow 6} (h : row ∈ w150D6Samples0421) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0421.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0421, List.all_append, Bool.and_self,
      w150D6Samples0421Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0421_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0421) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0421.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0421, List.all_append, Bool.and_self,
      w150D6Samples0421Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0421_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0421) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0421.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0421, List.all_append, Bool.and_self,
      w150D6Samples0421Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0422Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5062, 5094, 6082, 6114, 6776, 6872], 10⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨68000134, 0⟩, ⟨90218756, 0⟩⟩⟩]

theorem w150D6Samples0422Chunk01_first : w150D6Samples0422Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0422Chunk01_second : w150D6Samples0422Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0422Chunk01_third : w150D6Samples0422Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0422Chunk01_fourth : w150D6Samples0422Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0422Chunk01_fifth : w150D6Samples0422Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0422Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3332, 3348, 3356, 3372, 4064, 4128], 6⟩, ⟨⟨0, 184923166⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨68000134, 0⟩, ⟨90218756, 0⟩⟩⟩]

theorem w150D6Samples0422Chunk02_first : w150D6Samples0422Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0422Chunk02_second : w150D6Samples0422Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0422Chunk02_third : w150D6Samples0422Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0422Chunk02_fourth : w150D6Samples0422Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0422Chunk02_fifth : w150D6Samples0422Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0422 : List (SampleRow 6) :=
  w150D6Samples0422Chunk01 ++ w150D6Samples0422Chunk02

theorem w150D6Samples0422_first {row : SampleRow 6} (h : row ∈ w150D6Samples0422) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0422.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0422, List.all_append, Bool.and_self,
      w150D6Samples0422Chunk01_first, w150D6Samples0422Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0422_second {row : SampleRow 6} (h : row ∈ w150D6Samples0422) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0422.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0422, List.all_append, Bool.and_self,
      w150D6Samples0422Chunk01_second, w150D6Samples0422Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0422_third {row : SampleRow 6} (h : row ∈ w150D6Samples0422) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0422.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0422, List.all_append, Bool.and_self,
      w150D6Samples0422Chunk01_third, w150D6Samples0422Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0422_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0422) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0422.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0422, List.all_append, Bool.and_self,
      w150D6Samples0422Chunk01_fourth, w150D6Samples0422Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0422_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0422) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0422.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0422, List.all_append, Bool.and_self,
      w150D6Samples0422Chunk01_fifth, w150D6Samples0422Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
