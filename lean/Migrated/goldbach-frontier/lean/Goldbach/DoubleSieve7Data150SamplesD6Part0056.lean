import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0212Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6678, 6774, 6834, 6930, 7956, 8028], 12⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨10666714, 0⟩, ⟨115065334, 0⟩⟩⟩]

theorem w150D6Samples0212Chunk01_first : w150D6Samples0212Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0212Chunk01_second : w150D6Samples0212Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0212Chunk01_third : w150D6Samples0212Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0212Chunk01_fourth : w150D6Samples0212Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0212Chunk01_fifth : w150D6Samples0212Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0212 : List (SampleRow 6) :=
  w150D6Samples0212Chunk01

theorem w150D6Samples0212_first {row : SampleRow 6} (h : row ∈ w150D6Samples0212) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0212.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0212, List.all_append, Bool.and_self,
      w150D6Samples0212Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0212_second {row : SampleRow 6} (h : row ∈ w150D6Samples0212) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0212.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0212, List.all_append, Bool.and_self,
      w150D6Samples0212Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0212_third {row : SampleRow 6} (h : row ∈ w150D6Samples0212) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0212.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0212, List.all_append, Bool.and_self,
      w150D6Samples0212Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0212_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0212) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0212.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0212, List.all_append, Bool.and_self,
      w150D6Samples0212Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0212_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0212) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0212.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0212, List.all_append, Bool.and_self,
      w150D6Samples0212Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0213Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6696, 6744, 6792, 6984, 7968, 8016], 12⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨10666714, 0⟩, ⟨115065334, 0⟩⟩⟩]

theorem w150D6Samples0213Chunk01_first : w150D6Samples0213Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0213Chunk01_second : w150D6Samples0213Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0213Chunk01_third : w150D6Samples0213Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0213Chunk01_fourth : w150D6Samples0213Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0213Chunk01_fifth : w150D6Samples0213Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0213 : List (SampleRow 6) :=
  w150D6Samples0213Chunk01

theorem w150D6Samples0213_first {row : SampleRow 6} (h : row ∈ w150D6Samples0213) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0213.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0213, List.all_append, Bool.and_self,
      w150D6Samples0213Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0213_second {row : SampleRow 6} (h : row ∈ w150D6Samples0213) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0213.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0213, List.all_append, Bool.and_self,
      w150D6Samples0213Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0213_third {row : SampleRow 6} (h : row ∈ w150D6Samples0213) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0213.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0213, List.all_append, Bool.and_self,
      w150D6Samples0213Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0213_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0213) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0213.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0213, List.all_append, Bool.and_self,
      w150D6Samples0213Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0213_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0213) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0213.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0213, List.all_append, Bool.and_self,
      w150D6Samples0213Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0214Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5604, 5628, 5712, 5736, 6624, 6696], 10⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨10666714, 0⟩, ⟨115065334, 0⟩⟩⟩]

theorem w150D6Samples0214Chunk01_first : w150D6Samples0214Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0214Chunk01_second : w150D6Samples0214Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0214Chunk01_third : w150D6Samples0214Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0214Chunk01_fourth : w150D6Samples0214Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0214Chunk01_fifth : w150D6Samples0214Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0214Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3387, 3399, 3405, 3417, 3972, 4020], 6⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨10666714, 0⟩, ⟨115065334, 0⟩⟩⟩]

theorem w150D6Samples0214Chunk02_first : w150D6Samples0214Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0214Chunk02_second : w150D6Samples0214Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0214Chunk02_third : w150D6Samples0214Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0214Chunk02_fourth : w150D6Samples0214Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0214Chunk02_fifth : w150D6Samples0214Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0214 : List (SampleRow 6) :=
  w150D6Samples0214Chunk01 ++ w150D6Samples0214Chunk02

theorem w150D6Samples0214_first {row : SampleRow 6} (h : row ∈ w150D6Samples0214) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0214.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0214, List.all_append, Bool.and_self,
      w150D6Samples0214Chunk01_first, w150D6Samples0214Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0214_second {row : SampleRow 6} (h : row ∈ w150D6Samples0214) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0214.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0214, List.all_append, Bool.and_self,
      w150D6Samples0214Chunk01_second, w150D6Samples0214Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0214_third {row : SampleRow 6} (h : row ∈ w150D6Samples0214) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0214.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0214, List.all_append, Bool.and_self,
      w150D6Samples0214Chunk01_third, w150D6Samples0214Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0214_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0214) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0214.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0214, List.all_append, Bool.and_self,
      w150D6Samples0214Chunk01_fourth, w150D6Samples0214Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0214_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0214) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0214.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0214, List.all_append, Bool.and_self,
      w150D6Samples0214Chunk01_fifth, w150D6Samples0214Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0215Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9180, 11192, 12192, 12692, 13260, 13484], 20⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 96307792⟩, ⟨216000078, 0⟩, ⟨258203134, 0⟩⟩⟩]

theorem w150D6Samples0215Chunk01_first : w150D6Samples0215Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0215Chunk01_second : w150D6Samples0215Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0215Chunk01_third : w150D6Samples0215Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0215Chunk01_fourth : w150D6Samples0215Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0215Chunk01_fifth : w150D6Samples0215Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0215 : List (SampleRow 6) :=
  w150D6Samples0215Chunk01

theorem w150D6Samples0215_first {row : SampleRow 6} (h : row ∈ w150D6Samples0215) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0215.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0215, List.all_append, Bool.and_self,
      w150D6Samples0215Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0215_second {row : SampleRow 6} (h : row ∈ w150D6Samples0215) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0215.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0215, List.all_append, Bool.and_self,
      w150D6Samples0215Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0215_third {row : SampleRow 6} (h : row ∈ w150D6Samples0215) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0215.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0215, List.all_append, Bool.and_self,
      w150D6Samples0215Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0215_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0215) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0215.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0215, List.all_append, Bool.and_self,
      w150D6Samples0215Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0215_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0215) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0215.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0215, List.all_append, Bool.and_self,
      w150D6Samples0215Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0216Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9988, 11778, 12622, 13044, 14004, 14164], 21⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 91077022⟩, ⟨82666744, 0⟩, ⟨98647364, 0⟩⟩⟩]

theorem w150D6Samples0216Chunk01_first : w150D6Samples0216Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0216Chunk01_second : w150D6Samples0216Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0216Chunk01_third : w150D6Samples0216Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0216Chunk01_fourth : w150D6Samples0216Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0216Chunk01_fifth : w150D6Samples0216Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0216 : List (SampleRow 6) :=
  w150D6Samples0216Chunk01

theorem w150D6Samples0216_first {row : SampleRow 6} (h : row ∈ w150D6Samples0216) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0216.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0216, List.all_append, Bool.and_self,
      w150D6Samples0216Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0216_second {row : SampleRow 6} (h : row ∈ w150D6Samples0216) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0216.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0216, List.all_append, Bool.and_self,
      w150D6Samples0216Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0216_third {row : SampleRow 6} (h : row ∈ w150D6Samples0216) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0216.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0216, List.all_append, Bool.and_self,
      w150D6Samples0216Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0216_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0216) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0216.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0216, List.all_append, Bool.and_self,
      w150D6Samples0216Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0216_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0216) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0216.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0216, List.all_append, Bool.and_self,
      w150D6Samples0216Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
