import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0066Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8463, 8701, 8769, 9160, 9415, 9823, 10469], 18⟩, ⟨⟨0, 292615706⟩, ⟨0, 384000000⟩, ⟨0, 124000252⟩, ⟨726666984, 0⟩, ⟨211880552, 0⟩⟩⟩]

theorem w150D7Samples0066Chunk01_first : w150D7Samples0066Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0066Chunk01_second : w150D7Samples0066Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0066Chunk01_third : w150D7Samples0066Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0066Chunk01_fourth : w150D7Samples0066Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0066Chunk01_fifth : w150D7Samples0066Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0066Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7078, 7367, 7435, 7469, 7707, 8115, 8829], 15⟩, ⟨⟨0, 292615706⟩, ⟨0, 384000000⟩, ⟨0, 124000252⟩, ⟨726666984, 0⟩, ⟨211880552, 0⟩⟩⟩]

theorem w150D7Samples0066Chunk02_first : w150D7Samples0066Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0066Chunk02_second : w150D7Samples0066Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0066Chunk02_third : w150D7Samples0066Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0066Chunk02_fourth : w150D7Samples0066Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0066Chunk02_fifth : w150D7Samples0066Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0066 : List (SampleRow 7) :=
  w150D7Samples0066Chunk01 ++ w150D7Samples0066Chunk02

theorem w150D7Samples0066_first {row : SampleRow 7} (h : row ∈ w150D7Samples0066) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0066.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0066, List.all_append, Bool.and_self,
      w150D7Samples0066Chunk01_first, w150D7Samples0066Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0066_second {row : SampleRow 7} (h : row ∈ w150D7Samples0066) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0066.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0066, List.all_append, Bool.and_self,
      w150D7Samples0066Chunk01_second, w150D7Samples0066Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0066_third {row : SampleRow 7} (h : row ∈ w150D7Samples0066) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0066.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0066, List.all_append, Bool.and_self,
      w150D7Samples0066Chunk01_third, w150D7Samples0066Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0066_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0066) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0066.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0066, List.all_append, Bool.and_self,
      w150D7Samples0066Chunk01_fourth, w150D7Samples0066Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0066_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0066) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0066.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0066, List.all_append, Bool.and_self,
      w150D7Samples0066Chunk01_fifth, w150D7Samples0066Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0067Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6673, 6707, 6758, 6860, 7574, 7812, 8016], 14⟩, ⟨⟨0, 267769552⟩, ⟨0, 336000000⟩, ⟨0, 97025892⟩, ⟨713333650, 0⟩, ⟨189086964, 0⟩⟩⟩]

theorem w150D7Samples0067Chunk01_first : w150D7Samples0067Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0067Chunk01_second : w150D7Samples0067Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0067Chunk01_third : w150D7Samples0067Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0067Chunk01_fourth : w150D7Samples0067Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0067Chunk01_fifth : w150D7Samples0067Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0067 : List (SampleRow 7) :=
  w150D7Samples0067Chunk01

theorem w150D7Samples0067_first {row : SampleRow 7} (h : row ∈ w150D7Samples0067) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0067.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0067, List.all_append, Bool.and_self,
      w150D7Samples0067Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0067_second {row : SampleRow 7} (h : row ∈ w150D7Samples0067) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0067.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0067, List.all_append, Bool.and_self,
      w150D7Samples0067Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0067_third {row : SampleRow 7} (h : row ∈ w150D7Samples0067) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0067.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0067, List.all_append, Bool.and_self,
      w150D7Samples0067Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0067_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0067) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0067.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0067, List.all_append, Bool.and_self,
      w150D7Samples0067Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0067_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0067) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0067.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0067, List.all_append, Bool.and_self,
      w150D7Samples0067Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0068Chunk01 : List (SampleRow 7) := [
  ⟨⟨![13533, 13567, 13635, 14264, 14349, 14961, 16491], 28⟩, ⟨⟨0, 292615706⟩, ⟨0, 384000000⟩, ⟨0, 124000252⟩, ⟨726666984, 0⟩, ⟨211880552, 0⟩⟩⟩]

theorem w150D7Samples0068Chunk01_first : w150D7Samples0068Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0068Chunk01_second : w150D7Samples0068Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0068Chunk01_third : w150D7Samples0068Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0068Chunk01_fourth : w150D7Samples0068Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0068Chunk01_fifth : w150D7Samples0068Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0068 : List (SampleRow 7) :=
  w150D7Samples0068Chunk01

theorem w150D7Samples0068_first {row : SampleRow 7} (h : row ∈ w150D7Samples0068) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0068.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0068, List.all_append, Bool.and_self,
      w150D7Samples0068Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0068_second {row : SampleRow 7} (h : row ∈ w150D7Samples0068) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0068.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0068, List.all_append, Bool.and_self,
      w150D7Samples0068Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0068_third {row : SampleRow 7} (h : row ∈ w150D7Samples0068) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0068.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0068, List.all_append, Bool.and_self,
      w150D7Samples0068Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0068_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0068) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0068.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0068, List.all_append, Bool.and_self,
      w150D7Samples0068Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0068_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0068) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0068.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0068, List.all_append, Bool.and_self,
      w150D7Samples0068Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
