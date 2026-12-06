import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0075Chunk01 : List (SampleRow 7) := [
  ⟨⟨![5523, 5761, 5829, 6016, 6373, 6577, 7121], 12⟩, ⟨⟨0, 305692626⟩, ⟨0, 384000000⟩, ⟨0, 135538712⟩, ⟨703333654, 0⟩, ⟨219893372, 0⟩⟩⟩]

theorem w150D7Samples0075Chunk01_first : w150D7Samples0075Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0075Chunk01_second : w150D7Samples0075Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0075Chunk01_third : w150D7Samples0075Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0075Chunk01_fourth : w150D7Samples0075Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0075Chunk01_fifth : w150D7Samples0075Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0075Chunk02 : List (SampleRow 7) := [
  ⟨⟨![5050, 5339, 5407, 5441, 5781, 5985, 6597], 11⟩, ⟨⟨0, 305692626⟩, ⟨0, 384000000⟩, ⟨0, 135538712⟩, ⟨703333654, 0⟩, ⟨219893372, 0⟩⟩⟩]

theorem w150D7Samples0075Chunk02_first : w150D7Samples0075Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0075Chunk02_second : w150D7Samples0075Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0075Chunk02_third : w150D7Samples0075Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0075Chunk02_fourth : w150D7Samples0075Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0075Chunk02_fifth : w150D7Samples0075Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0075 : List (SampleRow 7) :=
  w150D7Samples0075Chunk01 ++ w150D7Samples0075Chunk02

theorem w150D7Samples0075_first {row : SampleRow 7} (h : row ∈ w150D7Samples0075) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0075.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0075, List.all_append, Bool.and_self,
      w150D7Samples0075Chunk01_first, w150D7Samples0075Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0075_second {row : SampleRow 7} (h : row ∈ w150D7Samples0075) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0075.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0075, List.all_append, Bool.and_self,
      w150D7Samples0075Chunk01_second, w150D7Samples0075Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0075_third {row : SampleRow 7} (h : row ∈ w150D7Samples0075) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0075.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0075, List.all_append, Bool.and_self,
      w150D7Samples0075Chunk01_third, w150D7Samples0075Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0075_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0075) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0075.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0075, List.all_append, Bool.and_self,
      w150D7Samples0075Chunk01_fourth, w150D7Samples0075Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0075_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0075) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0075.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0075, List.all_append, Bool.and_self,
      w150D7Samples0075Chunk01_fifth, w150D7Samples0075Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0076Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6639, 6673, 6724, 6826, 7608, 7812, 8118], 14⟩, ⟨⟨0, 280846472⟩, ⟨0, 336000000⟩, ⟨0, 108564352⟩, ⟨690000320, 0⟩, ⟨197099784, 0⟩⟩⟩]

theorem w150D7Samples0076Chunk01_first : w150D7Samples0076Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0076Chunk01_second : w150D7Samples0076Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0076Chunk01_third : w150D7Samples0076Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0076Chunk01_fourth : w150D7Samples0076Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0076Chunk01_fifth : w150D7Samples0076Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0076 : List (SampleRow 7) :=
  w150D7Samples0076Chunk01

theorem w150D7Samples0076_first {row : SampleRow 7} (h : row ∈ w150D7Samples0076) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0076.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0076, List.all_append, Bool.and_self,
      w150D7Samples0076Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0076_second {row : SampleRow 7} (h : row ∈ w150D7Samples0076) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0076.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0076, List.all_append, Bool.and_self,
      w150D7Samples0076Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0076_third {row : SampleRow 7} (h : row ∈ w150D7Samples0076) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0076.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0076, List.all_append, Bool.and_self,
      w150D7Samples0076Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0076_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0076) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0076.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0076, List.all_append, Bool.and_self,
      w150D7Samples0076Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0076_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0076) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0076.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0076, List.all_append, Bool.and_self,
      w150D7Samples0076Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0077Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8109, 8143, 8211, 8636, 8823, 9027, 10251], 17⟩, ⟨⟨0, 305692626⟩, ⟨0, 384000000⟩, ⟨0, 135538712⟩, ⟨703333654, 0⟩, ⟨219893372, 0⟩⟩⟩]

theorem w150D7Samples0077Chunk01_first : w150D7Samples0077Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0077Chunk01_second : w150D7Samples0077Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0077Chunk01_third : w150D7Samples0077Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0077Chunk01_fourth : w150D7Samples0077Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0077Chunk01_fifth : w150D7Samples0077Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0077 : List (SampleRow 7) :=
  w150D7Samples0077Chunk01

theorem w150D7Samples0077_first {row : SampleRow 7} (h : row ∈ w150D7Samples0077) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0077.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0077, List.all_append, Bool.and_self,
      w150D7Samples0077Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0077_second {row : SampleRow 7} (h : row ∈ w150D7Samples0077) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0077.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0077, List.all_append, Bool.and_self,
      w150D7Samples0077Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0077_third {row : SampleRow 7} (h : row ∈ w150D7Samples0077) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0077.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0077, List.all_append, Bool.and_self,
      w150D7Samples0077Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0077_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0077) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0077.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0077, List.all_append, Bool.and_self,
      w150D7Samples0077Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0077_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0077) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0077.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0077, List.all_append, Bool.and_self,
      w150D7Samples0077Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
