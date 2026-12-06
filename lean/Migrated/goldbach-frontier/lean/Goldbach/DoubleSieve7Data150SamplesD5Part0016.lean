import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0075Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3732, 4056, 4956, 6372, 9684], 8⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨7846122, 0⟩, ⟨4000034, 0⟩, ⟨18859812, 0⟩⟩⟩,
  ⟨⟨![3731, 3830, 4028, 6486, 10725], 8⟩, ⟨⟨0, 32⟩, ⟨0, 16000000⟩, ⟨0, 4307724⟩, ⟨30000034, 0⟩, ⟨43514080, 0⟩⟩⟩,
  ⟨⟨![2343, 2385, 3258, 3972, 6042], 5⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨5538430, 0⟩, ⟨0, 666632⟩, ⟨20462376, 0⟩⟩⟩]

theorem w150D5Samples0075Chunk01_first : w150D5Samples0075Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0075Chunk01_second : w150D5Samples0075Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0075Chunk01_third : w150D5Samples0075Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0075Chunk01_fourth : w150D5Samples0075Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0075Chunk01_fifth : w150D5Samples0075Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0075Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3706, 3793, 3967, 6462, 10872], 8⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 23384642⟩, ⟨34000034, 0⟩, ⟨43514080, 0⟩⟩⟩,
  ⟨⟨![2306, 2345, 2423, 4008, 6918], 5⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 23384642⟩, ⟨34000034, 0⟩, ⟨43514080, 0⟩⟩⟩]

theorem w150D5Samples0075Chunk02_first : w150D5Samples0075Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0075Chunk02_second : w150D5Samples0075Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0075Chunk02_third : w150D5Samples0075Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0075Chunk02_fourth : w150D5Samples0075Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0075Chunk02_fifth : w150D5Samples0075Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0075 : List (SampleRow 5) :=
  w150D5Samples0075Chunk01 ++ w150D5Samples0075Chunk02

theorem w150D5Samples0075_first {row : SampleRow 5} (h : row ∈ w150D5Samples0075) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0075.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0075, List.all_append, Bool.and_self,
      w150D5Samples0075Chunk01_first, w150D5Samples0075Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0075_second {row : SampleRow 5} (h : row ∈ w150D5Samples0075) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0075.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0075, List.all_append, Bool.and_self,
      w150D5Samples0075Chunk01_second, w150D5Samples0075Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0075_third {row : SampleRow 5} (h : row ∈ w150D5Samples0075) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0075.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0075, List.all_append, Bool.and_self,
      w150D5Samples0075Chunk01_third, w150D5Samples0075Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0075_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0075) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0075.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0075, List.all_append, Bool.and_self,
      w150D5Samples0075Chunk01_fourth, w150D5Samples0075Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0075_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0075) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0075.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0075, List.all_append, Bool.and_self,
      w150D5Samples0075Chunk01_fifth, w150D5Samples0075Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0076Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4884, 5460, 5748, 8136, 8172], 9⟩, ⟨⟨15538438, 0⟩, ⟨0, 0⟩, ⟨0, 16307718⟩, ⟨2666702, 0⟩, ⟨37576908, 0⟩⟩⟩,
  ⟨⟨![3840, 4800, 4992, 7248, 7920], 8⟩, ⟨⟨11538438, 0⟩, ⟨0, 0⟩, ⟨7384590, 0⟩, ⟨12000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![5100, 5676, 6408, 9060, 9756], 10⟩, ⟨⟨13538438, 0⟩, ⟨0, 0⟩, ⟨0, 4461564⟩, ⟨7333368, 0⟩, ⟨26423062, 0⟩⟩⟩]

theorem w150D5Samples0076Chunk01_first : w150D5Samples0076Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0076Chunk01_second : w150D5Samples0076Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0076Chunk01_third : w150D5Samples0076Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0076Chunk01_fourth : w150D5Samples0076Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0076Chunk01_fifth : w150D5Samples0076Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0076 : List (SampleRow 5) :=
  w150D5Samples0076Chunk01

theorem w150D5Samples0076_first {row : SampleRow 5} (h : row ∈ w150D5Samples0076) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0076.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0076, List.all_append, Bool.and_self,
      w150D5Samples0076Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0076_second {row : SampleRow 5} (h : row ∈ w150D5Samples0076) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0076.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0076, List.all_append, Bool.and_self,
      w150D5Samples0076Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0076_third {row : SampleRow 5} (h : row ∈ w150D5Samples0076) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0076.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0076, List.all_append, Bool.and_self,
      w150D5Samples0076Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0076_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0076) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0076.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0076, List.all_append, Bool.and_self,
      w150D5Samples0076Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0076_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0076) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0076.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0076, List.all_append, Bool.and_self,
      w150D5Samples0076Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0077Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4422, 5340, 5658, 8136, 8844], 9⟩, ⟨⟨8923054, 0⟩, ⟨0, 0⟩, ⟨5076898, 0⟩, ⟨7333368, 0⟩, ⟨16871780, 0⟩⟩⟩,
  ⟨⟨![4356, 4752, 4950, 7248, 7494], 8⟩, ⟨⟨15538438, 0⟩, ⟨0, 0⟩, ⟨0, 16307718⟩, ⟨2666702, 0⟩, ⟨37576908, 0⟩⟩⟩,
  ⟨⟨![4752, 5328, 5652, 8136, 8532], 9⟩, ⟨⟨10923054, 0⟩, ⟨0, 0⟩, ⟨0, 6769256⟩, ⟨2666702, 0⟩, ⟨28025626, 0⟩⟩⟩]

theorem w150D5Samples0077Chunk01_first : w150D5Samples0077Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0077Chunk01_second : w150D5Samples0077Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0077Chunk01_third : w150D5Samples0077Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0077Chunk01_fourth : w150D5Samples0077Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0077Chunk01_fifth : w150D5Samples0077Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0077 : List (SampleRow 5) :=
  w150D5Samples0077Chunk01

theorem w150D5Samples0077_first {row : SampleRow 5} (h : row ∈ w150D5Samples0077) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0077.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0077, List.all_append, Bool.and_self,
      w150D5Samples0077Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0077_second {row : SampleRow 5} (h : row ∈ w150D5Samples0077) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0077.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0077, List.all_append, Bool.and_self,
      w150D5Samples0077Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0077_third {row : SampleRow 5} (h : row ∈ w150D5Samples0077) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0077.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0077, List.all_append, Bool.and_self,
      w150D5Samples0077Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0077_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0077) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0077.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0077, List.all_append, Bool.and_self,
      w150D5Samples0077Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0077_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0077) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0077.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0077, List.all_append, Bool.and_self,
      w150D5Samples0077Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
