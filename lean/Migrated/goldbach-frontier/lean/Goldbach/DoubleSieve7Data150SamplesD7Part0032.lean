import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0078Chunk01 : List (SampleRow 7) := [
  ⟨⟨![4679, 4713, 4781, 5104, 5257, 5461, 6005], 10⟩, ⟨⟨0, 280846472⟩, ⟨0, 336000000⟩, ⟨0, 108564352⟩, ⟨690000320, 0⟩, ⟨197099784, 0⟩⟩⟩]

theorem w150D7Samples0078Chunk01_first : w150D7Samples0078Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0078Chunk01_second : w150D7Samples0078Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0078Chunk01_third : w150D7Samples0078Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0078Chunk01_fourth : w150D7Samples0078Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0078Chunk01_fifth : w150D7Samples0078Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0078Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6166, 6251, 6319, 6557, 6693, 6897, 7917], 13⟩, ⟨⟨0, 280846472⟩, ⟨0, 336000000⟩, ⟨0, 108564352⟩, ⟨690000320, 0⟩, ⟨197099784, 0⟩⟩⟩]

theorem w150D7Samples0078Chunk02_first : w150D7Samples0078Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0078Chunk02_second : w150D7Samples0078Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0078Chunk02_third : w150D7Samples0078Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0078Chunk02_fourth : w150D7Samples0078Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0078Chunk02_fifth : w150D7Samples0078Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0078 : List (SampleRow 7) :=
  w150D7Samples0078Chunk01 ++ w150D7Samples0078Chunk02

theorem w150D7Samples0078_first {row : SampleRow 7} (h : row ∈ w150D7Samples0078) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0078.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0078, List.all_append, Bool.and_self,
      w150D7Samples0078Chunk01_first, w150D7Samples0078Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0078_second {row : SampleRow 7} (h : row ∈ w150D7Samples0078) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0078.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0078, List.all_append, Bool.and_self,
      w150D7Samples0078Chunk01_second, w150D7Samples0078Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0078_third {row : SampleRow 7} (h : row ∈ w150D7Samples0078) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0078.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0078, List.all_append, Bool.and_self,
      w150D7Samples0078Chunk01_third, w150D7Samples0078Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0078_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0078) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0078.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0078, List.all_append, Bool.and_self,
      w150D7Samples0078Chunk01_fourth, w150D7Samples0078Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0078_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0078) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0078.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0078, List.all_append, Bool.and_self,
      w150D7Samples0078Chunk01_fifth, w150D7Samples0078Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0079Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6673, 6724, 6843, 7047, 7183, 7387, 8543], 14⟩, ⟨⟨0, 256000318⟩, ⟨0, 288000000⟩, ⟨0, 81589992⟩, ⟨676666986, 0⟩, ⟨174306196, 0⟩⟩⟩]

theorem w150D7Samples0079Chunk01_first : w150D7Samples0079Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0079Chunk01_second : w150D7Samples0079Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0079Chunk01_third : w150D7Samples0079Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0079Chunk01_fourth : w150D7Samples0079Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0079Chunk01_fifth : w150D7Samples0079Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0079Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8701, 8752, 8803, 9007, 9143, 9347, 11047], 18⟩, ⟨⟨0, 231154164⟩, ⟨0, 240000000⟩, ⟨0, 54615632⟩, ⟨663333652, 0⟩, ⟨151512608, 0⟩⟩⟩]

theorem w150D7Samples0079Chunk02_first : w150D7Samples0079Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0079Chunk02_second : w150D7Samples0079Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0079Chunk02_third : w150D7Samples0079Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0079Chunk02_fourth : w150D7Samples0079Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0079Chunk02_fifth : w150D7Samples0079Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0079 : List (SampleRow 7) :=
  w150D7Samples0079Chunk01 ++ w150D7Samples0079Chunk02

theorem w150D7Samples0079_first {row : SampleRow 7} (h : row ∈ w150D7Samples0079) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0079.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0079, List.all_append, Bool.and_self,
      w150D7Samples0079Chunk01_first, w150D7Samples0079Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0079_second {row : SampleRow 7} (h : row ∈ w150D7Samples0079) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0079.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0079, List.all_append, Bool.and_self,
      w150D7Samples0079Chunk01_second, w150D7Samples0079Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0079_third {row : SampleRow 7} (h : row ∈ w150D7Samples0079) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0079.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0079, List.all_append, Bool.and_self,
      w150D7Samples0079Chunk01_third, w150D7Samples0079Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0079_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0079) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0079.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0079, List.all_append, Bool.and_self,
      w150D7Samples0079Chunk01_fourth, w150D7Samples0079Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0079_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0079) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0079.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0079, List.all_append, Bool.and_self,
      w150D7Samples0079Chunk01_fifth, w150D7Samples0079Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
