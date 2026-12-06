import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0458Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2787, 2957, 3059, 3110, 4818, 4869], 6⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 91487278⟩, ⟨164000100, 0⟩, ⟨91487124, 0⟩⟩⟩]

theorem w150D6Samples0458Chunk01_first : w150D6Samples0458Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk01_second : w150D6Samples0458Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk01_third : w150D6Samples0458Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk01_fourth : w150D6Samples0458Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk01_fifth : w150D6Samples0458Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0458Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2787, 2889, 2991, 3144, 4818, 4971], 6⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 91487278⟩, ⟨164000100, 0⟩, ⟨91487124, 0⟩⟩⟩]

theorem w150D6Samples0458Chunk02_first : w150D6Samples0458Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk02_second : w150D6Samples0458Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk02_third : w150D6Samples0458Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk02_fourth : w150D6Samples0458Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk02_fifth : w150D6Samples0458Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0458Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2787, 2838, 2940, 3297, 4818, 4920], 6⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 91487278⟩, ⟨164000100, 0⟩, ⟨91487124, 0⟩⟩⟩]

theorem w150D6Samples0458Chunk03_first : w150D6Samples0458Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk03_second : w150D6Samples0458Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk03_third : w150D6Samples0458Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk03_fourth : w150D6Samples0458Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk03_fifth : w150D6Samples0458Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0458Chunk04 : List (SampleRow 6) := [
  ⟨⟨![2787, 2838, 2991, 3093, 4818, 5073], 6⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 91487278⟩, ⟨164000100, 0⟩, ⟨91487124, 0⟩⟩⟩]

theorem w150D6Samples0458Chunk04_first : w150D6Samples0458Chunk04.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk04_second : w150D6Samples0458Chunk04.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk04_third : w150D6Samples0458Chunk04.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk04_fourth : w150D6Samples0458Chunk04.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0458Chunk04_fifth : w150D6Samples0458Chunk04.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0458 : List (SampleRow 6) :=
  w150D6Samples0458Chunk01 ++ w150D6Samples0458Chunk02 ++ w150D6Samples0458Chunk03 ++ w150D6Samples0458Chunk04

theorem w150D6Samples0458_first {row : SampleRow 6} (h : row ∈ w150D6Samples0458) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0458.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0458, List.all_append, Bool.and_self,
      w150D6Samples0458Chunk01_first, w150D6Samples0458Chunk02_first, w150D6Samples0458Chunk03_first, w150D6Samples0458Chunk04_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0458_second {row : SampleRow 6} (h : row ∈ w150D6Samples0458) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0458.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0458, List.all_append, Bool.and_self,
      w150D6Samples0458Chunk01_second, w150D6Samples0458Chunk02_second, w150D6Samples0458Chunk03_second, w150D6Samples0458Chunk04_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0458_third {row : SampleRow 6} (h : row ∈ w150D6Samples0458) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0458.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0458, List.all_append, Bool.and_self,
      w150D6Samples0458Chunk01_third, w150D6Samples0458Chunk02_third, w150D6Samples0458Chunk03_third, w150D6Samples0458Chunk04_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0458_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0458) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0458.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0458, List.all_append, Bool.and_self,
      w150D6Samples0458Chunk01_fourth, w150D6Samples0458Chunk02_fourth, w150D6Samples0458Chunk03_fourth, w150D6Samples0458Chunk04_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0458_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0458) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0458.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0458, List.all_append, Bool.and_self,
      w150D6Samples0458Chunk01_fifth, w150D6Samples0458Chunk02_fifth, w150D6Samples0458Chunk03_fifth, w150D6Samples0458Chunk04_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0459Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5112, 5193, 5289, 5481, 8838, 9687], 11⟩, ⟨⟨0, 146077024⟩, ⟨0, 192000000⟩, ⟨0, 91487278⟩, ⟨164000100, 0⟩, ⟨91487124, 0⟩⟩⟩]

theorem w150D6Samples0459Chunk01_first : w150D6Samples0459Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0459Chunk01_second : w150D6Samples0459Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0459Chunk01_third : w150D6Samples0459Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0459Chunk01_fourth : w150D6Samples0459Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0459Chunk01_fifth : w150D6Samples0459Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0459Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5556, 5612, 5696, 5864, 9600, 10872], 12⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 49025726⟩, ⟨132000100, 0⟩, ⟨91487124, 0⟩⟩⟩]

theorem w150D6Samples0459Chunk02_first : w150D6Samples0459Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0459Chunk02_second : w150D6Samples0459Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0459Chunk02_third : w150D6Samples0459Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0459Chunk02_fourth : w150D6Samples0459Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0459Chunk02_fifth : w150D6Samples0459Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0459 : List (SampleRow 6) :=
  w150D6Samples0459Chunk01 ++ w150D6Samples0459Chunk02

theorem w150D6Samples0459_first {row : SampleRow 6} (h : row ∈ w150D6Samples0459) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0459.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0459, List.all_append, Bool.and_self,
      w150D6Samples0459Chunk01_first, w150D6Samples0459Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0459_second {row : SampleRow 6} (h : row ∈ w150D6Samples0459) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0459.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0459, List.all_append, Bool.and_self,
      w150D6Samples0459Chunk01_second, w150D6Samples0459Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0459_third {row : SampleRow 6} (h : row ∈ w150D6Samples0459) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0459.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0459, List.all_append, Bool.and_self,
      w150D6Samples0459Chunk01_third, w150D6Samples0459Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0459_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0459) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0459.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0459, List.all_append, Bool.and_self,
      w150D6Samples0459Chunk01_fourth, w150D6Samples0459Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0459_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0459) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0459.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0459, List.all_append, Bool.and_self,
      w150D6Samples0459Chunk01_fifth, w150D6Samples0459Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
