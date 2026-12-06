import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0377Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9316, 9836, 10228, 11012, 13488, 18120], 20⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 35179574⟩, ⟨144000104, 0⟩, ⟨80802486, 0⟩⟩⟩]

theorem w150D6Samples0377Chunk01_first : w150D6Samples0377Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0377Chunk01_second : w150D6Samples0377Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0377Chunk01_third : w150D6Samples0377Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0377Chunk01_fourth : w150D6Samples0377Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0377Chunk01_fifth : w150D6Samples0377Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0377 : List (SampleRow 6) :=
  w150D6Samples0377Chunk01

theorem w150D6Samples0377_first {row : SampleRow 6} (h : row ∈ w150D6Samples0377) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0377.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0377, List.all_append, Bool.and_self,
      w150D6Samples0377Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0377_second {row : SampleRow 6} (h : row ∈ w150D6Samples0377) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0377.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0377, List.all_append, Bool.and_self,
      w150D6Samples0377Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0377_third {row : SampleRow 6} (h : row ∈ w150D6Samples0377) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0377.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0377, List.all_append, Bool.and_self,
      w150D6Samples0377Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0377_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0377) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0377.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0377, List.all_append, Bool.and_self,
      w150D6Samples0377Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0377_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0377) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0377.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0377, List.all_append, Bool.and_self,
      w150D6Samples0377Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0378Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10215, 10583, 10861, 11417, 14836, 21288], 22⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 35179574⟩, ⟨144000104, 0⟩, ⟨80802486, 0⟩⟩⟩]

theorem w150D6Samples0378Chunk01_first : w150D6Samples0378Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0378Chunk01_second : w150D6Samples0378Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0378Chunk01_third : w150D6Samples0378Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0378Chunk01_fourth : w150D6Samples0378Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0378Chunk01_fifth : w150D6Samples0378Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0378 : List (SampleRow 6) :=
  w150D6Samples0378Chunk01

theorem w150D6Samples0378_first {row : SampleRow 6} (h : row ∈ w150D6Samples0378) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0378.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0378, List.all_append, Bool.and_self,
      w150D6Samples0378Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0378_second {row : SampleRow 6} (h : row ∈ w150D6Samples0378) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0378.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0378, List.all_append, Bool.and_self,
      w150D6Samples0378Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0378_third {row : SampleRow 6} (h : row ∈ w150D6Samples0378) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0378.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0378, List.all_append, Bool.and_self,
      w150D6Samples0378Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0378_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0378) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0378.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0378, List.all_append, Bool.and_self,
      w150D6Samples0378Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0378_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0378) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0378.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0378, List.all_append, Bool.and_self,
      w150D6Samples0378Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0379Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6472, 6588, 6676, 6852, 9440, 14372], 14⟩, ⟨⟨0, 103615470⟩, ⟨0, 144000000⟩, ⟨0, 35179574⟩, ⟨144000104, 0⟩, ⟨80802486, 0⟩⟩⟩]

theorem w150D6Samples0379Chunk01_first : w150D6Samples0379Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0379Chunk01_second : w150D6Samples0379Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0379Chunk01_third : w150D6Samples0379Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0379Chunk01_fourth : w150D6Samples0379Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0379Chunk01_fifth : w150D6Samples0379Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0379Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3750, 4175, 4277, 4396, 6033, 6169], 8⟩, ⟨⟨0, 165384714⟩, ⟨0, 240000000⟩, ⟨0, 114615466⟩, ⟨149333466, 0⟩, ⟨114699950, 0⟩⟩⟩]

theorem w150D6Samples0379Chunk02_first : w150D6Samples0379Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0379Chunk02_second : w150D6Samples0379Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0379Chunk02_third : w150D6Samples0379Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0379Chunk02_fourth : w150D6Samples0379Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0379Chunk02_fifth : w150D6Samples0379Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0379 : List (SampleRow 6) :=
  w150D6Samples0379Chunk01 ++ w150D6Samples0379Chunk02

theorem w150D6Samples0379_first {row : SampleRow 6} (h : row ∈ w150D6Samples0379) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0379.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0379, List.all_append, Bool.and_self,
      w150D6Samples0379Chunk01_first, w150D6Samples0379Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0379_second {row : SampleRow 6} (h : row ∈ w150D6Samples0379) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0379.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0379, List.all_append, Bool.and_self,
      w150D6Samples0379Chunk01_second, w150D6Samples0379Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0379_third {row : SampleRow 6} (h : row ∈ w150D6Samples0379) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0379.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0379, List.all_append, Bool.and_self,
      w150D6Samples0379Chunk01_third, w150D6Samples0379Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0379_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0379) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0379.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0379, List.all_append, Bool.and_self,
      w150D6Samples0379Chunk01_fourth, w150D6Samples0379Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0379_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0379) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0379.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0379, List.all_append, Bool.and_self,
      w150D6Samples0379Chunk01_fifth, w150D6Samples0379Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
