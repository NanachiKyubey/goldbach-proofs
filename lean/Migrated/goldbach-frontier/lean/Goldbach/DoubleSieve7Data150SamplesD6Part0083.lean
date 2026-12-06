import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0365Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11661, 12735, 13392, 13512, 16176, 18924], 24⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 68307794⟩, ⟨94000102, 0⟩, ⟨71181974, 0⟩⟩⟩]

theorem w150D6Samples0365Chunk01_first : w150D6Samples0365Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0365Chunk01_second : w150D6Samples0365Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0365Chunk01_third : w150D6Samples0365Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0365Chunk01_fourth : w150D6Samples0365Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0365Chunk01_fifth : w150D6Samples0365Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0365 : List (SampleRow 6) :=
  w150D6Samples0365Chunk01

theorem w150D6Samples0365_first {row : SampleRow 6} (h : row ∈ w150D6Samples0365) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0365.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0365, List.all_append, Bool.and_self,
      w150D6Samples0365Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0365_second {row : SampleRow 6} (h : row ∈ w150D6Samples0365) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0365.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0365, List.all_append, Bool.and_self,
      w150D6Samples0365Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0365_third {row : SampleRow 6} (h : row ∈ w150D6Samples0365) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0365.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0365, List.all_append, Bool.and_self,
      w150D6Samples0365Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0365_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0365) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0365.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0365, List.all_append, Bool.and_self,
      w150D6Samples0365Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0365_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0365) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0365.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0365, List.all_append, Bool.and_self,
      w150D6Samples0365Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0366Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4652, 5028, 5212, 6324, 6740, 8044], 10⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 92000100⟩, ⟨94666770, 0⟩, ⟨95934112, 0⟩⟩⟩]

theorem w150D6Samples0366Chunk01_first : w150D6Samples0366Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0366Chunk01_second : w150D6Samples0366Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0366Chunk01_third : w150D6Samples0366Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0366Chunk01_fourth : w150D6Samples0366Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0366Chunk01_fifth : w150D6Samples0366Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0366 : List (SampleRow 6) :=
  w150D6Samples0366Chunk01

theorem w150D6Samples0366_first {row : SampleRow 6} (h : row ∈ w150D6Samples0366) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0366.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0366, List.all_append, Bool.and_self,
      w150D6Samples0366Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0366_second {row : SampleRow 6} (h : row ∈ w150D6Samples0366) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0366.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0366, List.all_append, Bool.and_self,
      w150D6Samples0366Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0366_third {row : SampleRow 6} (h : row ∈ w150D6Samples0366) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0366.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0366, List.all_append, Bool.and_self,
      w150D6Samples0366Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0366_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0366) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0366.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0366, List.all_append, Bool.and_self,
      w150D6Samples0366Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0366_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0366) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0366.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0366, List.all_append, Bool.and_self,
      w150D6Samples0366Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0367Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9334, 10140, 10668, 12260, 13480, 16118], 20⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 87692408⟩, ⟨94666770, 0⟩, ⟨90177274, 0⟩⟩⟩]

theorem w150D6Samples0367Chunk01_first : w150D6Samples0367Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0367Chunk01_second : w150D6Samples0367Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0367Chunk01_third : w150D6Samples0367Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0367Chunk01_fourth : w150D6Samples0367Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0367Chunk01_fifth : w150D6Samples0367Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0367 : List (SampleRow 6) :=
  w150D6Samples0367Chunk01

theorem w150D6Samples0367_first {row : SampleRow 6} (h : row ∈ w150D6Samples0367) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0367.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0367, List.all_append, Bool.and_self,
      w150D6Samples0367Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0367_second {row : SampleRow 6} (h : row ∈ w150D6Samples0367) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0367.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0367, List.all_append, Bool.and_self,
      w150D6Samples0367Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0367_third {row : SampleRow 6} (h : row ∈ w150D6Samples0367) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0367.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0367, List.all_append, Bool.and_self,
      w150D6Samples0367Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0367_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0367) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0367.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0367, List.all_append, Bool.and_self,
      w150D6Samples0367Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0367_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0367) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0367.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0367, List.all_append, Bool.and_self,
      w150D6Samples0367Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0368Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10398, 11348, 11428, 13264, 14828, 17934], 22⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 83384716⟩, ⟨94666770, 0⟩, ⟨84420436, 0⟩⟩⟩]

theorem w150D6Samples0368Chunk01_first : w150D6Samples0368Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0368Chunk01_second : w150D6Samples0368Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0368Chunk01_third : w150D6Samples0368Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0368Chunk01_fourth : w150D6Samples0368Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0368Chunk01_fifth : w150D6Samples0368Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0368 : List (SampleRow 6) :=
  w150D6Samples0368Chunk01

theorem w150D6Samples0368_first {row : SampleRow 6} (h : row ∈ w150D6Samples0368) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0368.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0368, List.all_append, Bool.and_self,
      w150D6Samples0368Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0368_second {row : SampleRow 6} (h : row ∈ w150D6Samples0368) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0368.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0368, List.all_append, Bool.and_self,
      w150D6Samples0368Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0368_third {row : SampleRow 6} (h : row ∈ w150D6Samples0368) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0368.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0368, List.all_append, Bool.and_self,
      w150D6Samples0368Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0368_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0368) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0368.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0368, List.all_append, Bool.and_self,
      w150D6Samples0368Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0368_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0368) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0368.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0368, List.all_append, Bool.and_self,
      w150D6Samples0368Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0369Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4590, 5520, 5620, 5660, 6740, 7870], 10⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 77538562⟩, ⟨77333436, 0⟩, ⟨80825992, 0⟩⟩⟩]

theorem w150D6Samples0369Chunk01_first : w150D6Samples0369Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0369Chunk01_second : w150D6Samples0369Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0369Chunk01_third : w150D6Samples0369Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0369Chunk01_fourth : w150D6Samples0369Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0369Chunk01_fifth : w150D6Samples0369Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0369 : List (SampleRow 6) :=
  w150D6Samples0369Chunk01

theorem w150D6Samples0369_first {row : SampleRow 6} (h : row ∈ w150D6Samples0369) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0369.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0369, List.all_append, Bool.and_self,
      w150D6Samples0369Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0369_second {row : SampleRow 6} (h : row ∈ w150D6Samples0369) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0369.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0369, List.all_append, Bool.and_self,
      w150D6Samples0369Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0369_third {row : SampleRow 6} (h : row ∈ w150D6Samples0369) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0369.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0369, List.all_append, Bool.and_self,
      w150D6Samples0369Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0369_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0369) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0369.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0369, List.all_append, Bool.and_self,
      w150D6Samples0369Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0369_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0369) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0369.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0369, List.all_append, Bool.and_self,
      w150D6Samples0369Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0370Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6474, 7752, 7812, 7892, 9436, 11034], 14⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 73230870⟩, ⟨77333436, 0⟩, ⟨75069154, 0⟩⟩⟩]

theorem w150D6Samples0370Chunk01_first : w150D6Samples0370Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0370Chunk01_second : w150D6Samples0370Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0370Chunk01_third : w150D6Samples0370Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0370Chunk01_fourth : w150D6Samples0370Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0370Chunk01_fifth : w150D6Samples0370Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0370 : List (SampleRow 6) :=
  w150D6Samples0370Chunk01

theorem w150D6Samples0370_first {row : SampleRow 6} (h : row ∈ w150D6Samples0370) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0370.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0370, List.all_append, Bool.and_self,
      w150D6Samples0370Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0370_second {row : SampleRow 6} (h : row ∈ w150D6Samples0370) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0370.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0370, List.all_append, Bool.and_self,
      w150D6Samples0370Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0370_third {row : SampleRow 6} (h : row ∈ w150D6Samples0370) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0370.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0370, List.all_append, Bool.and_self,
      w150D6Samples0370Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0370_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0370) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0370.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0370, List.all_append, Bool.and_self,
      w150D6Samples0370Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0370_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0370) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0370.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0370, List.all_append, Bool.and_self,
      w150D6Samples0370Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
