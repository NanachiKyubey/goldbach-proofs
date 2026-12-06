import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0547Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4580, 4760, 6620, 6640, 6660, 6740], 10⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨376307590, 0⟩, ⟨0, 106666684⟩, ⟨591883084, 0⟩⟩⟩]

theorem w150D6Samples0547Chunk01_first : w150D6Samples0547Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0547Chunk01_second : w150D6Samples0547Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0547Chunk01_third : w150D6Samples0547Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0547Chunk01_fourth : w150D6Samples0547Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0547Chunk01_fifth : w150D6Samples0547Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0547 : List (SampleRow 6) :=
  w150D6Samples0547Chunk01

theorem w150D6Samples0547_first {row : SampleRow 6} (h : row ∈ w150D6Samples0547) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0547.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0547, List.all_append, Bool.and_self,
      w150D6Samples0547Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0547_second {row : SampleRow 6} (h : row ∈ w150D6Samples0547) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0547.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0547, List.all_append, Bool.and_self,
      w150D6Samples0547Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0547_third {row : SampleRow 6} (h : row ∈ w150D6Samples0547) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0547.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0547, List.all_append, Bool.and_self,
      w150D6Samples0547Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0547_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0547) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0547.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0547, List.all_append, Bool.and_self,
      w150D6Samples0547Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0547_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0547) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0547.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0547, List.all_append, Bool.and_self,
      w150D6Samples0547Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0548Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5968, 6120, 8608, 8636, 8700, 8768], 13⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨376307590, 0⟩, ⟨0, 242666684⟩, ⟨437053810, 0⟩⟩⟩]

theorem w150D6Samples0548Chunk01_first : w150D6Samples0548Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0548Chunk01_second : w150D6Samples0548Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0548Chunk01_third : w150D6Samples0548Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0548Chunk01_fourth : w150D6Samples0548Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0548Chunk01_fifth : w150D6Samples0548Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0548 : List (SampleRow 6) :=
  w150D6Samples0548Chunk01

theorem w150D6Samples0548_first {row : SampleRow 6} (h : row ∈ w150D6Samples0548) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0548.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0548, List.all_append, Bool.and_self,
      w150D6Samples0548Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0548_second {row : SampleRow 6} (h : row ∈ w150D6Samples0548) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0548.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0548, List.all_append, Bool.and_self,
      w150D6Samples0548Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0548_third {row : SampleRow 6} (h : row ∈ w150D6Samples0548) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0548.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0548, List.all_append, Bool.and_self,
      w150D6Samples0548Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0548_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0548) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0548.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0548, List.all_append, Bool.and_self,
      w150D6Samples0548Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0548_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0548) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0548.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0548, List.all_append, Bool.and_self,
      w150D6Samples0548Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0549Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6908, 7000, 9936, 9998, 10038, 10120], 15⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨376307590, 0⟩, ⟨0, 378666684⟩, ⟨282224536, 0⟩⟩⟩]

theorem w150D6Samples0549Chunk01_first : w150D6Samples0549Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0549Chunk01_second : w150D6Samples0549Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0549Chunk01_third : w150D6Samples0549Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0549Chunk01_fourth : w150D6Samples0549Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0549Chunk01_fifth : w150D6Samples0549Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0549 : List (SampleRow 6) :=
  w150D6Samples0549Chunk01

theorem w150D6Samples0549_first {row : SampleRow 6} (h : row ∈ w150D6Samples0549) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0549.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0549, List.all_append, Bool.and_self,
      w150D6Samples0549Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0549_second {row : SampleRow 6} (h : row ∈ w150D6Samples0549) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0549.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0549, List.all_append, Bool.and_self,
      w150D6Samples0549Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0549_third {row : SampleRow 6} (h : row ∈ w150D6Samples0549) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0549.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0549, List.all_append, Bool.and_self,
      w150D6Samples0549Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0549_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0549) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0549.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0549, List.all_append, Bool.and_self,
      w150D6Samples0549Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0549_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0549) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0549.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0549, List.all_append, Bool.and_self,
      w150D6Samples0549Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0550Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4610, 4630, 6620, 6690, 6710, 6740], 10⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨376307590, 0⟩, ⟨0, 242666684⟩, ⟨437053810, 0⟩⟩⟩]

theorem w150D6Samples0550Chunk01_first : w150D6Samples0550Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0550Chunk01_second : w150D6Samples0550Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0550Chunk01_third : w150D6Samples0550Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0550Chunk01_fourth : w150D6Samples0550Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0550Chunk01_fifth : w150D6Samples0550Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0550 : List (SampleRow 6) :=
  w150D6Samples0550Chunk01

theorem w150D6Samples0550_first {row : SampleRow 6} (h : row ∈ w150D6Samples0550) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0550.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0550, List.all_append, Bool.and_self,
      w150D6Samples0550Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0550_second {row : SampleRow 6} (h : row ∈ w150D6Samples0550) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0550.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0550, List.all_append, Bool.and_self,
      w150D6Samples0550Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0550_third {row : SampleRow 6} (h : row ∈ w150D6Samples0550) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0550.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0550, List.all_append, Bool.and_self,
      w150D6Samples0550Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0550_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0550) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0550.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0550, List.all_append, Bool.and_self,
      w150D6Samples0550Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0550_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0550) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0550.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0550, List.all_append, Bool.and_self,
      w150D6Samples0550Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0551Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8320, 8364, 11958, 11980, 12030, 12148], 18⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨376307590, 0⟩, ⟨0, 514666684⟩, ⟨127395262, 0⟩⟩⟩]

theorem w150D6Samples0551Chunk01_first : w150D6Samples0551Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0551Chunk01_second : w150D6Samples0551Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0551Chunk01_third : w150D6Samples0551Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0551Chunk01_fourth : w150D6Samples0551Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0551Chunk01_fifth : w150D6Samples0551Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0551 : List (SampleRow 6) :=
  w150D6Samples0551Chunk01

theorem w150D6Samples0551_first {row : SampleRow 6} (h : row ∈ w150D6Samples0551) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0551.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0551, List.all_append, Bool.and_self,
      w150D6Samples0551Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0551_second {row : SampleRow 6} (h : row ∈ w150D6Samples0551) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0551.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0551, List.all_append, Bool.and_self,
      w150D6Samples0551Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0551_third {row : SampleRow 6} (h : row ∈ w150D6Samples0551) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0551.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0551, List.all_append, Bool.and_self,
      w150D6Samples0551Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0551_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0551) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0551.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0551, List.all_append, Bool.and_self,
      w150D6Samples0551Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0551_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0551) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0551.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0551, List.all_append, Bool.and_self,
      w150D6Samples0551Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
