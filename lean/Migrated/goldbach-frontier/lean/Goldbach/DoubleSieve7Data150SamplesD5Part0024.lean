import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0108Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10914, 12406, 13320, 14096, 21264], 20⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨7230744, 0⟩, ⟨22, 0⟩, ⟨4965378, 0⟩⟩⟩]

theorem w150D5Samples0108Chunk01_first : w150D5Samples0108Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0108Chunk01_second : w150D5Samples0108Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0108Chunk01_third : w150D5Samples0108Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0108Chunk01_fourth : w150D5Samples0108Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0108Chunk01_fifth : w150D5Samples0108Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0108 : List (SampleRow 5) :=
  w150D5Samples0108Chunk01

theorem w150D5Samples0108_first {row : SampleRow 5} (h : row ∈ w150D5Samples0108) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0108.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0108, List.all_append, Bool.and_self,
      w150D5Samples0108Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0108_second {row : SampleRow 5} (h : row ∈ w150D5Samples0108) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0108.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0108, List.all_append, Bool.and_self,
      w150D5Samples0108Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0108_third {row : SampleRow 5} (h : row ∈ w150D5Samples0108) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0108.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0108, List.all_append, Bool.and_self,
      w150D5Samples0108Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0108_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0108) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0108.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0108, List.all_append, Bool.and_self,
      w150D5Samples0108Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0108_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0108) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0108.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0108, List.all_append, Bool.and_self,
      w150D5Samples0108Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0109Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9504, 10764, 11988, 13236, 19308], 18⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨9384592, 0⟩, ⟨22, 0⟩, ⟨11164310, 0⟩⟩⟩]

theorem w150D5Samples0109Chunk01_first : w150D5Samples0109Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0109Chunk01_second : w150D5Samples0109Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0109Chunk01_third : w150D5Samples0109Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0109Chunk01_fourth : w150D5Samples0109Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0109Chunk01_fifth : w150D5Samples0109Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0109 : List (SampleRow 5) :=
  w150D5Samples0109Chunk01

theorem w150D5Samples0109_first {row : SampleRow 5} (h : row ∈ w150D5Samples0109) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0109.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0109, List.all_append, Bool.and_self,
      w150D5Samples0109Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0109_second {row : SampleRow 5} (h : row ∈ w150D5Samples0109) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0109.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0109, List.all_append, Bool.and_self,
      w150D5Samples0109Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0109_third {row : SampleRow 5} (h : row ∈ w150D5Samples0109) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0109.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0109, List.all_append, Bool.and_self,
      w150D5Samples0109Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0109_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0109) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0109.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0109, List.all_append, Bool.and_self,
      w150D5Samples0109Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0109_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0109) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0109.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0109, List.all_append, Bool.and_self,
      w150D5Samples0109Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0110Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7932, 9204, 10656, 11856, 17952], 16⟩, ⟨⟨0, 1576950⟩, ⟨0, 0⟩, ⟨6423052, 0⟩, ⟨7333356, 0⟩, ⟨11463242, 0⟩⟩⟩]

theorem w150D5Samples0110Chunk01_first : w150D5Samples0110Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0110Chunk01_second : w150D5Samples0110Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0110Chunk01_third : w150D5Samples0110Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0110Chunk01_fourth : w150D5Samples0110Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0110Chunk01_fifth : w150D5Samples0110Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0110 : List (SampleRow 5) :=
  w150D5Samples0110Chunk01

theorem w150D5Samples0110_first {row : SampleRow 5} (h : row ∈ w150D5Samples0110) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0110.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0110, List.all_append, Bool.and_self,
      w150D5Samples0110Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0110_second {row : SampleRow 5} (h : row ∈ w150D5Samples0110) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0110.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0110, List.all_append, Bool.and_self,
      w150D5Samples0110Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0110_third {row : SampleRow 5} (h : row ∈ w150D5Samples0110) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0110.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0110, List.all_append, Bool.and_self,
      w150D5Samples0110Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0110_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0110) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0110.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0110, List.all_append, Bool.and_self,
      w150D5Samples0110Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0110_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0110) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0110.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0110, List.all_append, Bool.and_self,
      w150D5Samples0110Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0111Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6270, 7370, 7992, 8144, 13424], 12⟩, ⟨⟨0, 1576950⟩, ⟨0, 0⟩, ⟨10269204, 0⟩, ⟨22, 0⟩, ⟨4965378, 0⟩⟩⟩]

theorem w150D5Samples0111Chunk01_first : w150D5Samples0111Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0111Chunk01_second : w150D5Samples0111Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0111Chunk01_third : w150D5Samples0111Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0111Chunk01_fourth : w150D5Samples0111Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0111Chunk01_fifth : w150D5Samples0111Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0111 : List (SampleRow 5) :=
  w150D5Samples0111Chunk01

theorem w150D5Samples0111_first {row : SampleRow 5} (h : row ∈ w150D5Samples0111) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0111.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0111, List.all_append, Bool.and_self,
      w150D5Samples0111Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0111_second {row : SampleRow 5} (h : row ∈ w150D5Samples0111) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0111.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0111, List.all_append, Bool.and_self,
      w150D5Samples0111Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0111_third {row : SampleRow 5} (h : row ∈ w150D5Samples0111) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0111.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0111, List.all_append, Bool.and_self,
      w150D5Samples0111Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0111_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0111) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0111.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0111, List.all_append, Bool.and_self,
      w150D5Samples0111Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0111_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0111) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0111.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0111, List.all_append, Bool.and_self,
      w150D5Samples0111Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0112Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10290, 12230, 13320, 13712, 22448], 20⟩, ⟨⟨0, 1576950⟩, ⟨0, 0⟩, ⟨8423052, 0⟩, ⟨22, 0⟩, ⟨11164310, 0⟩⟩⟩]

theorem w150D5Samples0112Chunk01_first : w150D5Samples0112Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0112Chunk01_second : w150D5Samples0112Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0112Chunk01_third : w150D5Samples0112Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0112Chunk01_fourth : w150D5Samples0112Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0112Chunk01_fifth : w150D5Samples0112Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0112 : List (SampleRow 5) :=
  w150D5Samples0112Chunk01

theorem w150D5Samples0112_first {row : SampleRow 5} (h : row ∈ w150D5Samples0112) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0112.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0112, List.all_append, Bool.and_self,
      w150D5Samples0112Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0112_second {row : SampleRow 5} (h : row ∈ w150D5Samples0112) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0112.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0112, List.all_append, Bool.and_self,
      w150D5Samples0112Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0112_third {row : SampleRow 5} (h : row ∈ w150D5Samples0112) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0112.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0112, List.all_append, Bool.and_self,
      w150D5Samples0112Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0112_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0112) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0112.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0112, List.all_append, Bool.and_self,
      w150D5Samples0112Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0112_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0112) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0112.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0112, List.all_append, Bool.and_self,
      w150D5Samples0112Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0113Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5937, 6867, 7968, 8844, 13584], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨6769206, 0⟩, ⟨7333356, 0⟩, ⟨11463242, 0⟩⟩⟩]

theorem w150D5Samples0113Chunk01_first : w150D5Samples0113Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0113Chunk01_second : w150D5Samples0113Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0113Chunk01_third : w150D5Samples0113Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0113Chunk01_fourth : w150D5Samples0113Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0113Chunk01_fifth : w150D5Samples0113Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0113 : List (SampleRow 5) :=
  w150D5Samples0113Chunk01

theorem w150D5Samples0113_first {row : SampleRow 5} (h : row ∈ w150D5Samples0113) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0113.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0113, List.all_append, Bool.and_self,
      w150D5Samples0113Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0113_second {row : SampleRow 5} (h : row ∈ w150D5Samples0113) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0113.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0113, List.all_append, Bool.and_self,
      w150D5Samples0113Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0113_third {row : SampleRow 5} (h : row ∈ w150D5Samples0113) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0113.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0113, List.all_append, Bool.and_self,
      w150D5Samples0113Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0113_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0113) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0113.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0113, List.all_append, Bool.and_self,
      w150D5Samples0113Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0113_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0113) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0113.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0113, List.all_append, Bool.and_self,
      w150D5Samples0113Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0114Chunk01 : List (SampleRow 5) := [
  ⟨⟨![11196, 13040, 15316, 16468, 26780], 23⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4076898, 0⟩, ⟨13777800, 0⟩, ⟨21143584, 0⟩⟩⟩]

theorem w150D5Samples0114Chunk01_first : w150D5Samples0114Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0114Chunk01_second : w150D5Samples0114Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0114Chunk01_third : w150D5Samples0114Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0114Chunk01_fourth : w150D5Samples0114Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0114Chunk01_fifth : w150D5Samples0114Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0114 : List (SampleRow 5) :=
  w150D5Samples0114Chunk01

theorem w150D5Samples0114_first {row : SampleRow 5} (h : row ∈ w150D5Samples0114) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0114.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0114, List.all_append, Bool.and_self,
      w150D5Samples0114Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0114_second {row : SampleRow 5} (h : row ∈ w150D5Samples0114) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0114.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0114, List.all_append, Bool.and_self,
      w150D5Samples0114Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0114_third {row : SampleRow 5} (h : row ∈ w150D5Samples0114) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0114.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0114, List.all_append, Bool.and_self,
      w150D5Samples0114Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0114_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0114) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0114.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0114, List.all_append, Bool.and_self,
      w150D5Samples0114Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0114_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0114) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0114.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0114, List.all_append, Bool.and_self,
      w150D5Samples0114Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0115Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3664, 5040, 5296, 5424, 9376], 8⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨0, 137153872⟩, ⟨152444466, 0⟩, ⟨186276274, 0⟩⟩⟩,
  ⟨⟨![6138, 7326, 7968, 8184, 13584], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨8769206, 0⟩, ⟨22, 0⟩, ⟨11164310, 0⟩⟩⟩]

theorem w150D5Samples0115Chunk01_first : w150D5Samples0115Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0115Chunk01_second : w150D5Samples0115Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0115Chunk01_third : w150D5Samples0115Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0115Chunk01_fourth : w150D5Samples0115Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0115Chunk01_fifth : w150D5Samples0115Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0115 : List (SampleRow 5) :=
  w150D5Samples0115Chunk01

theorem w150D5Samples0115_first {row : SampleRow 5} (h : row ∈ w150D5Samples0115) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0115.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0115, List.all_append, Bool.and_self,
      w150D5Samples0115Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0115_second {row : SampleRow 5} (h : row ∈ w150D5Samples0115) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0115.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0115, List.all_append, Bool.and_self,
      w150D5Samples0115Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0115_third {row : SampleRow 5} (h : row ∈ w150D5Samples0115) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0115.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0115, List.all_append, Bool.and_self,
      w150D5Samples0115Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0115_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0115) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0115.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0115, List.all_append, Bool.and_self,
      w150D5Samples0115Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0115_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0115) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0115.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0115, List.all_append, Bool.and_self,
      w150D5Samples0115Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0116Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6572, 7968, 8660, 8820, 14780], 13⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨6076898, 0⟩, ⟨6444466, 0⟩, ⟨20844652, 0⟩⟩⟩,
  ⟨⟨![2296, 3292, 3308, 3388, 5716], 5⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨0, 135153872⟩, ⟨145111132, 0⟩, ⟨185977342, 0⟩⟩⟩]

theorem w150D5Samples0116Chunk01_first : w150D5Samples0116Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0116Chunk01_second : w150D5Samples0116Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0116Chunk01_third : w150D5Samples0116Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0116Chunk01_fourth : w150D5Samples0116Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0116Chunk01_fifth : w150D5Samples0116Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0116 : List (SampleRow 5) :=
  w150D5Samples0116Chunk01

theorem w150D5Samples0116_first {row : SampleRow 5} (h : row ∈ w150D5Samples0116) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0116.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0116, List.all_append, Bool.and_self,
      w150D5Samples0116Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0116_second {row : SampleRow 5} (h : row ∈ w150D5Samples0116) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0116.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0116, List.all_append, Bool.and_self,
      w150D5Samples0116Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0116_third {row : SampleRow 5} (h : row ∈ w150D5Samples0116) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0116.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0116, List.all_append, Bool.and_self,
      w150D5Samples0116Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0116_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0116) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0116.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0116, List.all_append, Bool.and_self,
      w150D5Samples0116Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0116_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0116) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0116.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0116, List.all_append, Bool.and_self,
      w150D5Samples0116Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0117Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7494, 8130, 10648, 11492, 19836], 16⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4076898, 0⟩, ⟨5777800, 0⟩, ⟨21143584, 0⟩⟩⟩,
  ⟨⟨![3664, 4248, 5296, 5424, 10168], 8⟩, ⟨⟨2769206, 0⟩, ⟨0, 0⟩, ⟨0, 137153872⟩, ⟨144444466, 0⟩, ⟨186276274, 0⟩⟩⟩]

theorem w150D5Samples0117Chunk01_first : w150D5Samples0117Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0117Chunk01_second : w150D5Samples0117Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0117Chunk01_third : w150D5Samples0117Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0117Chunk01_fourth : w150D5Samples0117Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0117Chunk01_fifth : w150D5Samples0117Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0117 : List (SampleRow 5) :=
  w150D5Samples0117Chunk01

theorem w150D5Samples0117_first {row : SampleRow 5} (h : row ∈ w150D5Samples0117) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0117.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0117, List.all_append, Bool.and_self,
      w150D5Samples0117Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0117_second {row : SampleRow 5} (h : row ∈ w150D5Samples0117) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0117.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0117, List.all_append, Bool.and_self,
      w150D5Samples0117Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0117_third {row : SampleRow 5} (h : row ∈ w150D5Samples0117) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0117.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0117, List.all_append, Bool.and_self,
      w150D5Samples0117Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0117_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0117) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0117.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0117, List.all_append, Bool.and_self,
      w150D5Samples0117Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0117_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0117) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0117.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0117, List.all_append, Bool.and_self,
      w150D5Samples0117Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
