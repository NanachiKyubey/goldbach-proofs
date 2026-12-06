import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0046Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10636, 11724, 11780, 11836, 12536, 13488], 20⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 114153942⟩, ⟨18666792, 0⟩, ⟨114616584, 0⟩⟩⟩]

theorem w150D6Samples0046Chunk01_first : w150D6Samples0046Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0046Chunk01_second : w150D6Samples0046Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0046Chunk01_third : w150D6Samples0046Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0046Chunk01_fourth : w150D6Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0046Chunk01_fifth : w150D6Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0046 : List (SampleRow 6) :=
  w150D6Samples0046Chunk01

theorem w150D6Samples0046_first {row : SampleRow 6} (h : row ∈ w150D6Samples0046) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0046.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0046, List.all_append, Bool.and_self,
      w150D6Samples0046Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0046_second {row : SampleRow 6} (h : row ∈ w150D6Samples0046) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0046.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0046, List.all_append, Bool.and_self,
      w150D6Samples0046Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0046_third {row : SampleRow 6} (h : row ∈ w150D6Samples0046) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0046.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0046, List.all_append, Bool.and_self,
      w150D6Samples0046Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0046_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0046) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0046.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0046, List.all_append, Bool.and_self,
      w150D6Samples0046Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0046_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0046) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0046.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0046, List.all_append, Bool.and_self,
      w150D6Samples0046Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0047Chunk01 : List (SampleRow 6) := [
  ⟨⟨![15218, 16110, 16206, 16704, 17682, 18880], 28⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 113538558⟩, ⟨21333458, 0⟩, ⟨113846926, 0⟩⟩⟩]

theorem w150D6Samples0047Chunk01_first : w150D6Samples0047Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0047Chunk01_second : w150D6Samples0047Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0047Chunk01_third : w150D6Samples0047Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0047Chunk01_fourth : w150D6Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0047Chunk01_fifth : w150D6Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0047 : List (SampleRow 6) :=
  w150D6Samples0047Chunk01

theorem w150D6Samples0047_first {row : SampleRow 6} (h : row ∈ w150D6Samples0047) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0047.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0047, List.all_append, Bool.and_self,
      w150D6Samples0047Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0047_second {row : SampleRow 6} (h : row ∈ w150D6Samples0047) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0047.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0047, List.all_append, Bool.and_self,
      w150D6Samples0047Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0047_third {row : SampleRow 6} (h : row ∈ w150D6Samples0047) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0047.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0047, List.all_append, Bool.and_self,
      w150D6Samples0047Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0047_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0047) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0047.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0047, List.all_append, Bool.and_self,
      w150D6Samples0047Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0047_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0047) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0047.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0047, List.all_append, Bool.and_self,
      w150D6Samples0047Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0048Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8928, 8968, 9008, 9654, 10258, 10784], 16⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 114153942⟩, ⟨18666792, 0⟩, ⟨114616584, 0⟩⟩⟩]

theorem w150D6Samples0048Chunk01_first : w150D6Samples0048Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0048Chunk01_second : w150D6Samples0048Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0048Chunk01_third : w150D6Samples0048Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0048Chunk01_fourth : w150D6Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0048Chunk01_fifth : w150D6Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0048 : List (SampleRow 6) :=
  w150D6Samples0048Chunk01

theorem w150D6Samples0048_first {row : SampleRow 6} (h : row ∈ w150D6Samples0048) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0048.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0048, List.all_append, Bool.and_self,
      w150D6Samples0048Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0048_second {row : SampleRow 6} (h : row ∈ w150D6Samples0048) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0048.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0048, List.all_append, Bool.and_self,
      w150D6Samples0048Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0048_third {row : SampleRow 6} (h : row ∈ w150D6Samples0048) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0048.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0048, List.all_append, Bool.and_self,
      w150D6Samples0048Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0048_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0048) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0048.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0048, List.all_append, Bool.and_self,
      w150D6Samples0048Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0048_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0048) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0048.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0048, List.all_append, Bool.and_self,
      w150D6Samples0048Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0049Chunk01 : List (SampleRow 6) := [
  ⟨⟨![15438, 15930, 16328, 16601, 17623, 18880], 28⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 112923174⟩, ⟨24000124, 0⟩, ⟨113077268, 0⟩⟩⟩]

theorem w150D6Samples0049Chunk01_first : w150D6Samples0049Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0049Chunk01_second : w150D6Samples0049Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0049Chunk01_third : w150D6Samples0049Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0049Chunk01_fourth : w150D6Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0049Chunk01_fifth : w150D6Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0049 : List (SampleRow 6) :=
  w150D6Samples0049Chunk01

theorem w150D6Samples0049_first {row : SampleRow 6} (h : row ∈ w150D6Samples0049) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0049.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0049, List.all_append, Bool.and_self,
      w150D6Samples0049Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0049_second {row : SampleRow 6} (h : row ∈ w150D6Samples0049) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0049.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0049, List.all_append, Bool.and_self,
      w150D6Samples0049Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0049_third {row : SampleRow 6} (h : row ∈ w150D6Samples0049) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0049.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0049, List.all_append, Bool.and_self,
      w150D6Samples0049Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0049_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0049) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0049.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0049, List.all_append, Bool.and_self,
      w150D6Samples0049Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0049_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0049) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0049.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0049, List.all_append, Bool.and_self,
      w150D6Samples0049Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0050Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13653, 13829, 13917, 14056, 14769, 16176], 24⟩, ⟨⟨0, 195384710⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666790, 0⟩, ⟨112307610, 0⟩⟩⟩]

theorem w150D6Samples0050Chunk01_first : w150D6Samples0050Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0050Chunk01_second : w150D6Samples0050Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0050Chunk01_third : w150D6Samples0050Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0050Chunk01_fourth : w150D6Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0050Chunk01_fifth : w150D6Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0050 : List (SampleRow 6) :=
  w150D6Samples0050Chunk01

theorem w150D6Samples0050_first {row : SampleRow 6} (h : row ∈ w150D6Samples0050) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0050.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0050, List.all_append, Bool.and_self,
      w150D6Samples0050Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0050_second {row : SampleRow 6} (h : row ∈ w150D6Samples0050) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0050.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0050, List.all_append, Bool.and_self,
      w150D6Samples0050Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0050_third {row : SampleRow 6} (h : row ∈ w150D6Samples0050) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0050.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0050, List.all_append, Bool.and_self,
      w150D6Samples0050Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0050_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0050) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0050.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0050, List.all_append, Bool.and_self,
      w150D6Samples0050Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0050_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0050) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0050.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0050, List.all_append, Bool.and_self,
      w150D6Samples0050Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
