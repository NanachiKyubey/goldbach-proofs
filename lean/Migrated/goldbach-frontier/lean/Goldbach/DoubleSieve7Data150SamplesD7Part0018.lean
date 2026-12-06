import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0044Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8497, 8735, 8803, 9228, 9483, 9687, 10367], 18⟩, ⟨⟨0, 279538786⟩, ⟨0, 384000000⟩, ⟨0, 112461792⟩, ⟨750000314, 0⟩, ⟨203867732, 0⟩⟩⟩]

theorem w150D7Samples0044Chunk01_first : w150D7Samples0044Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0044Chunk01_second : w150D7Samples0044Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0044Chunk01_third : w150D7Samples0044Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0044Chunk01_fourth : w150D7Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0044Chunk01_fifth : w150D7Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0044Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7129, 7418, 7486, 7520, 7758, 7962, 8727], 15⟩, ⟨⟨0, 279538786⟩, ⟨0, 384000000⟩, ⟨0, 112461792⟩, ⟨750000314, 0⟩, ⟨203867732, 0⟩⟩⟩]

theorem w150D7Samples0044Chunk02_first : w150D7Samples0044Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0044Chunk02_second : w150D7Samples0044Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0044Chunk02_third : w150D7Samples0044Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0044Chunk02_fourth : w150D7Samples0044Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0044Chunk02_fifth : w150D7Samples0044Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0044 : List (SampleRow 7) :=
  w150D7Samples0044Chunk01 ++ w150D7Samples0044Chunk02

theorem w150D7Samples0044_first {row : SampleRow 7} (h : row ∈ w150D7Samples0044) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0044.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0044, List.all_append, Bool.and_self,
      w150D7Samples0044Chunk01_first, w150D7Samples0044Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0044_second {row : SampleRow 7} (h : row ∈ w150D7Samples0044) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0044.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0044, List.all_append, Bool.and_self,
      w150D7Samples0044Chunk01_second, w150D7Samples0044Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0044_third {row : SampleRow 7} (h : row ∈ w150D7Samples0044) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0044.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0044, List.all_append, Bool.and_self,
      w150D7Samples0044Chunk01_third, w150D7Samples0044Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0044_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0044) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0044.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0044, List.all_append, Bool.and_self,
      w150D7Samples0044Chunk01_fourth, w150D7Samples0044Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0044_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0044) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0044.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0044, List.all_append, Bool.and_self,
      w150D7Samples0044Chunk01_fifth, w150D7Samples0044Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0045Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8701, 8735, 8786, 8888, 9806, 9840, 10044], 18⟩, ⟨⟨0, 254692632⟩, ⟨0, 336000000⟩, ⟨0, 85487432⟩, ⟨736666980, 0⟩, ⟨181074144, 0⟩⟩⟩]

theorem w150D7Samples0045Chunk01_first : w150D7Samples0045Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0045Chunk01_second : w150D7Samples0045Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0045Chunk01_third : w150D7Samples0045Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0045Chunk01_fourth : w150D7Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0045Chunk01_fifth : w150D7Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0045 : List (SampleRow 7) :=
  w150D7Samples0045Chunk01

theorem w150D7Samples0045_first {row : SampleRow 7} (h : row ∈ w150D7Samples0045) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0045.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0045, List.all_append, Bool.and_self,
      w150D7Samples0045Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0045_second {row : SampleRow 7} (h : row ∈ w150D7Samples0045) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0045.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0045, List.all_append, Bool.and_self,
      w150D7Samples0045Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0045_third {row : SampleRow 7} (h : row ∈ w150D7Samples0045) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0045.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0045, List.all_append, Bool.and_self,
      w150D7Samples0045Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0045_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0045) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0045.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0045, List.all_append, Bool.and_self,
      w150D7Samples0045Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0045_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0045) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0045.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0045, List.all_append, Bool.and_self,
      w150D7Samples0045Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0046Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14074, 14108, 14176, 14839, 14924, 15332, 16947], 29⟩, ⟨⟨0, 279538786⟩, ⟨0, 384000000⟩, ⟨0, 112461792⟩, ⟨750000314, 0⟩, ⟨203867732, 0⟩⟩⟩]

theorem w150D7Samples0046Chunk01_first : w150D7Samples0046Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0046Chunk01_second : w150D7Samples0046Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0046Chunk01_third : w150D7Samples0046Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0046Chunk01_fourth : w150D7Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0046Chunk01_fifth : w150D7Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0046 : List (SampleRow 7) :=
  w150D7Samples0046Chunk01

theorem w150D7Samples0046_first {row : SampleRow 7} (h : row ∈ w150D7Samples0046) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0046.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0046, List.all_append, Bool.and_self,
      w150D7Samples0046Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0046_second {row : SampleRow 7} (h : row ∈ w150D7Samples0046) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0046.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0046, List.all_append, Bool.and_self,
      w150D7Samples0046Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0046_third {row : SampleRow 7} (h : row ∈ w150D7Samples0046) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0046.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0046, List.all_append, Bool.and_self,
      w150D7Samples0046Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0046_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0046) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0046.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0046, List.all_append, Bool.and_self,
      w150D7Samples0046Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0046_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0046) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0046.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0046, List.all_append, Bool.and_self,
      w150D7Samples0046Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
