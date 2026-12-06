import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0014Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3168, 3840, 7080, 7512], 6⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![6015, 6813, 12660, 14112], 11⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![4989, 5847, 11580, 13584], 10⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3051, 3657, 6780, 8112], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2892, 3204, 6984, 8520], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D4Samples0014Chunk01_first : w150D4Samples0014Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0014Chunk01_second : w150D4Samples0014Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0014Chunk01_third : w150D4Samples0014Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0014Chunk01_fourth : w150D4Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0014Chunk01_fifth : w150D4Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0014Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2898, 3534, 7428, 7740], 6⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3981, 4347, 9924, 10548], 8⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D4Samples0014Chunk02_first : w150D4Samples0014Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0014Chunk02_second : w150D4Samples0014Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0014Chunk02_third : w150D4Samples0014Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0014Chunk02_fourth : w150D4Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0014Chunk02_fifth : w150D4Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0014 : List (SampleRow 4) :=
  w150D4Samples0014Chunk01 ++ w150D4Samples0014Chunk02

theorem w150D4Samples0014_first {row : SampleRow 4} (h : row ∈ w150D4Samples0014) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0014.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0014, List.all_append, Bool.and_self,
      w150D4Samples0014Chunk01_first, w150D4Samples0014Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0014_second {row : SampleRow 4} (h : row ∈ w150D4Samples0014) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0014.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0014, List.all_append, Bool.and_self,
      w150D4Samples0014Chunk01_second, w150D4Samples0014Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0014_third {row : SampleRow 4} (h : row ∈ w150D4Samples0014) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0014.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0014, List.all_append, Bool.and_self,
      w150D4Samples0014Chunk01_third, w150D4Samples0014Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0014_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0014) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0014.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0014, List.all_append, Bool.and_self,
      w150D4Samples0014Chunk01_fourth, w150D4Samples0014Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0014_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0014) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0014.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0014, List.all_append, Bool.and_self,
      w150D4Samples0014Chunk01_fifth, w150D4Samples0014Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0015Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3126, 3738, 7284, 7452], 6⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2232, 2316, 4842, 5010], 4⟩, ⟨⟨9538456, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2865, 3123, 7458, 8154], 6⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![1884, 2004, 4920, 5592], 4⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3897, 3984, 4008, 9711], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 4⟩, ⟨1656412, 0⟩⟩⟩]

theorem w150D4Samples0015Chunk01_first : w150D4Samples0015Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0015Chunk01_second : w150D4Samples0015Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0015Chunk01_third : w150D4Samples0015Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0015Chunk01_fourth : w150D4Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0015Chunk01_fifth : w150D4Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0015Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3663, 3984, 4008, 9945], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 4⟩, ⟨1656412, 0⟩⟩⟩,
  ⟨⟨![3321, 3984, 4008, 10287], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨0, 4⟩, ⟨1656412, 0⟩⟩⟩,
  ⟨⟨![3051, 3984, 4008, 10557], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨0, 4⟩, ⟨1656412, 0⟩⟩⟩,
  ⟨⟨![2880, 3984, 4008, 10728], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨0, 4⟩, ⟨1656412, 0⟩⟩⟩,
  ⟨⟨![2316, 3312, 3336, 9036], 5⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨5384604, 0⟩, ⟨0, 4⟩, ⟨12998292, 0⟩⟩⟩]

theorem w150D4Samples0015Chunk02_first : w150D4Samples0015Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0015Chunk02_second : w150D4Samples0015Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0015Chunk02_third : w150D4Samples0015Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0015Chunk02_fourth : w150D4Samples0015Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0015Chunk02_fifth : w150D4Samples0015Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0015 : List (SampleRow 4) :=
  w150D4Samples0015Chunk01 ++ w150D4Samples0015Chunk02

theorem w150D4Samples0015_first {row : SampleRow 4} (h : row ∈ w150D4Samples0015) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0015.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0015, List.all_append, Bool.and_self,
      w150D4Samples0015Chunk01_first, w150D4Samples0015Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0015_second {row : SampleRow 4} (h : row ∈ w150D4Samples0015) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0015.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0015, List.all_append, Bool.and_self,
      w150D4Samples0015Chunk01_second, w150D4Samples0015Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0015_third {row : SampleRow 4} (h : row ∈ w150D4Samples0015) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0015.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0015, List.all_append, Bool.and_self,
      w150D4Samples0015Chunk01_third, w150D4Samples0015Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0015_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0015) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0015.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0015, List.all_append, Bool.and_self,
      w150D4Samples0015Chunk01_fourth, w150D4Samples0015Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0015_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0015) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0015.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0015, List.all_append, Bool.and_self,
      w150D4Samples0015Chunk01_fifth, w150D4Samples0015Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0016Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5164, 5328, 5392, 12916], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩, ⟨1001276, 0⟩⟩⟩,
  ⟨⟨![4820, 5328, 5392, 13260], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩, ⟨1001276, 0⟩⟩⟩,
  ⟨⟨![4364, 5328, 5392, 13716], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨2, 0⟩, ⟨1001276, 0⟩⟩⟩,
  ⟨⟨![4004, 5328, 5392, 14076], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨2, 0⟩, ⟨1001276, 0⟩⟩⟩,
  ⟨⟨![4236, 5996, 6068, 16100], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨2, 0⟩, ⟨1001276, 0⟩⟩⟩]

theorem w150D4Samples0016Chunk01_first : w150D4Samples0016Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0016Chunk01_second : w150D4Samples0016Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0016Chunk01_third : w150D4Samples0016Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0016Chunk01_fourth : w150D4Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0016Chunk01_fifth : w150D4Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0016Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2756, 3980, 4044, 10820], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨5384604, 0⟩, ⟨136000002, 0⟩, ⟨167172430, 0⟩⟩⟩,
  ⟨⟨![3792, 3996, 4548, 9264], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2666670, 0⟩, ⟨11537820, 0⟩⟩⟩]

theorem w150D4Samples0016Chunk02_first : w150D4Samples0016Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0016Chunk02_second : w150D4Samples0016Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0016Chunk02_third : w150D4Samples0016Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0016Chunk02_fourth : w150D4Samples0016Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0016Chunk02_fifth : w150D4Samples0016Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0016 : List (SampleRow 4) :=
  w150D4Samples0016Chunk01 ++ w150D4Samples0016Chunk02

theorem w150D4Samples0016_first {row : SampleRow 4} (h : row ∈ w150D4Samples0016) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0016.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0016, List.all_append, Bool.and_self,
      w150D4Samples0016Chunk01_first, w150D4Samples0016Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0016_second {row : SampleRow 4} (h : row ∈ w150D4Samples0016) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0016.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0016, List.all_append, Bool.and_self,
      w150D4Samples0016Chunk01_second, w150D4Samples0016Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0016_third {row : SampleRow 4} (h : row ∈ w150D4Samples0016) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0016.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0016, List.all_append, Bool.and_self,
      w150D4Samples0016Chunk01_third, w150D4Samples0016Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0016_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0016) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0016.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0016, List.all_append, Bool.and_self,
      w150D4Samples0016Chunk01_fourth, w150D4Samples0016Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0016_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0016) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0016.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0016, List.all_append, Bool.and_self,
      w150D4Samples0016Chunk01_fifth, w150D4Samples0016Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0017Chunk01 : List (SampleRow 4) := [
  ⟨⟨![6088, 6660, 7252, 16000], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨4, 0⟩, ⟨1001282, 0⟩⟩⟩,
  ⟨⟨![4364, 5328, 5848, 13260], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨4, 0⟩, ⟨1001282, 0⟩⟩⟩,
  ⟨⟨![4466, 5988, 6532, 15414], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨4, 0⟩, ⟨1001282, 0⟩⟩⟩,
  ⟨⟨![3818, 5328, 5578, 14076], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨4, 0⟩, ⟨1001282, 0⟩⟩⟩,
  ⟨⟨![3708, 5324, 5468, 14300], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307686, 0⟩, ⟨4, 0⟩, ⟨1001282, 0⟩⟩⟩]

theorem w150D4Samples0017Chunk01_first : w150D4Samples0017Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0017Chunk01_second : w150D4Samples0017Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0017Chunk01_third : w150D4Samples0017Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0017Chunk01_fourth : w150D4Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0017Chunk01_fifth : w150D4Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0017Chunk02 : List (SampleRow 4) := [
  ⟨⟨![1832, 2648, 2712, 7208], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 133384622⟩, ⟨138666670, 0⟩, ⟨166133974, 0⟩⟩⟩]

theorem w150D4Samples0017Chunk02_first : w150D4Samples0017Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0017Chunk02_second : w150D4Samples0017Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0017Chunk02_third : w150D4Samples0017Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0017Chunk02_fourth : w150D4Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0017Chunk02_fifth : w150D4Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0017 : List (SampleRow 4) :=
  w150D4Samples0017Chunk01 ++ w150D4Samples0017Chunk02

theorem w150D4Samples0017_first {row : SampleRow 4} (h : row ∈ w150D4Samples0017) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0017.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0017, List.all_append, Bool.and_self,
      w150D4Samples0017Chunk01_first, w150D4Samples0017Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0017_second {row : SampleRow 4} (h : row ∈ w150D4Samples0017) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0017.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0017, List.all_append, Bool.and_self,
      w150D4Samples0017Chunk01_second, w150D4Samples0017Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0017_third {row : SampleRow 4} (h : row ∈ w150D4Samples0017) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0017.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0017, List.all_append, Bool.and_self,
      w150D4Samples0017Chunk01_third, w150D4Samples0017Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0017_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0017) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0017.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0017, List.all_append, Bool.and_self,
      w150D4Samples0017Chunk01_fourth, w150D4Samples0017Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0017_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0017) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0017.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0017, List.all_append, Bool.and_self,
      w150D4Samples0017Chunk01_fifth, w150D4Samples0017Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
