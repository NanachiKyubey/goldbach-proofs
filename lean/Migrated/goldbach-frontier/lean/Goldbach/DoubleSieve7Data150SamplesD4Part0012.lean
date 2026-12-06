import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0040Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3984, 4008, 6552, 7056], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![3984, 4008, 6246, 7362], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![3984, 4008, 6732, 6876], 6⟩, ⟨⟨12692304, 0⟩, ⟨16000000, 0⟩, ⟨12692298, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![2652, 2676, 4530, 4542], 4⟩, ⟨⟨17538458, 0⟩, ⟨16000000, 0⟩, ⟨17538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![2652, 2664, 4524, 4560], 4⟩, ⟨⟨17538458, 0⟩, ⟨16000000, 0⟩, ⟨17538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩]

theorem w150D4Samples0040Chunk01_first : w150D4Samples0040Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0040Chunk01_second : w150D4Samples0040Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0040Chunk01_third : w150D4Samples0040Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0040Chunk01_fourth : w150D4Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0040Chunk01_fifth : w150D4Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0040Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3996, 4040, 4048, 9516], 6⟩, ⟨⟨0, 8⟩, ⟨124000000, 0⟩, ⟨121076914, 0⟩, ⟨0, 121333334⟩, ⟨7034606, 0⟩⟩⟩,
  ⟨⟨![5328, 5392, 5896, 12184], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2666668, 0⟩, ⟨16505338, 0⟩⟩⟩,
  ⟨⟨![5328, 5392, 5456, 12624], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2, 0⟩, ⟨7564954, 0⟩⟩⟩,
  ⟨⟨![3996, 4048, 5392, 8164], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨7999996, 0⟩, ⟨3525636, 0⟩⟩⟩]

theorem w150D4Samples0040Chunk02_first : w150D4Samples0040Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0040Chunk02_second : w150D4Samples0040Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0040Chunk02_third : w150D4Samples0040Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0040Chunk02_fourth : w150D4Samples0040Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0040Chunk02_fifth : w150D4Samples0040Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0040 : List (SampleRow 4) :=
  w150D4Samples0040Chunk01 ++ w150D4Samples0040Chunk02

theorem w150D4Samples0040_first {row : SampleRow 4} (h : row ∈ w150D4Samples0040) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0040.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0040, List.all_append, Bool.and_self,
      w150D4Samples0040Chunk01_first, w150D4Samples0040Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0040_second {row : SampleRow 4} (h : row ∈ w150D4Samples0040) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0040.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0040, List.all_append, Bool.and_self,
      w150D4Samples0040Chunk01_second, w150D4Samples0040Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0040_third {row : SampleRow 4} (h : row ∈ w150D4Samples0040) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0040.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0040, List.all_append, Bool.and_self,
      w150D4Samples0040Chunk01_third, w150D4Samples0040Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0040_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0040) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0040.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0040, List.all_append, Bool.and_self,
      w150D4Samples0040Chunk01_fourth, w150D4Samples0040Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0040_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0040) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0040.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0040, List.all_append, Bool.and_self,
      w150D4Samples0040Chunk01_fifth, w150D4Samples0040Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0041Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4008, 4044, 5364, 8184], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨7999996, 0⟩, ⟨8877560, 0⟩⟩⟩,
  ⟨⟨![5328, 5392, 6712, 11368], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨7999996, 0⟩, ⟨8877560, 0⟩⟩⟩,
  ⟨⟨![4016, 4044, 5456, 8084], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3984, 4044, 5424, 8148], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 4⟩, ⟨7212816, 0⟩⟩⟩,
  ⟨⟨![5336, 5392, 7256, 10816], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩]

theorem w150D4Samples0041Chunk01_first : w150D4Samples0041Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0041Chunk01_second : w150D4Samples0041Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0041Chunk01_third : w150D4Samples0041Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0041Chunk01_fourth : w150D4Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0041Chunk01_fifth : w150D4Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0041Chunk02 : List (SampleRow 4) := [
  ⟨⟨![6656, 6740, 9536, 13068], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3968, 4044, 5480, 8108], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩]

theorem w150D4Samples0041Chunk02_first : w150D4Samples0041Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0041Chunk02_second : w150D4Samples0041Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0041Chunk02_third : w150D4Samples0041Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0041Chunk02_fourth : w150D4Samples0041Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0041Chunk02_fifth : w150D4Samples0041Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0041 : List (SampleRow 4) :=
  w150D4Samples0041Chunk01 ++ w150D4Samples0041Chunk02

theorem w150D4Samples0041_first {row : SampleRow 4} (h : row ∈ w150D4Samples0041) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0041.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0041, List.all_append, Bool.and_self,
      w150D4Samples0041Chunk01_first, w150D4Samples0041Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0041_second {row : SampleRow 4} (h : row ∈ w150D4Samples0041) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0041.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0041, List.all_append, Bool.and_self,
      w150D4Samples0041Chunk01_second, w150D4Samples0041Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0041_third {row : SampleRow 4} (h : row ∈ w150D4Samples0041) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0041.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0041, List.all_append, Bool.and_self,
      w150D4Samples0041Chunk01_third, w150D4Samples0041Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0041_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0041) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0041.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0041, List.all_append, Bool.and_self,
      w150D4Samples0041Chunk01_fourth, w150D4Samples0041Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0041_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0041) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0041.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0041, List.all_append, Bool.and_self,
      w150D4Samples0041Chunk01_fifth, w150D4Samples0041Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0042Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5328, 5392, 8704, 9376], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5328, 5392, 8296, 9784], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2684, 2700, 4506, 4510], 4⟩, ⟨⟨10999994, 0⟩, ⟨16000000, 0⟩, ⟨10999994, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![3992, 4048, 6760, 6800], 6⟩, ⟨⟨14269226, 0⟩, ⟨16000000, 0⟩, ⟨14269224, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![5328, 5392, 8968, 9112], 8⟩, ⟨⟨14269226, 0⟩, ⟨16000000, 0⟩, ⟨14269222, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩⟩⟩]

theorem w150D4Samples0042Chunk01_first : w150D4Samples0042Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0042Chunk01_second : w150D4Samples0042Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0042Chunk01_third : w150D4Samples0042Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0042Chunk01_fourth : w150D4Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0042Chunk01_fifth : w150D4Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0042Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3980, 4044, 6778, 6798], 6⟩, ⟨⟨17538458, 0⟩, ⟨16000000, 0⟩, ⟨17538454, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2676, 3126, 3138, 5460], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨5333336, 0⟩, ⟨9941668, 0⟩⟩⟩,
  ⟨⟨![6000, 6406, 6658, 13336], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨5333336, 0⟩, ⟨9941668, 0⟩⟩⟩]

theorem w150D4Samples0042Chunk02_first : w150D4Samples0042Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0042Chunk02_second : w150D4Samples0042Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0042Chunk02_third : w150D4Samples0042Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0042Chunk02_fourth : w150D4Samples0042Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0042Chunk02_fifth : w150D4Samples0042Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0042 : List (SampleRow 4) :=
  w150D4Samples0042Chunk01 ++ w150D4Samples0042Chunk02

theorem w150D4Samples0042_first {row : SampleRow 4} (h : row ∈ w150D4Samples0042) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0042.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0042, List.all_append, Bool.and_self,
      w150D4Samples0042Chunk01_first, w150D4Samples0042Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0042_second {row : SampleRow 4} (h : row ∈ w150D4Samples0042) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0042.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0042, List.all_append, Bool.and_self,
      w150D4Samples0042Chunk01_second, w150D4Samples0042Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0042_third {row : SampleRow 4} (h : row ∈ w150D4Samples0042) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0042.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0042, List.all_append, Bool.and_self,
      w150D4Samples0042Chunk01_third, w150D4Samples0042Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0042_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0042) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0042.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0042, List.all_append, Bool.and_self,
      w150D4Samples0042Chunk01_fourth, w150D4Samples0042Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0042_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0042) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0042.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0042, List.all_append, Bool.and_self,
      w150D4Samples0042Chunk01_fifth, w150D4Samples0042Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0043Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3996, 4066, 4086, 9452], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 130666664⟩, ⟨1347438, 0⟩⟩⟩,
  ⟨⟨![3996, 4512, 5196, 7896], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨14666666, 0⟩, ⟨2487180, 0⟩⟩⟩,
  ⟨⟨![6660, 7216, 8560, 13564], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666666, 0⟩, ⟨2487180, 0⟩⟩⟩,
  ⟨⟨![4008, 4374, 5034, 8184], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666666, 0⟩, ⟨8877564, 0⟩⟩⟩,
  ⟨⟨![3996, 4264, 4924, 8416], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨10666666, 0⟩, ⟨8877564, 0⟩⟩⟩]

theorem w150D4Samples0043Chunk01_first : w150D4Samples0043Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0043Chunk01_second : w150D4Samples0043Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0043Chunk01_third : w150D4Samples0043Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0043Chunk01_fourth : w150D4Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0043Chunk01_fifth : w150D4Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0043Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3984, 4404, 5424, 7788], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6666666, 0⟩, ⟨6174360, 0⟩⟩⟩,
  ⟨⟨![5342, 5742, 7262, 10454], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3984, 4074, 5424, 8118], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨2666666, 0⟩, ⟨6174360, 0⟩⟩⟩]

theorem w150D4Samples0043Chunk02_first : w150D4Samples0043Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0043Chunk02_second : w150D4Samples0043Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0043Chunk02_third : w150D4Samples0043Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0043Chunk02_fourth : w150D4Samples0043Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0043Chunk02_fifth : w150D4Samples0043Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0043 : List (SampleRow 4) :=
  w150D4Samples0043Chunk01 ++ w150D4Samples0043Chunk02

theorem w150D4Samples0043_first {row : SampleRow 4} (h : row ∈ w150D4Samples0043) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0043.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0043, List.all_append, Bool.and_self,
      w150D4Samples0043Chunk01_first, w150D4Samples0043Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0043_second {row : SampleRow 4} (h : row ∈ w150D4Samples0043) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0043.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0043, List.all_append, Bool.and_self,
      w150D4Samples0043Chunk01_second, w150D4Samples0043Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0043_third {row : SampleRow 4} (h : row ∈ w150D4Samples0043) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0043.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0043, List.all_append, Bool.and_self,
      w150D4Samples0043Chunk01_third, w150D4Samples0043Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0043_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0043) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0043.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0043, List.all_append, Bool.and_self,
      w150D4Samples0043Chunk01_fourth, w150D4Samples0043Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0043_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0043) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0043.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0043, List.all_append, Bool.and_self,
      w150D4Samples0043Chunk01_fifth, w150D4Samples0043Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
