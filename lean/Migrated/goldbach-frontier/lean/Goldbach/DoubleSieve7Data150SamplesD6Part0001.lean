import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0001Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4599, 6080, 6236, 6314, 6366, 6405], 10⟩, ⟨⟨0, 143077040⟩, ⟨0, 240000000⟩, ⟨0, 66153950⟩, ⟨120000130, 0⟩, ⟨80256330, 0⟩⟩⟩]

theorem w150D6Samples0001Chunk01_first : w150D6Samples0001Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk01_second : w150D6Samples0001Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk01_third : w150D6Samples0001Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk01_fourth : w150D6Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk01_fifth : w150D6Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0001Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2827, 3544, 3700, 3778, 3830, 3921], 6⟩, ⟨⟨0, 153538576⟩, ⟨0, 240000000⟩, ⟨0, 75384718⟩, ⟨101333466, 0⟩, ⟨86666586, 0⟩⟩⟩]

theorem w150D6Samples0001Chunk02_first : w150D6Samples0001Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk02_second : w150D6Samples0001Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk02_third : w150D6Samples0001Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk02_fourth : w150D6Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk02_fifth : w150D6Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0001Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4843, 5833, 6097, 6229, 6455, 6543], 10⟩, ⟨⟨0, 164000112⟩, ⟨0, 240000000⟩, ⟨0, 84615486⟩, ⟨82666802, 0⟩, ⟨93076842, 0⟩⟩⟩]

theorem w150D6Samples0001Chunk03_first : w150D6Samples0001Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk03_second : w150D6Samples0001Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk03_third : w150D6Samples0001Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk03_fourth : w150D6Samples0001Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0001Chunk03_fifth : w150D6Samples0001Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0001 : List (SampleRow 6) :=
  w150D6Samples0001Chunk01 ++ w150D6Samples0001Chunk02 ++ w150D6Samples0001Chunk03

theorem w150D6Samples0001_first {row : SampleRow 6} (h : row ∈ w150D6Samples0001) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0001.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0001, List.all_append, Bool.and_self,
      w150D6Samples0001Chunk01_first, w150D6Samples0001Chunk02_first, w150D6Samples0001Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0001_second {row : SampleRow 6} (h : row ∈ w150D6Samples0001) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0001.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0001, List.all_append, Bool.and_self,
      w150D6Samples0001Chunk01_second, w150D6Samples0001Chunk02_second, w150D6Samples0001Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0001_third {row : SampleRow 6} (h : row ∈ w150D6Samples0001) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0001.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0001, List.all_append, Bool.and_self,
      w150D6Samples0001Chunk01_third, w150D6Samples0001Chunk02_third, w150D6Samples0001Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0001_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0001) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0001.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0001, List.all_append, Bool.and_self,
      w150D6Samples0001Chunk01_fourth, w150D6Samples0001Chunk02_fourth, w150D6Samples0001Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0001_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0001) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0001.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0001, List.all_append, Bool.and_self,
      w150D6Samples0001Chunk01_fifth, w150D6Samples0001Chunk02_fifth, w150D6Samples0001Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0002Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3006, 3492, 3600, 3654, 3906, 3942], 6⟩, ⟨⟨0, 164000112⟩, ⟨0, 240000000⟩, ⟨0, 84615486⟩, ⟨82666802, 0⟩, ⟨93076842, 0⟩⟩⟩]

theorem w150D6Samples0002Chunk01_first : w150D6Samples0002Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0002Chunk01_second : w150D6Samples0002Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0002Chunk01_third : w150D6Samples0002Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0002Chunk01_fourth : w150D6Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0002Chunk01_fifth : w150D6Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0002Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3222, 3276, 3384, 3861, 3915, 3942], 6⟩, ⟨⟨0, 164000112⟩, ⟨0, 240000000⟩, ⟨0, 84615486⟩, ⟨82666802, 0⟩, ⟨93076842, 0⟩⟩⟩]

theorem w150D6Samples0002Chunk02_first : w150D6Samples0002Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0002Chunk02_second : w150D6Samples0002Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0002Chunk02_third : w150D6Samples0002Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0002Chunk02_fourth : w150D6Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0002Chunk02_fifth : w150D6Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0002 : List (SampleRow 6) :=
  w150D6Samples0002Chunk01 ++ w150D6Samples0002Chunk02

theorem w150D6Samples0002_first {row : SampleRow 6} (h : row ∈ w150D6Samples0002) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0002.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0002, List.all_append, Bool.and_self,
      w150D6Samples0002Chunk01_first, w150D6Samples0002Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0002_second {row : SampleRow 6} (h : row ∈ w150D6Samples0002) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0002.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0002, List.all_append, Bool.and_self,
      w150D6Samples0002Chunk01_second, w150D6Samples0002Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0002_third {row : SampleRow 6} (h : row ∈ w150D6Samples0002) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0002.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0002, List.all_append, Bool.and_self,
      w150D6Samples0002Chunk01_third, w150D6Samples0002Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0002_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0002) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0002.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0002, List.all_append, Bool.and_self,
      w150D6Samples0002Chunk01_fourth, w150D6Samples0002Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0002_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0002) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0002.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0002, List.all_append, Bool.and_self,
      w150D6Samples0002Chunk01_fifth, w150D6Samples0002Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0003Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8055, 9207, 9603, 10125, 10239, 10371], 16⟩, ⟨⟨0, 174461648⟩, ⟨0, 240000000⟩, ⟨0, 93846254⟩, ⟨64000138, 0⟩, ⟨99487098, 0⟩⟩⟩]

theorem w150D6Samples0003Chunk01_first : w150D6Samples0003Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0003Chunk01_second : w150D6Samples0003Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0003Chunk01_third : w150D6Samples0003Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0003Chunk01_fourth : w150D6Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0003Chunk01_fifth : w150D6Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0003 : List (SampleRow 6) :=
  w150D6Samples0003Chunk01

theorem w150D6Samples0003_first {row : SampleRow 6} (h : row ∈ w150D6Samples0003) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0003.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0003, List.all_append, Bool.and_self,
      w150D6Samples0003Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0003_second {row : SampleRow 6} (h : row ∈ w150D6Samples0003) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0003.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0003, List.all_append, Bool.and_self,
      w150D6Samples0003Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0003_third {row : SampleRow 6} (h : row ∈ w150D6Samples0003) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0003.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0003, List.all_append, Bool.and_self,
      w150D6Samples0003Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0003_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0003) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0003.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0003, List.all_append, Bool.and_self,
      w150D6Samples0003Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0003_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0003) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0003.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0003, List.all_append, Bool.and_self,
      w150D6Samples0003Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
