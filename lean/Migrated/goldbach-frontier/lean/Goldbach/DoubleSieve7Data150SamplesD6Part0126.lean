import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0545Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3742, 3789, 3883, 5455, 5549, 6382], 8⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 109077002⟩, ⟨78000118, 0⟩, ⟨109429460, 0⟩⟩⟩]

theorem w150D6Samples0545Chunk01_first : w150D6Samples0545Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk01_second : w150D6Samples0545Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk01_third : w150D6Samples0545Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk01_fourth : w150D6Samples0545Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk01_fifth : w150D6Samples0545Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0545Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3228, 3360, 4632, 4644, 4656, 4680], 7⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨376307590, 0⟩, ⟨0, 514666714⟩, ⟨132854698, 0⟩⟩⟩]

theorem w150D6Samples0545Chunk02_first : w150D6Samples0545Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk02_second : w150D6Samples0545Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk02_third : w150D6Samples0545Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk02_fourth : w150D6Samples0545Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk02_fifth : w150D6Samples0545Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0545Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2784, 2832, 3972, 3984, 4008, 4020], 6⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨376307590, 0⟩, ⟨0, 514666714⟩, ⟨132854698, 0⟩⟩⟩]

theorem w150D6Samples0545Chunk03_first : w150D6Samples0545Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk03_second : w150D6Samples0545Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk03_third : w150D6Samples0545Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk03_fourth : w150D6Samples0545Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0545Chunk03_fifth : w150D6Samples0545Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0545 : List (SampleRow 6) :=
  w150D6Samples0545Chunk01 ++ w150D6Samples0545Chunk02 ++ w150D6Samples0545Chunk03

theorem w150D6Samples0545_first {row : SampleRow 6} (h : row ∈ w150D6Samples0545) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0545.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0545, List.all_append, Bool.and_self,
      w150D6Samples0545Chunk01_first, w150D6Samples0545Chunk02_first, w150D6Samples0545Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0545_second {row : SampleRow 6} (h : row ∈ w150D6Samples0545) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0545.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0545, List.all_append, Bool.and_self,
      w150D6Samples0545Chunk01_second, w150D6Samples0545Chunk02_second, w150D6Samples0545Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0545_third {row : SampleRow 6} (h : row ∈ w150D6Samples0545) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0545.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0545, List.all_append, Bool.and_self,
      w150D6Samples0545Chunk01_third, w150D6Samples0545Chunk02_third, w150D6Samples0545Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0545_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0545) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0545.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0545, List.all_append, Bool.and_self,
      w150D6Samples0545Chunk01_fourth, w150D6Samples0545Chunk02_fourth, w150D6Samples0545Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0545_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0545) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0545.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0545, List.all_append, Bool.and_self,
      w150D6Samples0545Chunk01_fifth, w150D6Samples0545Chunk02_fifth, w150D6Samples0545Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0546Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2796, 2820, 3972, 3990, 4002, 4020], 6⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨376307590, 0⟩, ⟨0, 514666714⟩, ⟨132854698, 0⟩⟩⟩]

theorem w150D6Samples0546Chunk01_first : w150D6Samples0546Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk01_second : w150D6Samples0546Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk01_third : w150D6Samples0546Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk01_fourth : w150D6Samples0546Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk01_fifth : w150D6Samples0546Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0546Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2790, 2802, 3972, 4002, 4014, 4020], 6⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨376307590, 0⟩, ⟨0, 514666714⟩, ⟨132854698, 0⟩⟩⟩]

theorem w150D6Samples0546Chunk02_first : w150D6Samples0546Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk02_second : w150D6Samples0546Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk02_third : w150D6Samples0546Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk02_fourth : w150D6Samples0546Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk02_fifth : w150D6Samples0546Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0546Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2814, 2826, 3972, 3978, 3990, 4020], 6⟩, ⟨⟨0, 195384692⟩, ⟨0, 240000000⟩, ⟨376307590, 0⟩, ⟨0, 514666714⟩, ⟨132854698, 0⟩⟩⟩]

theorem w150D6Samples0546Chunk03_first : w150D6Samples0546Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk03_second : w150D6Samples0546Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk03_third : w150D6Samples0546Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk03_fourth : w150D6Samples0546Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0546Chunk03_fifth : w150D6Samples0546Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0546 : List (SampleRow 6) :=
  w150D6Samples0546Chunk01 ++ w150D6Samples0546Chunk02 ++ w150D6Samples0546Chunk03

theorem w150D6Samples0546_first {row : SampleRow 6} (h : row ∈ w150D6Samples0546) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0546.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0546, List.all_append, Bool.and_self,
      w150D6Samples0546Chunk01_first, w150D6Samples0546Chunk02_first, w150D6Samples0546Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0546_second {row : SampleRow 6} (h : row ∈ w150D6Samples0546) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0546.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0546, List.all_append, Bool.and_self,
      w150D6Samples0546Chunk01_second, w150D6Samples0546Chunk02_second, w150D6Samples0546Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0546_third {row : SampleRow 6} (h : row ∈ w150D6Samples0546) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0546.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0546, List.all_append, Bool.and_self,
      w150D6Samples0546Chunk01_third, w150D6Samples0546Chunk02_third, w150D6Samples0546Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0546_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0546) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0546.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0546, List.all_append, Bool.and_self,
      w150D6Samples0546Chunk01_fourth, w150D6Samples0546Chunk02_fourth, w150D6Samples0546Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0546_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0546) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0546.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0546, List.all_append, Bool.and_self,
      w150D6Samples0546Chunk01_fifth, w150D6Samples0546Chunk02_fifth, w150D6Samples0546Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
