import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0403Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8044, 8444, 8484, 9452, 10840, 12336], 16⟩, ⟨⟨0, 174923170⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨101333466, 0⟩, ⟨97424738, 0⟩⟩⟩]

theorem w150D6Samples0403Chunk01_first : w150D6Samples0403Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0403Chunk01_second : w150D6Samples0403Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0403Chunk01_third : w150D6Samples0403Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0403Chunk01_fourth : w150D6Samples0403Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0403Chunk01_fifth : w150D6Samples0403Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0403Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4866, 5376, 5580, 5886, 7095, 7197], 10⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨86666798, 0⟩, ⟨87355508, 0⟩⟩⟩]

theorem w150D6Samples0403Chunk02_first : w150D6Samples0403Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0403Chunk02_second : w150D6Samples0403Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0403Chunk02_third : w150D6Samples0403Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0403Chunk02_fourth : w150D6Samples0403Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0403Chunk02_fifth : w150D6Samples0403Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0403 : List (SampleRow 6) :=
  w150D6Samples0403Chunk01 ++ w150D6Samples0403Chunk02

theorem w150D6Samples0403_first {row : SampleRow 6} (h : row ∈ w150D6Samples0403) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0403.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0403, List.all_append, Bool.and_self,
      w150D6Samples0403Chunk01_first, w150D6Samples0403Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0403_second {row : SampleRow 6} (h : row ∈ w150D6Samples0403) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0403.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0403, List.all_append, Bool.and_self,
      w150D6Samples0403Chunk01_second, w150D6Samples0403Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0403_third {row : SampleRow 6} (h : row ∈ w150D6Samples0403) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0403.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0403, List.all_append, Bool.and_self,
      w150D6Samples0403Chunk01_third, w150D6Samples0403Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0403_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0403) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0403.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0403, List.all_append, Bool.and_self,
      w150D6Samples0403Chunk01_fourth, w150D6Samples0403Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0403_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0403) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0403.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0403, List.all_append, Bool.and_self,
      w150D6Samples0403Chunk01_fifth, w150D6Samples0403Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0404Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8408, 9060, 9452, 10164, 11776, 12340], 17⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨86666798, 0⟩, ⟨87355508, 0⟩⟩⟩]

theorem w150D6Samples0404Chunk01_first : w150D6Samples0404Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0404Chunk01_second : w150D6Samples0404Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0404Chunk01_third : w150D6Samples0404Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0404Chunk01_fourth : w150D6Samples0404Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0404Chunk01_fifth : w150D6Samples0404Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0404Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5002, 5308, 5512, 5954, 7078, 7146], 10⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨86666798, 0⟩, ⟨87355508, 0⟩⟩⟩]

theorem w150D6Samples0404Chunk02_first : w150D6Samples0404Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0404Chunk02_second : w150D6Samples0404Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0404Chunk02_third : w150D6Samples0404Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0404Chunk02_fourth : w150D6Samples0404Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0404Chunk02_fifth : w150D6Samples0404Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0404 : List (SampleRow 6) :=
  w150D6Samples0404Chunk01 ++ w150D6Samples0404Chunk02

theorem w150D6Samples0404_first {row : SampleRow 6} (h : row ∈ w150D6Samples0404) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0404.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0404, List.all_append, Bool.and_self,
      w150D6Samples0404Chunk01_first, w150D6Samples0404Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0404_second {row : SampleRow 6} (h : row ∈ w150D6Samples0404) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0404.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0404, List.all_append, Bool.and_self,
      w150D6Samples0404Chunk01_second, w150D6Samples0404Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0404_third {row : SampleRow 6} (h : row ∈ w150D6Samples0404) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0404.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0404, List.all_append, Bool.and_self,
      w150D6Samples0404Chunk01_third, w150D6Samples0404Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0404_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0404) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0404.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0404, List.all_append, Bool.and_self,
      w150D6Samples0404Chunk01_fourth, w150D6Samples0404Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0404_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0404) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0404.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0404, List.all_append, Bool.and_self,
      w150D6Samples0404Chunk01_fifth, w150D6Samples0404Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0405Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8966, 9484, 10144, 10652, 12200, 13354], 18⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨86666798, 0⟩, ⟨87355508, 0⟩⟩⟩]

theorem w150D6Samples0405Chunk01_first : w150D6Samples0405Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0405Chunk01_second : w150D6Samples0405Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0405Chunk01_third : w150D6Samples0405Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0405Chunk01_fourth : w150D6Samples0405Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0405Chunk01_fifth : w150D6Samples0405Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0405 : List (SampleRow 6) :=
  w150D6Samples0405Chunk01

theorem w150D6Samples0405_first {row : SampleRow 6} (h : row ∈ w150D6Samples0405) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0405.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0405, List.all_append, Bool.and_self,
      w150D6Samples0405Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0405_second {row : SampleRow 6} (h : row ∈ w150D6Samples0405) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0405.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0405, List.all_append, Bool.and_self,
      w150D6Samples0405Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0405_third {row : SampleRow 6} (h : row ∈ w150D6Samples0405) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0405.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0405, List.all_append, Bool.and_self,
      w150D6Samples0405Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0405_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0405) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0405.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0405, List.all_append, Bool.and_self,
      w150D6Samples0405Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0405_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0405) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0405.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0405, List.all_append, Bool.and_self,
      w150D6Samples0405Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0406Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9160, 9748, 9796, 10380, 12192, 13524], 18⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨86666798, 0⟩, ⟨87355508, 0⟩⟩⟩]

theorem w150D6Samples0406Chunk01_first : w150D6Samples0406Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0406Chunk01_second : w150D6Samples0406Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0406Chunk01_third : w150D6Samples0406Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0406Chunk01_fourth : w150D6Samples0406Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0406Chunk01_fifth : w150D6Samples0406Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0406 : List (SampleRow 6) :=
  w150D6Samples0406Chunk01

theorem w150D6Samples0406_first {row : SampleRow 6} (h : row ∈ w150D6Samples0406) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0406.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0406, List.all_append, Bool.and_self,
      w150D6Samples0406Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0406_second {row : SampleRow 6} (h : row ∈ w150D6Samples0406) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0406.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0406, List.all_append, Bool.and_self,
      w150D6Samples0406Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0406_third {row : SampleRow 6} (h : row ∈ w150D6Samples0406) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0406.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0406, List.all_append, Bool.and_self,
      w150D6Samples0406Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0406_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0406) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0406.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0406, List.all_append, Bool.and_self,
      w150D6Samples0406Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0406_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0406) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0406.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0406, List.all_append, Bool.and_self,
      w150D6Samples0406Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
