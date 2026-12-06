import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0393Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7316, 7639, 8030, 9016, 10804, 11195], 15⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨110666798, 0⟩, ⟨95993114, 0⟩⟩⟩]

theorem w150D6Samples0393Chunk01_first : w150D6Samples0393Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0393Chunk01_second : w150D6Samples0393Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0393Chunk01_third : w150D6Samples0393Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0393Chunk01_fourth : w150D6Samples0393Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0393Chunk01_fifth : w150D6Samples0393Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0393 : List (SampleRow 6) :=
  w150D6Samples0393Chunk01

theorem w150D6Samples0393_first {row : SampleRow 6} (h : row ∈ w150D6Samples0393) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0393.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0393, List.all_append, Bool.and_self,
      w150D6Samples0393Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0393_second {row : SampleRow 6} (h : row ∈ w150D6Samples0393) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0393.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0393, List.all_append, Bool.and_self,
      w150D6Samples0393Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0393_third {row : SampleRow 6} (h : row ∈ w150D6Samples0393) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0393.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0393, List.all_append, Bool.and_self,
      w150D6Samples0393Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0393_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0393) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0393.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0393, List.all_append, Bool.and_self,
      w150D6Samples0393Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0393_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0393) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0393.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0393, List.all_append, Bool.and_self,
      w150D6Samples0393Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0394Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8816, 9098, 10024, 10764, 12317, 13781], 18⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨110666798, 0⟩, ⟨95993114, 0⟩⟩⟩]

theorem w150D6Samples0394Chunk01_first : w150D6Samples0394Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0394Chunk01_second : w150D6Samples0394Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0394Chunk01_third : w150D6Samples0394Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0394Chunk01_fourth : w150D6Samples0394Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0394Chunk01_fifth : w150D6Samples0394Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0394 : List (SampleRow 6) :=
  w150D6Samples0394Chunk01

theorem w150D6Samples0394_first {row : SampleRow 6} (h : row ∈ w150D6Samples0394) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0394.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0394, List.all_append, Bool.and_self,
      w150D6Samples0394Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0394_second {row : SampleRow 6} (h : row ∈ w150D6Samples0394) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0394.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0394, List.all_append, Bool.and_self,
      w150D6Samples0394Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0394_third {row : SampleRow 6} (h : row ∈ w150D6Samples0394) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0394.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0394, List.all_append, Bool.and_self,
      w150D6Samples0394Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0394_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0394) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0394.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0394, List.all_append, Bool.and_self,
      w150D6Samples0394Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0394_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0394) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0394.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0394, List.all_append, Bool.and_self,
      w150D6Samples0394Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0395Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7054, 7320, 7501, 8171, 9496, 10858], 14⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 94307774⟩, ⟨110666798, 0⟩, ⟨95993114, 0⟩⟩⟩]

theorem w150D6Samples0395Chunk01_first : w150D6Samples0395Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0395Chunk01_second : w150D6Samples0395Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0395Chunk01_third : w150D6Samples0395Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0395Chunk01_fourth : w150D6Samples0395Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0395Chunk01_fifth : w150D6Samples0395Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0395Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4917, 5325, 5580, 5784, 7146, 7248], 10⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨96000130, 0⟩, ⟨85923884, 0⟩⟩⟩]

theorem w150D6Samples0395Chunk02_first : w150D6Samples0395Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0395Chunk02_second : w150D6Samples0395Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0395Chunk02_third : w150D6Samples0395Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0395Chunk02_fourth : w150D6Samples0395Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0395Chunk02_fifth : w150D6Samples0395Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0395 : List (SampleRow 6) :=
  w150D6Samples0395Chunk01 ++ w150D6Samples0395Chunk02

theorem w150D6Samples0395_first {row : SampleRow 6} (h : row ∈ w150D6Samples0395) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0395.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0395, List.all_append, Bool.and_self,
      w150D6Samples0395Chunk01_first, w150D6Samples0395Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0395_second {row : SampleRow 6} (h : row ∈ w150D6Samples0395) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0395.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0395, List.all_append, Bool.and_self,
      w150D6Samples0395Chunk01_second, w150D6Samples0395Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0395_third {row : SampleRow 6} (h : row ∈ w150D6Samples0395) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0395.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0395, List.all_append, Bool.and_self,
      w150D6Samples0395Chunk01_third, w150D6Samples0395Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0395_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0395) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0395.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0395, List.all_append, Bool.and_self,
      w150D6Samples0395Chunk01_fourth, w150D6Samples0395Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0395_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0395) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0395.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0395, List.all_append, Bool.and_self,
      w150D6Samples0395Chunk01_fifth, w150D6Samples0395Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0396Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4985, 5291, 5546, 5818, 7095, 7265], 10⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨96000130, 0⟩, ⟨85923884, 0⟩⟩⟩]

theorem w150D6Samples0396Chunk01_first : w150D6Samples0396Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0396Chunk01_second : w150D6Samples0396Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0396Chunk01_third : w150D6Samples0396Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0396Chunk01_fourth : w150D6Samples0396Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0396Chunk01_fifth : w150D6Samples0396Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0396Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5053, 5257, 5512, 5852, 7129, 7197], 10⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 84153928⟩, ⟨96000130, 0⟩, ⟨85923884, 0⟩⟩⟩]

theorem w150D6Samples0396Chunk02_first : w150D6Samples0396Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0396Chunk02_second : w150D6Samples0396Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0396Chunk02_third : w150D6Samples0396Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0396Chunk02_fourth : w150D6Samples0396Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0396Chunk02_fifth : w150D6Samples0396Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0396 : List (SampleRow 6) :=
  w150D6Samples0396Chunk01 ++ w150D6Samples0396Chunk02

theorem w150D6Samples0396_first {row : SampleRow 6} (h : row ∈ w150D6Samples0396) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0396.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0396, List.all_append, Bool.and_self,
      w150D6Samples0396Chunk01_first, w150D6Samples0396Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0396_second {row : SampleRow 6} (h : row ∈ w150D6Samples0396) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0396.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0396, List.all_append, Bool.and_self,
      w150D6Samples0396Chunk01_second, w150D6Samples0396Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0396_third {row : SampleRow 6} (h : row ∈ w150D6Samples0396) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0396.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0396, List.all_append, Bool.and_self,
      w150D6Samples0396Chunk01_third, w150D6Samples0396Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0396_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0396) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0396.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0396, List.all_append, Bool.and_self,
      w150D6Samples0396Chunk01_fourth, w150D6Samples0396Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0396_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0396) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0396.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0396, List.all_append, Bool.and_self,
      w150D6Samples0396Chunk01_fifth, w150D6Samples0396Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
