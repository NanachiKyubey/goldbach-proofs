import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0040Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2397, 3066, 3144, 3852, 5541], 5⟩, ⟨⟨4615354, 0⟩, ⟨0, 0⟩, ⟨9999976, 0⟩, ⟨12000042, 0⟩, ⟨7491438, 0⟩⟩⟩,
  ⟨⟨![2397, 3105, 3261, 3852, 5385], 5⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨461514, 0⟩, ⟨10000042, 0⟩, ⟨20245712, 0⟩⟩⟩,
  ⟨⟨![4668, 5220, 5745, 6918, 9849], 9⟩, ⟨⟨1999970, 0⟩, ⟨0, 0⟩, ⟨9999976, 0⟩, ⟨7333376, 0⟩, ⟨8207250, 0⟩⟩⟩]

theorem w150D5Samples0040Chunk01_first : w150D5Samples0040Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0040Chunk01_second : w150D5Samples0040Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0040Chunk01_third : w150D5Samples0040Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0040Chunk01_fourth : w150D5Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0040Chunk01_fifth : w150D5Samples0040Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0040Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2634, 3183, 3261, 3774, 5148], 5⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨2666710, 0⟩, ⟨14346140, 0⟩⟩⟩,
  ⟨⟨![4017, 5046, 5202, 6132, 8403], 8⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨461514, 0⟩, ⟨5333376, 0⟩, ⟨20961524, 0⟩⟩⟩]

theorem w150D5Samples0040Chunk02_first : w150D5Samples0040Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0040Chunk02_second : w150D5Samples0040Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0040Chunk02_third : w150D5Samples0040Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0040Chunk02_fourth : w150D5Samples0040Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0040Chunk02_fifth : w150D5Samples0040Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0040 : List (SampleRow 5) :=
  w150D5Samples0040Chunk01 ++ w150D5Samples0040Chunk02

theorem w150D5Samples0040_first {row : SampleRow 5} (h : row ∈ w150D5Samples0040) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0040.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0040, List.all_append, Bool.and_self,
      w150D5Samples0040Chunk01_first, w150D5Samples0040Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0040_second {row : SampleRow 5} (h : row ∈ w150D5Samples0040) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0040.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0040, List.all_append, Bool.and_self,
      w150D5Samples0040Chunk01_second, w150D5Samples0040Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0040_third {row : SampleRow 5} (h : row ∈ w150D5Samples0040) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0040.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0040, List.all_append, Bool.and_self,
      w150D5Samples0040Chunk01_third, w150D5Samples0040Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0040_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0040) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0040.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0040, List.all_append, Bool.and_self,
      w150D5Samples0040Chunk01_fourth, w150D5Samples0040Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0040_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0040) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0040.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0040, List.all_append, Bool.and_self,
      w150D5Samples0040Chunk01_fifth, w150D5Samples0040Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0041Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10969, 11760, 12139, 13372, 20160], 19⟩, ⟨⟨0, 4615414⟩, ⟨0, 0⟩, ⟨7230744, 0⟩, ⟨44, 0⟩, ⟨2307678, 0⟩⟩⟩]

theorem w150D5Samples0041Chunk01_first : w150D5Samples0041Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0041Chunk01_second : w150D5Samples0041Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0041Chunk01_third : w150D5Samples0041Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0041Chunk01_fourth : w150D5Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0041Chunk01_fifth : w150D5Samples0041Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0041 : List (SampleRow 5) :=
  w150D5Samples0041Chunk01

theorem w150D5Samples0041_first {row : SampleRow 5} (h : row ∈ w150D5Samples0041) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0041.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0041, List.all_append, Bool.and_self,
      w150D5Samples0041Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0041_second {row : SampleRow 5} (h : row ∈ w150D5Samples0041) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0041.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0041, List.all_append, Bool.and_self,
      w150D5Samples0041Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0041_third {row : SampleRow 5} (h : row ∈ w150D5Samples0041) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0041.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0041, List.all_append, Bool.and_self,
      w150D5Samples0041Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0041_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0041) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0041.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0041, List.all_append, Bool.and_self,
      w150D5Samples0041Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0041_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0041) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0041.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0041, List.all_append, Bool.and_self,
      w150D5Samples0041Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0042Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8675, 9548, 10112, 12036, 17229], 16⟩, ⟨⟨0, 615414⟩, ⟨0, 0⟩, ⟨9999976, 0⟩, ⟨2666710, 0⟩, ⟨8923062, 0⟩⟩⟩,
  ⟨⟨![3816, 4860, 5028, 6120, 8976], 8⟩, ⟨⟨2076890, 0⟩, ⟨0, 0⟩, ⟨7461514, 0⟩, ⟨12000042, 0⟩, ⟨7491438, 0⟩⟩⟩]

theorem w150D5Samples0042Chunk01_first : w150D5Samples0042Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0042Chunk01_second : w150D5Samples0042Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0042Chunk01_third : w150D5Samples0042Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0042Chunk01_fourth : w150D5Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0042Chunk01_fifth : w150D5Samples0042Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0042 : List (SampleRow 5) :=
  w150D5Samples0042Chunk01

theorem w150D5Samples0042_first {row : SampleRow 5} (h : row ∈ w150D5Samples0042) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0042.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0042, List.all_append, Bool.and_self,
      w150D5Samples0042Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0042_second {row : SampleRow 5} (h : row ∈ w150D5Samples0042) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0042.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0042, List.all_append, Bool.and_self,
      w150D5Samples0042Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0042_third {row : SampleRow 5} (h : row ∈ w150D5Samples0042) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0042.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0042, List.all_append, Bool.and_self,
      w150D5Samples0042Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0042_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0042) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0042.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0042, List.all_append, Bool.and_self,
      w150D5Samples0042Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0042_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0042) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0042.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0042, List.all_append, Bool.and_self,
      w150D5Samples0042Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0043Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6168, 6888, 7584, 9096, 13464], 12⟩, ⟨⟨0, 538494⟩, ⟨0, 0⟩, ⟨7461514, 0⟩, ⟨7333376, 0⟩, ⟨8207250, 0⟩⟩⟩,
  ⟨⟨![6170, 6702, 6968, 7460, 12300], 11⟩, ⟨⟨0, 3153878⟩, ⟨0, 0⟩, ⟨8692282, 0⟩, ⟨44, 0⟩, ⟨2307678, 0⟩⟩⟩]

theorem w150D5Samples0043Chunk01_first : w150D5Samples0043Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0043Chunk01_second : w150D5Samples0043Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0043Chunk01_third : w150D5Samples0043Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0043Chunk01_fourth : w150D5Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0043Chunk01_fifth : w150D5Samples0043Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0043 : List (SampleRow 5) :=
  w150D5Samples0043Chunk01

theorem w150D5Samples0043_first {row : SampleRow 5} (h : row ∈ w150D5Samples0043) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0043.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0043, List.all_append, Bool.and_self,
      w150D5Samples0043Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0043_second {row : SampleRow 5} (h : row ∈ w150D5Samples0043) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0043.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0043, List.all_append, Bool.and_self,
      w150D5Samples0043Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0043_third {row : SampleRow 5} (h : row ∈ w150D5Samples0043) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0043.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0043, List.all_append, Bool.and_self,
      w150D5Samples0043Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0043_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0043) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0043.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0043, List.all_append, Bool.and_self,
      w150D5Samples0043Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0043_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0043) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0043.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0043, List.all_append, Bool.and_self,
      w150D5Samples0043Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0044Chunk01 : List (SampleRow 5) := [
  ⟨⟨![11492, 12516, 13028, 14984, 23580], 21⟩, ⟨⟨0, 3153878⟩, ⟨0, 0⟩, ⟨7461514, 0⟩, ⟨2666710, 0⟩, ⟨8923062, 0⟩⟩⟩,
  ⟨⟨![4180, 4258, 4621, 6210, 9531], 8⟩, ⟨⟨2615354, 0⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨16666708, 0⟩, ⟨6775626, 0⟩⟩⟩]

theorem w150D5Samples0044Chunk01_first : w150D5Samples0044Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0044Chunk01_second : w150D5Samples0044Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0044Chunk01_third : w150D5Samples0044Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0044Chunk01_fourth : w150D5Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0044Chunk01_fifth : w150D5Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0044 : List (SampleRow 5) :=
  w150D5Samples0044Chunk01

theorem w150D5Samples0044_first {row : SampleRow 5} (h : row ∈ w150D5Samples0044) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0044.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0044, List.all_append, Bool.and_self,
      w150D5Samples0044Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0044_second {row : SampleRow 5} (h : row ∈ w150D5Samples0044) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0044.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0044, List.all_append, Bool.and_self,
      w150D5Samples0044Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0044_third {row : SampleRow 5} (h : row ∈ w150D5Samples0044) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0044.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0044, List.all_append, Bool.and_self,
      w150D5Samples0044Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0044_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0044) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0044.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0044, List.all_append, Bool.and_self,
      w150D5Samples0044Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0044_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0044) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0044.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0044, List.all_append, Bool.and_self,
      w150D5Samples0044Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0045Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2526, 2544, 3027, 3912, 5991], 5⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨23111152, 0⟩, ⟨16455966, 0⟩⟩⟩,
  ⟨⟨![7845, 9183, 9687, 12162, 18723], 16⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨12000042, 0⟩, ⟨7491438, 0⟩⟩⟩]

theorem w150D5Samples0045Chunk01_first : w150D5Samples0045Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0045Chunk01_second : w150D5Samples0045Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0045Chunk01_third : w150D5Samples0045Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0045Chunk01_fourth : w150D5Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0045Chunk01_fifth : w150D5Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0045 : List (SampleRow 5) :=
  w150D5Samples0045Chunk01

theorem w150D5Samples0045_first {row : SampleRow 5} (h : row ∈ w150D5Samples0045) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0045.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0045, List.all_append, Bool.and_self,
      w150D5Samples0045Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0045_second {row : SampleRow 5} (h : row ∈ w150D5Samples0045) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0045.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0045, List.all_append, Bool.and_self,
      w150D5Samples0045Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0045_third {row : SampleRow 5} (h : row ∈ w150D5Samples0045) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0045.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0045, List.all_append, Bool.and_self,
      w150D5Samples0045Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0045_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0045) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0045.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0045, List.all_append, Bool.and_self,
      w150D5Samples0045Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0045_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0045) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0045.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0045, List.all_append, Bool.and_self,
      w150D5Samples0045Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
