import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0052Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4968, 5601, 5811, 7536, 12084], 10⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨4000042, 0⟩, ⟨7491438, 0⟩⟩⟩,
  ⟨⟨![5778, 6414, 7374, 8964, 14670], 12⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨10444486, 0⟩, ⟨17171778, 0⟩⟩⟩]

theorem w150D5Samples0052Chunk01_first : w150D5Samples0052Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0052Chunk01_second : w150D5Samples0052Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0052Chunk01_third : w150D5Samples0052Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0052Chunk01_fourth : w150D5Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0052Chunk01_fifth : w150D5Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0052 : List (SampleRow 5) :=
  w150D5Samples0052Chunk01

theorem w150D5Samples0052_first {row : SampleRow 5} (h : row ∈ w150D5Samples0052) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0052.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0052, List.all_append, Bool.and_self,
      w150D5Samples0052Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0052_second {row : SampleRow 5} (h : row ∈ w150D5Samples0052) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0052.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0052, List.all_append, Bool.and_self,
      w150D5Samples0052Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0052_third {row : SampleRow 5} (h : row ∈ w150D5Samples0052) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0052.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0052, List.all_append, Bool.and_self,
      w150D5Samples0052Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0052_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0052) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0052.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0052, List.all_append, Bool.and_self,
      w150D5Samples0052Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0052_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0052) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0052.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0052, List.all_append, Bool.and_self,
      w150D5Samples0052Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0053Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6240, 7368, 7880, 9006, 16306], 13⟩, ⟨⟨7999970, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨16888930, 0⟩, ⟨26852118, 0⟩⟩⟩,
  ⟨⟨![6478, 6782, 7390, 8894, 17256], 13⟩, ⟨⟨14615354, 0⟩, ⟨0, 0⟩, ⟨9307666, 0⟩, ⟨28000040, 0⟩, ⟨35816646, 0⟩⟩⟩]

theorem w150D5Samples0053Chunk01_first : w150D5Samples0053Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0053Chunk01_second : w150D5Samples0053Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0053Chunk01_third : w150D5Samples0053Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0053Chunk01_fourth : w150D5Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0053Chunk01_fifth : w150D5Samples0053Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0053 : List (SampleRow 5) :=
  w150D5Samples0053Chunk01

theorem w150D5Samples0053_first {row : SampleRow 5} (h : row ∈ w150D5Samples0053) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0053.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0053, List.all_append, Bool.and_self,
      w150D5Samples0053Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0053_second {row : SampleRow 5} (h : row ∈ w150D5Samples0053) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0053.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0053, List.all_append, Bool.and_self,
      w150D5Samples0053Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0053_third {row : SampleRow 5} (h : row ∈ w150D5Samples0053) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0053.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0053, List.all_append, Bool.and_self,
      w150D5Samples0053Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0053_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0053) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0053.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0053, List.all_append, Bool.and_self,
      w150D5Samples0053Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0053_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0053) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0053.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0053, List.all_append, Bool.and_self,
      w150D5Samples0053Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0054Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5691, 5994, 6600, 8870, 16045], 12⟩, ⟨⟨0, 32⟩, ⟨0, 16000000⟩, ⟨0, 846180⟩, ⟨44000040, 0⟩, ⟨38276902, 0⟩⟩⟩,
  ⟨⟨![6234, 6765, 7771, 8816, 17214], 13⟩, ⟨⟨11999970, 0⟩, ⟨0, 0⟩, ⟨9307666, 0⟩, ⟨23333374, 0⟩, ⟨36532458, 0⟩⟩⟩,
  ⟨⟨![2706, 2790, 2916, 3546, 6042], 5⟩, ⟨⟨0, 2615414⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨0, 666624⟩, ⟨8207250, 0⟩⟩⟩]

theorem w150D5Samples0054Chunk01_first : w150D5Samples0054Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0054Chunk01_second : w150D5Samples0054Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0054Chunk01_third : w150D5Samples0054Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0054Chunk01_fourth : w150D5Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0054Chunk01_fifth : w150D5Samples0054Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0054 : List (SampleRow 5) :=
  w150D5Samples0054Chunk01

theorem w150D5Samples0054_first {row : SampleRow 5} (h : row ∈ w150D5Samples0054) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0054.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0054, List.all_append, Bool.and_self,
      w150D5Samples0054Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0054_second {row : SampleRow 5} (h : row ∈ w150D5Samples0054) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0054.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0054, List.all_append, Bool.and_self,
      w150D5Samples0054Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0054_third {row : SampleRow 5} (h : row ∈ w150D5Samples0054) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0054.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0054, List.all_append, Bool.and_self,
      w150D5Samples0054Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0054_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0054) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0054.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0054, List.all_append, Bool.and_self,
      w150D5Samples0054Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0054_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0054) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0054.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0054, List.all_append, Bool.and_self,
      w150D5Samples0054Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0055Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8039, 8529, 10038, 11388, 19606], 16⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨5777820, 0⟩, ⟨17887590, 0⟩⟩⟩,
  ⟨⟨![5962, 6678, 7462, 8144, 14954], 12⟩, ⟨⟨5384586, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨12222264, 0⟩, ⟨27567930, 0⟩⟩⟩]

theorem w150D5Samples0055Chunk01_first : w150D5Samples0055Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0055Chunk01_second : w150D5Samples0055Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0055Chunk01_third : w150D5Samples0055Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0055Chunk01_fourth : w150D5Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0055Chunk01_fifth : w150D5Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0055 : List (SampleRow 5) :=
  w150D5Samples0055Chunk01

theorem w150D5Samples0055_first {row : SampleRow 5} (h : row ∈ w150D5Samples0055) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0055.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0055, List.all_append, Bool.and_self,
      w150D5Samples0055Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0055_second {row : SampleRow 5} (h : row ∈ w150D5Samples0055) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0055.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0055, List.all_append, Bool.and_self,
      w150D5Samples0055Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0055_third {row : SampleRow 5} (h : row ∈ w150D5Samples0055) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0055.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0055, List.all_append, Bool.and_self,
      w150D5Samples0055Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0055_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0055) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0055.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0055, List.all_append, Bool.and_self,
      w150D5Samples0055Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0055_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0055) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0055.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0055, List.all_append, Bool.and_self,
      w150D5Samples0055Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0056Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5431, 5449, 6862, 7454, 14404], 11⟩, ⟨⟨9384586, 0⟩, ⟨0, 0⟩, ⟨9307666, 0⟩, ⟨18666708, 0⟩, ⟨37248270, 0⟩⟩⟩,
  ⟨⟨![5562, 5722, 5802, 6834, 12080], 10⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨0, 5333290⟩, ⟨8923062, 0⟩⟩⟩,
  ⟨⟨![4912, 5156, 5302, 6108, 10922], 9⟩, ⟨⟨0, 1230798⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨1111154, 0⟩, ⟨18603402, 0⟩⟩⟩]

theorem w150D5Samples0056Chunk01_first : w150D5Samples0056Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0056Chunk01_second : w150D5Samples0056Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0056Chunk01_third : w150D5Samples0056Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0056Chunk01_fourth : w150D5Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0056Chunk01_fifth : w150D5Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0056 : List (SampleRow 5) :=
  w150D5Samples0056Chunk01

theorem w150D5Samples0056_first {row : SampleRow 5} (h : row ∈ w150D5Samples0056) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0056.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0056, List.all_append, Bool.and_self,
      w150D5Samples0056Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0056_second {row : SampleRow 5} (h : row ∈ w150D5Samples0056) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0056.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0056, List.all_append, Bool.and_self,
      w150D5Samples0056Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0056_third {row : SampleRow 5} (h : row ∈ w150D5Samples0056) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0056.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0056, List.all_append, Bool.and_self,
      w150D5Samples0056Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0056_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0056) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0056.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0056, List.all_append, Bool.and_self,
      w150D5Samples0056Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0056_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0056) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0056.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0056, List.all_append, Bool.and_self,
      w150D5Samples0056Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
