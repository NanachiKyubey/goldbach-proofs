import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0001Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3834, 3888, 3915, 3933, 6030], 6⟩, ⟨⟨0, 4615420⟩, ⟨0, 0⟩, ⟨307662, 0⟩, ⟨44, 0⟩, ⟨9230748, 0⟩⟩⟩,
  ⟨⟨![5489, 5699, 5804, 5874, 9534], 9⟩, ⟨⟨0, 4615420⟩, ⟨0, 0⟩, ⟨307662, 0⟩, ⟨44, 0⟩, ⟨9230748, 0⟩⟩⟩,
  ⟨⟨![4605, 4929, 5091, 5199, 8976], 8⟩, ⟨⟨0, 6307730⟩, ⟨0, 0⟩, ⟨0, 1384646⟩, ⟨44, 0⟩, ⟨9230748, 0⟩⟩⟩]

theorem w150D5Samples0001Chunk01_first : w150D5Samples0001Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0001Chunk01_second : w150D5Samples0001Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0001Chunk01_third : w150D5Samples0001Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0001Chunk01_fourth : w150D5Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0001Chunk01_fifth : w150D5Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0001Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2298, 3216, 3252, 3270, 5964], 5⟩, ⟨⟨18461500, 0⟩, ⟨0, 0⟩, ⟨17846120, 0⟩, ⟨36000038, 0⟩, ⟨19461510, 0⟩⟩⟩,
  ⟨⟨![2334, 3192, 3228, 3282, 5964], 5⟩, ⟨⟨13230732, 0⟩, ⟨0, 0⟩, ⟨13230736, 0⟩, ⟨26666706, 0⟩, ⟨22666638, 0⟩⟩⟩]

theorem w150D5Samples0001Chunk02_first : w150D5Samples0001Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0001Chunk02_second : w150D5Samples0001Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0001Chunk02_third : w150D5Samples0001Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0001Chunk02_fourth : w150D5Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0001Chunk02_fifth : w150D5Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0001 : List (SampleRow 5) :=
  w150D5Samples0001Chunk01 ++ w150D5Samples0001Chunk02

theorem w150D5Samples0001_first {row : SampleRow 5} (h : row ∈ w150D5Samples0001) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0001.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0001, List.all_append, Bool.and_self,
      w150D5Samples0001Chunk01_first, w150D5Samples0001Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0001_second {row : SampleRow 5} (h : row ∈ w150D5Samples0001) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0001.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0001, List.all_append, Bool.and_self,
      w150D5Samples0001Chunk01_second, w150D5Samples0001Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0001_third {row : SampleRow 5} (h : row ∈ w150D5Samples0001) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0001.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0001, List.all_append, Bool.and_self,
      w150D5Samples0001Chunk01_third, w150D5Samples0001Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0001_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0001) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0001.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0001, List.all_append, Bool.and_self,
      w150D5Samples0001Chunk01_fourth, w150D5Samples0001Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0001_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0001) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0001.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0001, List.all_append, Bool.and_self,
      w150D5Samples0001Chunk01_fifth, w150D5Samples0001Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0002Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4206, 4650, 5172, 5244, 9528], 8⟩, ⟨⟨3999964, 0⟩, ⟨0, 0⟩, ⟨5846122, 0⟩, ⟨14666708, 0⟩, ⟨19256384, 0⟩⟩⟩,
  ⟨⟨![3870, 4986, 5172, 5244, 9528], 8⟩, ⟨⟨7999964, 0⟩, ⟨0, 0⟩, ⟨8615352, 0⟩, ⟨17333374, 0⟩, ⟨25871766, 0⟩⟩⟩,
  ⟨⟨![4540, 4888, 5062, 5178, 9132], 8⟩, ⟨⟨0, 9230804⟩, ⟨0, 0⟩, ⟨0, 4307722⟩, ⟨44, 0⟩, ⟨9230748, 0⟩⟩⟩]

theorem w150D5Samples0002Chunk01_first : w150D5Samples0002Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0002Chunk01_second : w150D5Samples0002Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0002Chunk01_third : w150D5Samples0002Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0002Chunk01_fourth : w150D5Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0002Chunk01_fifth : w150D5Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0002Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3940, 4180, 4300, 4560, 8220], 7⟩, ⟨⟨0, 5230804⟩, ⟨0, 0⟩, ⟨0, 1538492⟩, ⟨2666710, 0⟩, ⟨15846130, 0⟩⟩⟩]

theorem w150D5Samples0002Chunk02_first : w150D5Samples0002Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0002Chunk02_second : w150D5Samples0002Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0002Chunk02_third : w150D5Samples0002Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0002Chunk02_fourth : w150D5Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0002Chunk02_fifth : w150D5Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0002 : List (SampleRow 5) :=
  w150D5Samples0002Chunk01 ++ w150D5Samples0002Chunk02

theorem w150D5Samples0002_first {row : SampleRow 5} (h : row ∈ w150D5Samples0002) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0002.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0002, List.all_append, Bool.and_self,
      w150D5Samples0002Chunk01_first, w150D5Samples0002Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0002_second {row : SampleRow 5} (h : row ∈ w150D5Samples0002) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0002.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0002, List.all_append, Bool.and_self,
      w150D5Samples0002Chunk01_second, w150D5Samples0002Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0002_third {row : SampleRow 5} (h : row ∈ w150D5Samples0002) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0002.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0002, List.all_append, Bool.and_self,
      w150D5Samples0002Chunk01_third, w150D5Samples0002Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0002_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0002) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0002.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0002, List.all_append, Bool.and_self,
      w150D5Samples0002Chunk01_fourth, w150D5Samples0002Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0002_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0002) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0002.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0002, List.all_append, Bool.and_self,
      w150D5Samples0002Chunk01_fifth, w150D5Samples0002Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0003Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5946, 6510, 6972, 7164, 13008], 11⟩, ⟨⟨0, 1230804⟩, ⟨0, 0⟩, ⟨1230738, 0⟩, ⟨5333376, 0⟩, ⟨22461512, 0⟩⟩⟩,
  ⟨⟨![4554, 5622, 5712, 5844, 10668], 9⟩, ⟨⟨2769196, 0⟩, ⟨0, 0⟩, ⟨3999968, 0⟩, ⟨8000042, 0⟩, ⟨29076894, 0⟩⟩⟩,
  ⟨⟨![3726, 4806, 5022, 5130, 10116], 8⟩, ⟨⟨18461500, 0⟩, ⟨0, 0⟩, ⟨17846120, 0⟩, ⟨28000038, 0⟩, ⟨19461510, 0⟩⟩⟩]

theorem w150D5Samples0003Chunk01_first : w150D5Samples0003Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0003Chunk01_second : w150D5Samples0003Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0003Chunk01_third : w150D5Samples0003Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0003Chunk01_fourth : w150D5Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0003Chunk01_fifth : w150D5Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0003 : List (SampleRow 5) :=
  w150D5Samples0003Chunk01

theorem w150D5Samples0003_first {row : SampleRow 5} (h : row ∈ w150D5Samples0003) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0003.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0003, List.all_append, Bool.and_self,
      w150D5Samples0003Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0003_second {row : SampleRow 5} (h : row ∈ w150D5Samples0003) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0003.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0003, List.all_append, Bool.and_self,
      w150D5Samples0003Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0003_third {row : SampleRow 5} (h : row ∈ w150D5Samples0003) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0003.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0003, List.all_append, Bool.and_self,
      w150D5Samples0003Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0003_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0003) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0003.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0003, List.all_append, Bool.and_self,
      w150D5Samples0003Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0003_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0003) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0003.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0003, List.all_append, Bool.and_self,
      w150D5Samples0003Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
