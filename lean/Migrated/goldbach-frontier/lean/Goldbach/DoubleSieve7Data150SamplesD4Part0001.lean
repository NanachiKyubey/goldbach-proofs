import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0001Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3279, 3288, 3297, 8136], 5⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨12, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![4478, 4553, 4595, 11574], 7⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨12, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![4212, 4401, 4557, 12030], 7⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨12, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![4047, 4326, 4527, 12300], 7⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨12, 0⟩, ⟨2307684, 0⟩⟩⟩,
  ⟨⟨![3344, 3680, 3848, 10728], 6⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨12, 0⟩, ⟨2307684, 0⟩⟩⟩]

theorem w150D4Samples0001Chunk01_first : w150D4Samples0001Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0001Chunk01_second : w150D4Samples0001Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0001Chunk01_third : w150D4Samples0001Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0001Chunk01_fourth : w150D4Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0001Chunk01_fifth : w150D4Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0001Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3256, 3640, 3832, 10872], 6⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨8307682, 0⟩, ⟨2666678, 0⟩, ⟨8923068, 0⟩⟩⟩,
  ⟨⟨![2313, 3201, 3234, 9252], 5⟩, ⟨⟨5230754, 0⟩, ⟨0, 0⟩, ⟨12923066, 0⟩, ⟨12000010, 0⟩, ⟨5717940, 0⟩⟩⟩,
  ⟨⟨![3600, 4113, 4554, 12933], 7⟩, ⟨⟨2615370, 0⟩, ⟨0, 0⟩, ⟨10615374, 0⟩, ⟨7333344, 0⟩, ⟨7320504, 0⟩⟩⟩,
  ⟨⟨![3234, 3576, 3747, 11043], 6⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨8307682, 0⟩, ⟨2666678, 0⟩, ⟨8923068, 0⟩⟩⟩,
  ⟨⟨![3315, 4296, 4419, 13170], 7⟩, ⟨⟨5230754, 0⟩, ⟨0, 0⟩, ⟨12923066, 0⟩, ⟨12000010, 0⟩, ⟨5717940, 0⟩⟩⟩]

theorem w150D4Samples0001Chunk02_first : w150D4Samples0001Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0001Chunk02_second : w150D4Samples0001Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0001Chunk02_third : w150D4Samples0001Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0001Chunk02_fourth : w150D4Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0001Chunk02_fifth : w150D4Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0001 : List (SampleRow 4) :=
  w150D4Samples0001Chunk01 ++ w150D4Samples0001Chunk02

theorem w150D4Samples0001_first {row : SampleRow 4} (h : row ∈ w150D4Samples0001) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0001.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0001, List.all_append, Bool.and_self,
      w150D4Samples0001Chunk01_first, w150D4Samples0001Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0001_second {row : SampleRow 4} (h : row ∈ w150D4Samples0001) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0001.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0001, List.all_append, Bool.and_self,
      w150D4Samples0001Chunk01_second, w150D4Samples0001Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0001_third {row : SampleRow 4} (h : row ∈ w150D4Samples0001) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0001.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0001, List.all_append, Bool.and_self,
      w150D4Samples0001Chunk01_third, w150D4Samples0001Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0001_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0001) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0001.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0001, List.all_append, Bool.and_self,
      w150D4Samples0001Chunk01_fourth, w150D4Samples0001Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0001_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0001) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0001.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0001, List.all_append, Bool.and_self,
      w150D4Samples0001Chunk01_fifth, w150D4Samples0001Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0002Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4659, 5106, 5694, 16941], 9⟩, ⟨⟨2615370, 0⟩, ⟨0, 0⟩, ⟨10615374, 0⟩, ⟨7333344, 0⟩, ⟨7320504, 0⟩⟩⟩,
  ⟨⟨![3294, 3456, 3537, 11313], 6⟩, ⟨⟨0, 14⟩, ⟨0, 0⟩, ⟨8307682, 0⟩, ⟨2666678, 0⟩, ⟨8923068, 0⟩⟩⟩,
  ⟨⟨![4410, 5070, 5397, 17523], 9⟩, ⟨⟨0, 16⟩, ⟨0, 0⟩, ⟨9999990, 0⟩, ⟨12000010, 0⟩, ⟨5717940, 0⟩⟩⟩,
  ⟨⟨![2127, 2172, 2262, 7839], 4⟩, ⟨⟨2615368, 0⟩, ⟨0, 0⟩, ⟨12307682, 0⟩, ⟨16666676, 0⟩, ⟨4115376, 0⟩⟩⟩,
  ⟨⟨![4569, 4764, 5601, 17466], 9⟩, ⟨⟨0, 2615400⟩, ⟨0, 0⟩, ⟨7692298, 0⟩, ⟨7333344, 0⟩, ⟨7320504, 0⟩⟩⟩]

theorem w150D4Samples0002Chunk01_first : w150D4Samples0002Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0002Chunk01_second : w150D4Samples0002Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0002Chunk01_third : w150D4Samples0002Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0002Chunk01_fourth : w150D4Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0002Chunk01_fifth : w150D4Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0002Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2224, 2248, 2260, 7668], 4⟩, ⟨⟨0, 5230784⟩, ⟨0, 0⟩, ⟨5384606, 0⟩, ⟨2666678, 0⟩, ⟨8923068, 0⟩⟩⟩,
  ⟨⟨![3306, 3771, 4212, 13911], 7⟩, ⟨⟨0, 2615400⟩, ⟨0, 24000000⟩, ⟨7384606, 0⟩, ⟨36000010, 0⟩, ⟨5717940, 0⟩⟩⟩,
  ⟨⟨![3005, 3152, 3446, 11997], 6⟩, ⟨⟨0, 16⟩, ⟨0, 24000000⟩, ⟨9692298, 0⟩, ⟨40666676, 0⟩, ⟨4115376, 0⟩⟩⟩,
  ⟨⟨![2394, 2451, 3243, 9912], 5⟩, ⟨⟨0, 5230784⟩, ⟨0, 24000000⟩, ⟨5076914, 0⟩, ⟨31333344, 0⟩, ⟨7320504, 0⟩⟩⟩]

theorem w150D4Samples0002Chunk02_first : w150D4Samples0002Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0002Chunk02_second : w150D4Samples0002Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0002Chunk02_third : w150D4Samples0002Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0002Chunk02_fourth : w150D4Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0002Chunk02_fifth : w150D4Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0002 : List (SampleRow 4) :=
  w150D4Samples0002Chunk01 ++ w150D4Samples0002Chunk02

theorem w150D4Samples0002_first {row : SampleRow 4} (h : row ∈ w150D4Samples0002) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0002.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0002, List.all_append, Bool.and_self,
      w150D4Samples0002Chunk01_first, w150D4Samples0002Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0002_second {row : SampleRow 4} (h : row ∈ w150D4Samples0002) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0002.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0002, List.all_append, Bool.and_self,
      w150D4Samples0002Chunk01_second, w150D4Samples0002Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0002_third {row : SampleRow 4} (h : row ∈ w150D4Samples0002) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0002.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0002, List.all_append, Bool.and_self,
      w150D4Samples0002Chunk01_third, w150D4Samples0002Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0002_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0002) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0002.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0002, List.all_append, Bool.and_self,
      w150D4Samples0002Chunk01_fourth, w150D4Samples0002Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0002_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0002) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0002.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0002, List.all_append, Bool.and_self,
      w150D4Samples0002Chunk01_fifth, w150D4Samples0002Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0003Chunk01 : List (SampleRow 4) := [
  ⟨⟨![1892, 1994, 2198, 8316], 4⟩, ⟨⟨9076906, 0⟩, ⟨0, 0⟩, ⟨9076912, 0⟩, ⟨26000010, 0⟩, ⟨4088452, 0⟩⟩⟩,
  ⟨⟨![5220, 5250, 5328, 13002], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨4, 0⟩, ⟨2962816, 0⟩⟩⟩,
  ⟨⟨![6324, 6498, 6660, 16518], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2307702⟩, ⟨4, 0⟩, ⟨2962816, 0⟩⟩⟩,
  ⟨⟨![5868, 6270, 6660, 17202], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨4, 0⟩, ⟨2962816, 0⟩⟩⟩,
  ⟨⟨![5598, 6180, 6660, 17562], 10⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨4, 0⟩, ⟨2962816, 0⟩⟩⟩]

theorem w150D4Samples0003Chunk01_first : w150D4Samples0003Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0003Chunk01_second : w150D4Samples0003Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0003Chunk01_third : w150D4Samples0003Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0003Chunk01_fourth : w150D4Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0003Chunk01_fifth : w150D4Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0003Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4236, 4932, 5328, 14304], 8⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨4, 0⟩, ⟨2962816, 0⟩⟩⟩,
  ⟨⟨![3036, 3636, 4008, 10920], 6⟩, ⟨⟨0, 10⟩, ⟨0, 0⟩, ⟨7999990, 0⟩, ⟨7333338, 0⟩, ⟨8573928, 0⟩⟩⟩]

theorem w150D4Samples0003Chunk02_first : w150D4Samples0003Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0003Chunk02_second : w150D4Samples0003Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0003Chunk02_third : w150D4Samples0003Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0003Chunk02_fourth : w150D4Samples0003Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0003Chunk02_fifth : w150D4Samples0003Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0003 : List (SampleRow 4) :=
  w150D4Samples0003Chunk01 ++ w150D4Samples0003Chunk02

theorem w150D4Samples0003_first {row : SampleRow 4} (h : row ∈ w150D4Samples0003) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0003.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0003, List.all_append, Bool.and_self,
      w150D4Samples0003Chunk01_first, w150D4Samples0003Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0003_second {row : SampleRow 4} (h : row ∈ w150D4Samples0003) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0003.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0003, List.all_append, Bool.and_self,
      w150D4Samples0003Chunk01_second, w150D4Samples0003Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0003_third {row : SampleRow 4} (h : row ∈ w150D4Samples0003) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0003.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0003, List.all_append, Bool.and_self,
      w150D4Samples0003Chunk01_third, w150D4Samples0003Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0003_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0003) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0003.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0003, List.all_append, Bool.and_self,
      w150D4Samples0003Chunk01_fourth, w150D4Samples0003Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0003_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0003) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0003.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0003, List.all_append, Bool.and_self,
      w150D4Samples0003Chunk01_fifth, w150D4Samples0003Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
