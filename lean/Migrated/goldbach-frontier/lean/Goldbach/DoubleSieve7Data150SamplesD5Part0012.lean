import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0057Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4296, 4648, 4664, 5424, 9768], 8⟩, ⟨⟨2769202, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨7555598, 0⟩, ⟨28283742, 0⟩⟩⟩,
  ⟨⟨![2790, 2798, 2806, 3388, 6218], 5⟩, ⟨⟨6769202, 0⟩, ⟨0, 0⟩, ⟨9307666, 0⟩, ⟨14000042, 0⟩, ⟨37964082, 0⟩⟩⟩,
  ⟨⟨![5362, 5666, 6274, 7442, 14856], 11⟩, ⟨⟨0, 14000032⟩, ⟨0, 48000000⟩, ⟨0, 19307712⟩, ⟨36000040, 0⟩, ⟨35816646, 0⟩⟩⟩]

theorem w150D5Samples0057Chunk01_first : w150D5Samples0057Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0057Chunk01_second : w150D5Samples0057Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0057Chunk01_third : w150D5Samples0057Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0057Chunk01_fourth : w150D5Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0057Chunk01_fifth : w150D5Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0057 : List (SampleRow 5) :=
  w150D5Samples0057Chunk01

theorem w150D5Samples0057_first {row : SampleRow 5} (h : row ∈ w150D5Samples0057) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0057.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0057, List.all_append, Bool.and_self,
      w150D5Samples0057Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0057_second {row : SampleRow 5} (h : row ∈ w150D5Samples0057) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0057.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0057, List.all_append, Bool.and_self,
      w150D5Samples0057Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0057_third {row : SampleRow 5} (h : row ∈ w150D5Samples0057) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0057.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0057, List.all_append, Bool.and_self,
      w150D5Samples0057Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0057_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0057) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0057.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0057, List.all_append, Bool.and_self,
      w150D5Samples0057Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0057_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0057) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0057.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0057, List.all_append, Bool.and_self,
      w150D5Samples0057Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0058Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8134, 8519, 9289, 12158, 23100], 17⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 19923098⟩, ⟨48000040, 0⟩, ⟨38276902, 0⟩⟩⟩,
  ⟨⟨![3652, 4061, 4871, 5412, 10804], 8⟩, ⟨⟨0, 16615416⟩, ⟨0, 48000000⟩, ⟨0, 19307712⟩, ⟨31333374, 0⟩, ⟨36532458, 0⟩⟩⟩,
  ⟨⟨![2283, 2285, 3298, 3382, 6752], 5⟩, ⟨⟨0, 19230800⟩, ⟨0, 48000000⟩, ⟨0, 19307712⟩, ⟨26666708, 0⟩, ⟨37248270, 0⟩⟩⟩]

theorem w150D5Samples0058Chunk01_first : w150D5Samples0058Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0058Chunk01_second : w150D5Samples0058Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0058Chunk01_third : w150D5Samples0058Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0058Chunk01_fourth : w150D5Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0058Chunk01_fifth : w150D5Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0058 : List (SampleRow 5) :=
  w150D5Samples0058Chunk01

theorem w150D5Samples0058_first {row : SampleRow 5} (h : row ∈ w150D5Samples0058) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0058.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0058, List.all_append, Bool.and_self,
      w150D5Samples0058Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0058_second {row : SampleRow 5} (h : row ∈ w150D5Samples0058) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0058.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0058, List.all_append, Bool.and_self,
      w150D5Samples0058Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0058_third {row : SampleRow 5} (h : row ∈ w150D5Samples0058) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0058.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0058, List.all_append, Bool.and_self,
      w150D5Samples0058Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0058_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0058) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0058.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0058, List.all_append, Bool.and_self,
      w150D5Samples0058Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0058_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0058) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0058.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0058, List.all_append, Bool.and_self,
      w150D5Samples0058Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0059Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4774, 4907, 5173, 7200, 13946], 10⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 19923098⟩, ⟨48000040, 0⟩, ⟨38276902, 0⟩⟩⟩,
  ⟨⟨![4829, 5075, 5198, 6654, 7044], 8⟩, ⟨⟨9230730, 0⟩, ⟨0, 0⟩, ⟨0, 21384654⟩, ⟨48000036, 0⟩, ⟨30961524, 0⟩⟩⟩,
  ⟨⟨![6996, 7500, 7752, 10080, 10872], 12⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨0, 21384648⟩, ⟨24000036, 0⟩, ⟨30961524, 0⟩⟩⟩]

theorem w150D5Samples0059Chunk01_first : w150D5Samples0059Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0059Chunk01_second : w150D5Samples0059Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0059Chunk01_third : w150D5Samples0059Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0059Chunk01_fourth : w150D5Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0059Chunk01_fifth : w150D5Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0059 : List (SampleRow 5) :=
  w150D5Samples0059Chunk01

theorem w150D5Samples0059_first {row : SampleRow 5} (h : row ∈ w150D5Samples0059) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0059.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0059, List.all_append, Bool.and_self,
      w150D5Samples0059Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0059_second {row : SampleRow 5} (h : row ∈ w150D5Samples0059) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0059.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0059, List.all_append, Bool.and_self,
      w150D5Samples0059Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0059_third {row : SampleRow 5} (h : row ∈ w150D5Samples0059) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0059.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0059, List.all_append, Bool.and_self,
      w150D5Samples0059Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0059_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0059) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0059.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0059, List.all_append, Bool.and_self,
      w150D5Samples0059Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0059_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0059) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0059.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0059, List.all_append, Bool.and_self,
      w150D5Samples0059Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0060Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4928, 5480, 5756, 8064, 8172], 9⟩, ⟨⟨13230738, 0⟩, ⟨0, 0⟩, ⟨0, 18615416⟩, ⟨26666702, 0⟩, ⟨37576908, 0⟩⟩⟩,
  ⟨⟨![2370, 3075, 3165, 4410, 4980], 5⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨5076892, 0⟩, ⟨20000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![3123, 3393, 3870, 5310, 5904], 6⟩, ⟨⟨11230738, 0⟩, ⟨0, 0⟩, ⟨0, 6769262⟩, ⟨23333368, 0⟩, ⟨26423062, 0⟩⟩⟩]

theorem w150D5Samples0060Chunk01_first : w150D5Samples0060Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0060Chunk01_second : w150D5Samples0060Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0060Chunk01_third : w150D5Samples0060Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0060Chunk01_fourth : w150D5Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0060Chunk01_fifth : w150D5Samples0060Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0060Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3966, 4782, 5100, 7020, 7932], 8⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨2769200, 0⟩, ⟨15333368, 0⟩, ⟨16871780, 0⟩⟩⟩]

theorem w150D5Samples0060Chunk02_first : w150D5Samples0060Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0060Chunk02_second : w150D5Samples0060Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0060Chunk02_third : w150D5Samples0060Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0060Chunk02_fourth : w150D5Samples0060Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0060Chunk02_fifth : w150D5Samples0060Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0060 : List (SampleRow 5) :=
  w150D5Samples0060Chunk01 ++ w150D5Samples0060Chunk02

theorem w150D5Samples0060_first {row : SampleRow 5} (h : row ∈ w150D5Samples0060) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0060.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0060, List.all_append, Bool.and_self,
      w150D5Samples0060Chunk01_first, w150D5Samples0060Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0060_second {row : SampleRow 5} (h : row ∈ w150D5Samples0060) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0060.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0060, List.all_append, Bool.and_self,
      w150D5Samples0060Chunk01_second, w150D5Samples0060Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0060_third {row : SampleRow 5} (h : row ∈ w150D5Samples0060) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0060.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0060, List.all_append, Bool.and_self,
      w150D5Samples0060Chunk01_third, w150D5Samples0060Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0060_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0060) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0060.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0060, List.all_append, Bool.and_self,
      w150D5Samples0060Chunk01_fourth, w150D5Samples0060Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0060_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0060) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0060.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0060, List.all_append, Bool.and_self,
      w150D5Samples0060Chunk01_fifth, w150D5Samples0060Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
