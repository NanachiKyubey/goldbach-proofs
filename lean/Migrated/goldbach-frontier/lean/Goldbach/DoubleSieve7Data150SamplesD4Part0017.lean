import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0057Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4171, 4367, 4556, 8506], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨8000010, 0⟩, ⟨9538464, 0⟩⟩⟩,
  ⟨⟨![3036, 3108, 3528, 4728], 4⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨8000010, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![4170, 4500, 5046, 7884], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨14666676, 0⟩, ⟨5294872, 0⟩⟩⟩,
  ⟨⟨![2874, 2982, 3252, 5292], 4⟩, ⟨⟨0, 9538470⟩, ⟨0, 16000000⟩, ⟨0, 9538466⟩, ⟨21333342, 0⟩, ⟨9897436, 0⟩⟩⟩,
  ⟨⟨![7094, 7388, 8798, 12720], 10⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨8000010, 0⟩, ⟨692308, 0⟩⟩⟩]

theorem w150D4Samples0057Chunk01_first : w150D4Samples0057Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0057Chunk01_second : w150D4Samples0057Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0057Chunk01_third : w150D4Samples0057Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0057Chunk01_fourth : w150D4Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0057Chunk01_fifth : w150D4Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0057Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4060, 4390, 5046, 8104], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨10666676, 0⟩, ⟨5294872, 0⟩⟩⟩,
  ⟨⟨![5515, 5827, 6600, 10858], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨13333342, 0⟩, ⟨9897436, 0⟩⟩⟩,
  ⟨⟨![2706, 2708, 3584, 5402], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨8000010, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![2751, 2845, 3238, 5566], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨13333342, 0⟩, ⟨9897436, 0⟩⟩⟩,
  ⟨⟨![3126, 3138, 3636, 4500], 4⟩, ⟨⟨7846148, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩]

theorem w150D4Samples0057Chunk02_first : w150D4Samples0057Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0057Chunk02_second : w150D4Samples0057Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0057Chunk02_third : w150D4Samples0057Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0057Chunk02_fourth : w150D4Samples0057Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0057Chunk02_fifth : w150D4Samples0057Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0057 : List (SampleRow 4) :=
  w150D4Samples0057Chunk01 ++ w150D4Samples0057Chunk02

theorem w150D4Samples0057_first {row : SampleRow 4} (h : row ∈ w150D4Samples0057) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0057.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0057, List.all_append, Bool.and_self,
      w150D4Samples0057Chunk01_first, w150D4Samples0057Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0057_second {row : SampleRow 4} (h : row ∈ w150D4Samples0057) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0057.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0057, List.all_append, Bool.and_self,
      w150D4Samples0057Chunk01_second, w150D4Samples0057Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0057_third {row : SampleRow 4} (h : row ∈ w150D4Samples0057) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0057.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0057, List.all_append, Bool.and_self,
      w150D4Samples0057Chunk01_third, w150D4Samples0057Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0057_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0057) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0057.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0057, List.all_append, Bool.and_self,
      w150D4Samples0057Chunk01_fourth, w150D4Samples0057Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0057_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0057) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0057.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0057, List.all_append, Bool.and_self,
      w150D4Samples0057Chunk01_fifth, w150D4Samples0057Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0058Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5250, 5418, 6348, 8184], 7⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![5614, 5990, 7248, 9948], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![2991, 3093, 3954, 4362], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![6516, 6956, 8816, 10112], 9⟩, ⟨⟨7846148, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![7126, 7582, 9652, 11640], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩]

theorem w150D4Samples0058Chunk01_first : w150D4Samples0058Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0058Chunk01_second : w150D4Samples0058Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0058Chunk01_third : w150D4Samples0058Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0058Chunk01_fourth : w150D4Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0058Chunk01_fifth : w150D4Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0058Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5519, 5857, 7628, 9796], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![4182, 4520, 6351, 6547], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩]

theorem w150D4Samples0058Chunk02_first : w150D4Samples0058Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0058Chunk02_second : w150D4Samples0058Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0058Chunk02_third : w150D4Samples0058Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0058Chunk02_fourth : w150D4Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0058Chunk02_fifth : w150D4Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0058 : List (SampleRow 4) :=
  w150D4Samples0058Chunk01 ++ w150D4Samples0058Chunk02

theorem w150D4Samples0058_first {row : SampleRow 4} (h : row ∈ w150D4Samples0058) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0058.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0058, List.all_append, Bool.and_self,
      w150D4Samples0058Chunk01_first, w150D4Samples0058Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0058_second {row : SampleRow 4} (h : row ∈ w150D4Samples0058) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0058.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0058, List.all_append, Bool.and_self,
      w150D4Samples0058Chunk01_second, w150D4Samples0058Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0058_third {row : SampleRow 4} (h : row ∈ w150D4Samples0058) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0058.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0058, List.all_append, Bool.and_self,
      w150D4Samples0058Chunk01_third, w150D4Samples0058Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0058_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0058) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0058.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0058, List.all_append, Bool.and_self,
      w150D4Samples0058Chunk01_fourth, w150D4Samples0058Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0058_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0058) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0058.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0058, List.all_append, Bool.and_self,
      w150D4Samples0058Chunk01_fifth, w150D4Samples0058Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0059Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2889, 2991, 4158, 4362], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![4072, 4418, 6398, 6712], 6⟩, ⟨⟨11846148, 0⟩, ⟨16000000, 0⟩, ⟨11846152, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![6214, 6544, 9534, 10108], 9⟩, ⟨⟨7846148, 0⟩, ⟨16000000, 0⟩, ⟨7846152, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![5480, 5624, 8452, 9244], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![2721, 2755, 4090, 4834], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩]

theorem w150D4Samples0059Chunk01_first : w150D4Samples0059Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0059Chunk01_second : w150D4Samples0059Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0059Chunk01_third : w150D4Samples0059Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0059Chunk01_fourth : w150D4Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0059Chunk01_fifth : w150D4Samples0059Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0059Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2712, 2736, 4472, 4480], 4⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![4066, 4078, 6708, 6748], 6⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![2706, 2710, 4468, 4516], 4⟩, ⟨⟨15846148, 0⟩, ⟨16000000, 0⟩, ⟨15846148, 0⟩, ⟨10, 0⟩, ⟨692308, 0⟩⟩⟩,
  ⟨⟨![3042, 3447, 3549, 4362], 4⟩, ⟨⟨25999992, 0⟩, ⟨32000000, 0⟩, ⟨25999996, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5856, 6870, 7090, 8984], 8⟩, ⟨⟨22615374, 0⟩, ⟨32000000, 0⟩, ⟨22615380, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0059Chunk02_first : w150D4Samples0059Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0059Chunk02_second : w150D4Samples0059Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0059Chunk02_third : w150D4Samples0059Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0059Chunk02_fourth : w150D4Samples0059Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0059Chunk02_fifth : w150D4Samples0059Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0059 : List (SampleRow 4) :=
  w150D4Samples0059Chunk01 ++ w150D4Samples0059Chunk02

theorem w150D4Samples0059_first {row : SampleRow 4} (h : row ∈ w150D4Samples0059) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0059.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0059, List.all_append, Bool.and_self,
      w150D4Samples0059Chunk01_first, w150D4Samples0059Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0059_second {row : SampleRow 4} (h : row ∈ w150D4Samples0059) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0059.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0059, List.all_append, Bool.and_self,
      w150D4Samples0059Chunk01_second, w150D4Samples0059Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0059_third {row : SampleRow 4} (h : row ∈ w150D4Samples0059) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0059.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0059, List.all_append, Bool.and_self,
      w150D4Samples0059Chunk01_third, w150D4Samples0059Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0059_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0059) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0059.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0059, List.all_append, Bool.and_self,
      w150D4Samples0059Chunk01_fourth, w150D4Samples0059Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0059_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0059) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0059.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0059, List.all_append, Bool.and_self,
      w150D4Samples0059Chunk01_fifth, w150D4Samples0059Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
