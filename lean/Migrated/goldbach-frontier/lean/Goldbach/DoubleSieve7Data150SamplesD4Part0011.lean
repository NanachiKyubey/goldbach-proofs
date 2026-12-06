import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0037Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3066, 5424, 6390, 6720], 6⟩, ⟨⟨0, 846156⟩, ⟨0, 0⟩, ⟨0, 846156⟩, ⟨6, 0⟩, ⟨846154, 0⟩⟩⟩,
  ⟨⟨![3888, 7248, 8352, 9312], 8⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2784, 5436, 6132, 7248], 6⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨4000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1836, 3612, 4470, 4482], 4⟩, ⟨⟨0, 1692312⟩, ⟨0, 0⟩, ⟨0, 1692310⟩, ⟨6, 0⟩, ⟨1692308, 0⟩⟩⟩,
  ⟨⟨![2538, 3869, 3971, 4022], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0037Chunk01_first : w150D4Samples0037Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0037Chunk01_second : w150D4Samples0037Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0037Chunk01_third : w150D4Samples0037Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0037Chunk01_fourth : w150D4Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0037Chunk01_fifth : w150D4Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0037Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2232, 3852, 3954, 4362], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2436, 3750, 3954, 4260], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2538, 3801, 3903, 4158], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3780, 6672, 6888, 7860], 7⟩, ⟨⟨846152, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4068, 7560, 7860, 9312], 8⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0037Chunk02_first : w150D4Samples0037Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0037Chunk02_second : w150D4Samples0037Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0037Chunk02_third : w150D4Samples0037Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0037Chunk02_fourth : w150D4Samples0037Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0037Chunk02_fifth : w150D4Samples0037Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0037 : List (SampleRow 4) :=
  w150D4Samples0037Chunk01 ++ w150D4Samples0037Chunk02

theorem w150D4Samples0037_first {row : SampleRow 4} (h : row ∈ w150D4Samples0037) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0037.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0037, List.all_append, Bool.and_self,
      w150D4Samples0037Chunk01_first, w150D4Samples0037Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0037_second {row : SampleRow 4} (h : row ∈ w150D4Samples0037) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0037.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0037, List.all_append, Bool.and_self,
      w150D4Samples0037Chunk01_second, w150D4Samples0037Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0037_third {row : SampleRow 4} (h : row ∈ w150D4Samples0037) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0037.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0037, List.all_append, Bool.and_self,
      w150D4Samples0037Chunk01_third, w150D4Samples0037Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0037_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0037) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0037.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0037, List.all_append, Bool.and_self,
      w150D4Samples0037Chunk01_fourth, w150D4Samples0037Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0037_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0037) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0037.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0037, List.all_append, Bool.and_self,
      w150D4Samples0037Chunk01_fifth, w150D4Samples0037Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0038Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2874, 5550, 5838, 7338], 6⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨4000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1926, 3954, 4209, 4311], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2028, 3852, 4158, 4362], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2232, 3750, 4158, 4260], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2928, 5664, 6276, 6732], 6⟩, ⟨⟨846152, 0⟩, ⟨0, 0⟩, ⟨846150, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0038Chunk01_first : w150D4Samples0038Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk01_second : w150D4Samples0038Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk01_third : w150D4Samples0038Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk01_fourth : w150D4Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk01_fifth : w150D4Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0038Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2844, 5580, 6192, 6984], 6⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1842, 3666, 4074, 4818], 4⟩, ⟨⟨2307692, 0⟩, ⟨0, 0⟩, ⟨2307688, 0⟩, ⟨4000006, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1926, 4090, 4141, 4243], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2652, 2664, 2676, 6408], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨121076914, 0⟩, ⟨0, 136000012⟩, ⟨2657698, 0⟩⟩⟩,
  ⟨⟨![3984, 4008, 4044, 9564], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨121076914, 0⟩, ⟨0, 136000006⟩, ⟨2002560, 0⟩⟩⟩]

theorem w150D4Samples0038Chunk02_first : w150D4Samples0038Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk02_second : w150D4Samples0038Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk02_third : w150D4Samples0038Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk02_fourth : w150D4Samples0038Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk02_fifth : w150D4Samples0038Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0038Chunk03 : List (SampleRow 4) := [
  ⟨⟨![3984, 4008, 4446, 9162], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2666662, 0⟩, ⟨11037182, 0⟩⟩⟩]

theorem w150D4Samples0038Chunk03_first : w150D4Samples0038Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk03_second : w150D4Samples0038Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk03_third : w150D4Samples0038Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk03_fourth : w150D4Samples0038Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0038Chunk03_fifth : w150D4Samples0038Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0038 : List (SampleRow 4) :=
  w150D4Samples0038Chunk01 ++ w150D4Samples0038Chunk02 ++ w150D4Samples0038Chunk03

theorem w150D4Samples0038_first {row : SampleRow 4} (h : row ∈ w150D4Samples0038) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0038.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0038, List.all_append, Bool.and_self,
      w150D4Samples0038Chunk01_first, w150D4Samples0038Chunk02_first, w150D4Samples0038Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0038_second {row : SampleRow 4} (h : row ∈ w150D4Samples0038) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0038.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0038, List.all_append, Bool.and_self,
      w150D4Samples0038Chunk01_second, w150D4Samples0038Chunk02_second, w150D4Samples0038Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0038_third {row : SampleRow 4} (h : row ∈ w150D4Samples0038) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0038.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0038, List.all_append, Bool.and_self,
      w150D4Samples0038Chunk01_third, w150D4Samples0038Chunk02_third, w150D4Samples0038Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0038_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0038) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0038.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0038, List.all_append, Bool.and_self,
      w150D4Samples0038Chunk01_fourth, w150D4Samples0038Chunk02_fourth, w150D4Samples0038Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0038_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0038) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0038.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0038, List.all_append, Bool.and_self,
      w150D4Samples0038Chunk01_fifth, w150D4Samples0038Chunk02_fifth, w150D4Samples0038Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0039Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3984, 4008, 4116, 9492], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 4⟩, ⟨2002566, 0⟩⟩⟩,
  ⟨⟨![2670, 2682, 3588, 5460], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨7999990, 0⟩, ⟨8550002, 0⟩⟩⟩,
  ⟨⟨![4650, 4674, 5946, 9930], 7⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨7999990, 0⟩, ⟨8550002, 0⟩⟩⟩,
  ⟨⟨![2679, 2685, 3642, 5394], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![2652, 2676, 3624, 5448], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 10⟩, ⟨7962182, 0⟩⟩⟩]

theorem w150D4Samples0039Chunk01_first : w150D4Samples0039Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0039Chunk01_second : w150D4Samples0039Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0039Chunk01_third : w150D4Samples0039Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0039Chunk01_fourth : w150D4Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0039Chunk01_fifth : w150D4Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0039Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2658, 2670, 3612, 5460], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 10⟩, ⟨15924362, 0⟩⟩⟩,
  ⟨⟨![3999, 4017, 5454, 8130], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![2646, 2658, 3612, 5484], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 10⟩, ⟨15924362, 0⟩⟩⟩,
  ⟨⟨![5319, 5349, 7626, 10506], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![3975, 4005, 5496, 8124], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 10⟩, ⟨2, 0⟩⟩⟩]

theorem w150D4Samples0039Chunk02_first : w150D4Samples0039Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0039Chunk02_second : w150D4Samples0039Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0039Chunk02_third : w150D4Samples0039Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0039Chunk02_fourth : w150D4Samples0039Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0039Chunk02_fifth : w150D4Samples0039Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0039 : List (SampleRow 4) :=
  w150D4Samples0039Chunk01 ++ w150D4Samples0039Chunk02

theorem w150D4Samples0039_first {row : SampleRow 4} (h : row ∈ w150D4Samples0039) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0039.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0039, List.all_append, Bool.and_self,
      w150D4Samples0039Chunk01_first, w150D4Samples0039Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0039_second {row : SampleRow 4} (h : row ∈ w150D4Samples0039) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0039.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0039, List.all_append, Bool.and_self,
      w150D4Samples0039Chunk01_second, w150D4Samples0039Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0039_third {row : SampleRow 4} (h : row ∈ w150D4Samples0039) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0039.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0039, List.all_append, Bool.and_self,
      w150D4Samples0039Chunk01_third, w150D4Samples0039Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0039_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0039) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0039.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0039, List.all_append, Bool.and_self,
      w150D4Samples0039Chunk01_fourth, w150D4Samples0039Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0039_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0039) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0039.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0039, List.all_append, Bool.and_self,
      w150D4Samples0039Chunk01_fifth, w150D4Samples0039Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
