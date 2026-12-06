import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0037Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6772, 7166, 7954, 9440, 19068], 14⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 16461566⟩, ⟨48000036, 0⟩, ⟨34646120, 0⟩⟩⟩,
  ⟨⟨![5488, 6104, 7304, 8088, 16216], 12⟩, ⟨⟨0, 16615416⟩, ⟨0, 48000000⟩, ⟨0, 18461564⟩, ⟨26666702, 0⟩, ⟨33432018, 0⟩⟩⟩]

theorem w150D5Samples0037Chunk01_first : w150D5Samples0037Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0037Chunk01_second : w150D5Samples0037Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0037Chunk01_third : w150D5Samples0037Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0037Chunk01_fourth : w150D5Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0037Chunk01_fifth : w150D5Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0037 : List (SampleRow 5) :=
  w150D5Samples0037Chunk01

theorem w150D5Samples0037_first {row : SampleRow 5} (h : row ∈ w150D5Samples0037) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0037.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0037, List.all_append, Bool.and_self,
      w150D5Samples0037Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0037_second {row : SampleRow 5} (h : row ∈ w150D5Samples0037) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0037.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0037, List.all_append, Bool.and_self,
      w150D5Samples0037Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0037_third {row : SampleRow 5} (h : row ∈ w150D5Samples0037) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0037.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0037, List.all_append, Bool.and_self,
      w150D5Samples0037Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0037_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0037) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0037.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0037, List.all_append, Bool.and_self,
      w150D5Samples0037Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0037_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0037) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0037.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0037, List.all_append, Bool.and_self,
      w150D5Samples0037Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0038Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3660, 3668, 5272, 5392, 10808], 8⟩, ⟨⟨0, 19230800⟩, ⟨0, 48000000⟩, ⟨0, 21076948⟩, ⟨14666702, 0⟩, ⟨35716634, 0⟩⟩⟩,
  ⟨⟨![4812, 5002, 5382, 6744, 14060], 10⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 16461566⟩, ⟨48000036, 0⟩, ⟨34646120, 0⟩⟩⟩,
  ⟨⟨![3179, 3245, 3278, 3864, 4434], 5⟩, ⟨⟨9230730, 0⟩, ⟨0, 0⟩, ⟨0, 21384648⟩, ⟨32000042, 0⟩, ⟨38423064, 0⟩⟩⟩]

theorem w150D5Samples0038Chunk01_first : w150D5Samples0038Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0038Chunk01_second : w150D5Samples0038Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0038Chunk01_third : w150D5Samples0038Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0038Chunk01_fourth : w150D5Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0038Chunk01_fifth : w150D5Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0038Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5016, 5160, 5232, 6144, 7248], 8⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨0, 21384642⟩, ⟨8000042, 0⟩, ⟨38423064, 0⟩⟩⟩,
  ⟨⟨![3118, 3196, 3235, 3852, 4599], 5⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨0, 21384642⟩, ⟨8000042, 0⟩, ⟨38423064, 0⟩⟩⟩]

theorem w150D5Samples0038Chunk02_first : w150D5Samples0038Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0038Chunk02_second : w150D5Samples0038Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0038Chunk02_third : w150D5Samples0038Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0038Chunk02_fourth : w150D5Samples0038Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0038Chunk02_fifth : w150D5Samples0038Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0038 : List (SampleRow 5) :=
  w150D5Samples0038Chunk01 ++ w150D5Samples0038Chunk02

theorem w150D5Samples0038_first {row : SampleRow 5} (h : row ∈ w150D5Samples0038) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0038.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0038, List.all_append, Bool.and_self,
      w150D5Samples0038Chunk01_first, w150D5Samples0038Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0038_second {row : SampleRow 5} (h : row ∈ w150D5Samples0038) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0038.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0038, List.all_append, Bool.and_self,
      w150D5Samples0038Chunk01_second, w150D5Samples0038Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0038_third {row : SampleRow 5} (h : row ∈ w150D5Samples0038) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0038.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0038, List.all_append, Bool.and_self,
      w150D5Samples0038Chunk01_third, w150D5Samples0038Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0038_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0038) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0038.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0038, List.all_append, Bool.and_self,
      w150D5Samples0038Chunk01_fourth, w150D5Samples0038Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0038_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0038) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0038.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0038, List.all_append, Bool.and_self,
      w150D5Samples0038Chunk01_fifth, w150D5Samples0038Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0039Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3066, 3144, 3261, 3852, 4677], 5⟩, ⟨⟨4615354, 0⟩, ⟨0, 0⟩, ⟨0, 11846180⟩, ⟨5333376, 0⟩, ⟨26384602, 0⟩⟩⟩,
  ⟨⟨![4599, 5046, 5202, 6132, 7821], 8⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨2666710, 0⟩, ⟨14346140, 0⟩⟩⟩,
  ⟨⟨![8492, 8751, 9032, 10188, 13937], 14⟩, ⟨⟨0, 4615414⟩, ⟨0, 0⟩, ⟨7230744, 0⟩, ⟨44, 0⟩, ⟨2307678, 0⟩⟩⟩]

theorem w150D5Samples0039Chunk01_first : w150D5Samples0039Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0039Chunk01_second : w150D5Samples0039Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0039Chunk01_third : w150D5Samples0039Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0039Chunk01_fourth : w150D5Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0039Chunk01_fifth : w150D5Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0039Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2319, 3144, 3222, 3852, 5463], 5⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨461514, 0⟩, ⟨14666708, 0⟩, ⟨19529900, 0⟩⟩⟩]

theorem w150D5Samples0039Chunk02_first : w150D5Samples0039Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0039Chunk02_second : w150D5Samples0039Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0039Chunk02_third : w150D5Samples0039Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0039Chunk02_fourth : w150D5Samples0039Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0039Chunk02_fifth : w150D5Samples0039Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0039 : List (SampleRow 5) :=
  w150D5Samples0039Chunk01 ++ w150D5Samples0039Chunk02

theorem w150D5Samples0039_first {row : SampleRow 5} (h : row ∈ w150D5Samples0039) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0039.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0039, List.all_append, Bool.and_self,
      w150D5Samples0039Chunk01_first, w150D5Samples0039Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0039_second {row : SampleRow 5} (h : row ∈ w150D5Samples0039) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0039.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0039, List.all_append, Bool.and_self,
      w150D5Samples0039Chunk01_second, w150D5Samples0039Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0039_third {row : SampleRow 5} (h : row ∈ w150D5Samples0039) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0039.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0039, List.all_append, Bool.and_self,
      w150D5Samples0039Chunk01_third, w150D5Samples0039Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0039_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0039) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0039.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0039, List.all_append, Bool.and_self,
      w150D5Samples0039Chunk01_fourth, w150D5Samples0039Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0039_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0039) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0039.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0039, List.all_append, Bool.and_self,
      w150D5Samples0039Chunk01_fifth, w150D5Samples0039Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
