import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0067Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6309, 7200, 7470, 9936, 12285], 12⟩, ⟨⟨6307662, 0⟩, ⟨0, 0⟩, ⟨2769200, 0⟩, ⟨10666702, 0⟩, ⟨18474344, 0⟩⟩⟩,
  ⟨⟨![9435, 9762, 10248, 13980, 17775], 17⟩, ⟨⟨1692278, 0⟩, ⟨0, 0⟩, ⟨12307662, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩]

theorem w150D5Samples0067Chunk01_first : w150D5Samples0067Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0067Chunk01_second : w150D5Samples0067Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0067Chunk01_third : w150D5Samples0067Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0067Chunk01_fourth : w150D5Samples0067Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0067Chunk01_fifth : w150D5Samples0067Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0067 : List (SampleRow 5) :=
  w150D5Samples0067Chunk01

theorem w150D5Samples0067_first {row : SampleRow 5} (h : row ∈ w150D5Samples0067) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0067.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0067, List.all_append, Bool.and_self,
      w150D5Samples0067Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0067_second {row : SampleRow 5} (h : row ∈ w150D5Samples0067) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0067.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0067, List.all_append, Bool.and_self,
      w150D5Samples0067Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0067_third {row : SampleRow 5} (h : row ∈ w150D5Samples0067) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0067.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0067, List.all_append, Bool.and_self,
      w150D5Samples0067Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0067_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0067) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0067.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0067, List.all_append, Bool.and_self,
      w150D5Samples0067Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0067_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0067) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0067.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0067, List.all_append, Bool.and_self,
      w150D5Samples0067Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0068Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4016, 4208, 4592, 7008, 8976], 8⟩, ⟨⟨6999966, 0⟩, ⟨0, 0⟩, ⟨16692276, 0⟩, ⟨16666700, 0⟩, ⟨4115370, 0⟩⟩⟩,
  ⟨⟨![6780, 7728, 8472, 11724, 15696], 14⟩, ⟨⟨4384582, 0⟩, ⟨0, 0⟩, ⟨14384584, 0⟩, ⟨12000034, 0⟩, ⟨5717934, 0⟩⟩⟩]

theorem w150D5Samples0068Chunk01_first : w150D5Samples0068Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0068Chunk01_second : w150D5Samples0068Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0068Chunk01_third : w150D5Samples0068Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0068Chunk01_fourth : w150D5Samples0068Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0068Chunk01_fifth : w150D5Samples0068Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0068 : List (SampleRow 5) :=
  w150D5Samples0068Chunk01

theorem w150D5Samples0068_first {row : SampleRow 5} (h : row ∈ w150D5Samples0068) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0068.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0068, List.all_append, Bool.and_self,
      w150D5Samples0068Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0068_second {row : SampleRow 5} (h : row ∈ w150D5Samples0068) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0068.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0068, List.all_append, Bool.and_self,
      w150D5Samples0068Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0068_third {row : SampleRow 5} (h : row ∈ w150D5Samples0068) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0068.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0068, List.all_append, Bool.and_self,
      w150D5Samples0068Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0068_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0068) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0068.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0068, List.all_append, Bool.and_self,
      w150D5Samples0068Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0068_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0068) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0068.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0068, List.all_append, Bool.and_self,
      w150D5Samples0068Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0069Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7098, 7422, 8688, 11496, 15696], 14⟩, ⟨⟨1769198, 0⟩, ⟨0, 0⟩, ⟨12076892, 0⟩, ⟨7333368, 0⟩, ⟨7320498, 0⟩⟩⟩,
  ⟨⟨![4440, 4512, 4548, 6324, 8976], 8⟩, ⟨⟨0, 846186⟩, ⟨0, 0⟩, ⟨9769200, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩]

theorem w150D5Samples0069Chunk01_first : w150D5Samples0069Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0069Chunk01_second : w150D5Samples0069Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0069Chunk01_third : w150D5Samples0069Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0069Chunk01_fourth : w150D5Samples0069Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0069Chunk01_fifth : w150D5Samples0069Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0069 : List (SampleRow 5) :=
  w150D5Samples0069Chunk01

theorem w150D5Samples0069_first {row : SampleRow 5} (h : row ∈ w150D5Samples0069) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0069.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0069, List.all_append, Bool.and_self,
      w150D5Samples0069Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0069_second {row : SampleRow 5} (h : row ∈ w150D5Samples0069) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0069.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0069, List.all_append, Bool.and_self,
      w150D5Samples0069Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0069_third {row : SampleRow 5} (h : row ∈ w150D5Samples0069) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0069.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0069, List.all_append, Bool.and_self,
      w150D5Samples0069Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0069_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0069) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0069.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0069, List.all_append, Bool.and_self,
      w150D5Samples0069Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0069_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0069) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0069.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0069, List.all_append, Bool.and_self,
      w150D5Samples0069Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0070Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7478, 7820, 8705, 12414, 17583], 15⟩, ⟨⟨2615354, 0⟩, ⟨0, 0⟩, ⟨12307660, 0⟩, ⟨16666700, 0⟩, ⟨4115370, 0⟩⟩⟩,
  ⟨⟨![5682, 6012, 6894, 10488, 14124], 12⟩, ⟨⟨0, 12000032⟩, ⟨0, 16000000⟩, ⟨2153814, 0⟩, ⟨34000034, 0⟩, ⟨4088446, 0⟩⟩⟩]

theorem w150D5Samples0070Chunk01_first : w150D5Samples0070Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0070Chunk01_second : w150D5Samples0070Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0070Chunk01_third : w150D5Samples0070Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0070Chunk01_fourth : w150D5Samples0070Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0070Chunk01_fifth : w150D5Samples0070Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0070 : List (SampleRow 5) :=
  w150D5Samples0070Chunk01

theorem w150D5Samples0070_first {row : SampleRow 5} (h : row ∈ w150D5Samples0070) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0070.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0070, List.all_append, Bool.and_self,
      w150D5Samples0070Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0070_second {row : SampleRow 5} (h : row ∈ w150D5Samples0070) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0070.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0070, List.all_append, Bool.and_self,
      w150D5Samples0070Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0070_third {row : SampleRow 5} (h : row ∈ w150D5Samples0070) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0070.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0070, List.all_append, Bool.and_self,
      w150D5Samples0070Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0070_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0070) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0070.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0070, List.all_append, Bool.and_self,
      w150D5Samples0070Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0070_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0070) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0070.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0070, List.all_append, Bool.and_self,
      w150D5Samples0070Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0071Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3864, 3942, 4947, 6516, 9531], 8⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨10153814, 0⟩, ⟨16666700, 0⟩, ⟨17257248, 0⟩⟩⟩,
  ⟨⟨![2310, 2370, 3120, 4260, 5940], 5⟩, ⟨⟨0, 8000032⟩, ⟨0, 16000000⟩, ⟨0, 32⟩, ⟨34000034, 0⟩, ⟨17230324, 0⟩⟩⟩,
  ⟨⟨![7725, 8691, 9603, 13002, 18579], 16⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨9999968, 0⟩, ⟨12000034, 0⟩, ⟨5717934, 0⟩⟩⟩]

theorem w150D5Samples0071Chunk01_first : w150D5Samples0071Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0071Chunk01_second : w150D5Samples0071Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0071Chunk01_third : w150D5Samples0071Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0071Chunk01_fourth : w150D5Samples0071Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0071Chunk01_fifth : w150D5Samples0071Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0071 : List (SampleRow 5) :=
  w150D5Samples0071Chunk01

theorem w150D5Samples0071_first {row : SampleRow 5} (h : row ∈ w150D5Samples0071) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0071.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0071, List.all_append, Bool.and_self,
      w150D5Samples0071Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0071_second {row : SampleRow 5} (h : row ∈ w150D5Samples0071) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0071.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0071, List.all_append, Bool.and_self,
      w150D5Samples0071Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0071_third {row : SampleRow 5} (h : row ∈ w150D5Samples0071) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0071.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0071, List.all_append, Bool.and_self,
      w150D5Samples0071Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0071_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0071) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0071.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0071, List.all_append, Bool.and_self,
      w150D5Samples0071Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0071_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0071) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0071.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0071, List.all_append, Bool.and_self,
      w150D5Samples0071Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
