import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0205Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6484, 9282, 9346, 9568, 15720], 14⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨7692280, 0⟩, ⟨0, 0⟩, ⟨17003420, 0⟩⟩⟩,
  ⟨⟨![4140, 5966, 5994, 6120, 10180], 9⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨10461512, 0⟩, ⟨0, 0⟩, ⟨17003420, 0⟩⟩⟩,
  ⟨⟨![3664, 5296, 5344, 5424, 9072], 8⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨0, 134769258⟩, ⟨138666666, 0⟩, ⟨182136112, 0⟩⟩⟩]

theorem w150D5Samples0205Chunk01_first : w150D5Samples0205Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0205Chunk01_second : w150D5Samples0205Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0205Chunk01_third : w150D5Samples0205Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0205Chunk01_fourth : w150D5Samples0205Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0205Chunk01_fifth : w150D5Samples0205Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0205 : List (SampleRow 5) :=
  w150D5Samples0205Chunk01

theorem w150D5Samples0205_first {row : SampleRow 5} (h : row ∈ w150D5Samples0205) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0205.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0205, List.all_append, Bool.and_self,
      w150D5Samples0205Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0205_second {row : SampleRow 5} (h : row ∈ w150D5Samples0205) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0205.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0205, List.all_append, Bool.and_self,
      w150D5Samples0205Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0205_third {row : SampleRow 5} (h : row ∈ w150D5Samples0205) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0205.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0205, List.all_append, Bool.and_self,
      w150D5Samples0205Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0205_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0205) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0205.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0205, List.all_append, Bool.and_self,
      w150D5Samples0205Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0205_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0205) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0205.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0205, List.all_append, Bool.and_self,
      w150D5Samples0205Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0206Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2288, 3308, 3316, 3388, 5700], 5⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨0, 280000028⟩, ⟨277333332, 0⟩, ⟨347268804, 0⟩⟩⟩,
  ⟨⟨![7110, 7968, 8016, 9828, 10278], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076962⟩, ⟨47999988, 0⟩, ⟨28307692, 0⟩⟩⟩,
  ⟨⟨![4212, 5304, 5328, 6732, 7224], 8⟩, ⟨⟨9230744, 0⟩, ⟨0, 0⟩, ⟨0, 19076956⟩, ⟨23999988, 0⟩, ⟨35682052, 0⟩⟩⟩]

theorem w150D5Samples0206Chunk01_first : w150D5Samples0206Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0206Chunk01_second : w150D5Samples0206Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0206Chunk01_third : w150D5Samples0206Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0206Chunk01_fourth : w150D5Samples0206Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0206Chunk01_fifth : w150D5Samples0206Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0206Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2352, 3312, 3324, 4488, 4524], 5⟩, ⟨⟨13230744, 0⟩, ⟨0, 0⟩, ⟨0, 21538494⟩, ⟨23999988, 0⟩, ⟨47023932, 0⟩⟩⟩]

theorem w150D5Samples0206Chunk02_first : w150D5Samples0206Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0206Chunk02_second : w150D5Samples0206Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0206Chunk02_third : w150D5Samples0206Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0206Chunk02_fourth : w150D5Samples0206Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0206Chunk02_fifth : w150D5Samples0206Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0206 : List (SampleRow 5) :=
  w150D5Samples0206Chunk01 ++ w150D5Samples0206Chunk02

theorem w150D5Samples0206_first {row : SampleRow 5} (h : row ∈ w150D5Samples0206) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0206.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0206, List.all_append, Bool.and_self,
      w150D5Samples0206Chunk01_first, w150D5Samples0206Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0206_second {row : SampleRow 5} (h : row ∈ w150D5Samples0206) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0206.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0206, List.all_append, Bool.and_self,
      w150D5Samples0206Chunk01_second, w150D5Samples0206Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0206_third {row : SampleRow 5} (h : row ∈ w150D5Samples0206) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0206.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0206, List.all_append, Bool.and_self,
      w150D5Samples0206Chunk01_third, w150D5Samples0206Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0206_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0206) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0206.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0206, List.all_append, Bool.and_self,
      w150D5Samples0206Chunk01_fourth, w150D5Samples0206Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0206_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0206) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0206.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0206, List.all_append, Bool.and_self,
      w150D5Samples0206Chunk01_fifth, w150D5Samples0206Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0207Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4176, 5304, 5352, 6720, 7248], 8⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨15999988, 0⟩, ⟨22944230, 0⟩⟩⟩,
  ⟨⟨![2796, 3972, 4008, 5376, 5448], 6⟩, ⟨⟨8615360, 0⟩, ⟨0, 0⟩, ⟨0, 12000032⟩, ⟨15999988, 0⟩, ⟨34286110, 0⟩⟩⟩,
  ⟨⟨![4140, 5328, 5352, 6708, 7272], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨7999988, 0⟩, ⟨10206408, 0⟩⟩⟩]

theorem w150D5Samples0207Chunk01_first : w150D5Samples0207Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0207Chunk01_second : w150D5Samples0207Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0207Chunk01_third : w150D5Samples0207Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0207Chunk01_fourth : w150D5Samples0207Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0207Chunk01_fifth : w150D5Samples0207Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0207Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3240, 4650, 4674, 6264, 6372], 7⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 2461570⟩, ⟨7999988, 0⟩, ⟨21548288, 0⟩⟩⟩]

theorem w150D5Samples0207Chunk02_first : w150D5Samples0207Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0207Chunk02_second : w150D5Samples0207Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0207Chunk02_third : w150D5Samples0207Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0207Chunk02_fourth : w150D5Samples0207Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0207Chunk02_fifth : w150D5Samples0207Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0207 : List (SampleRow 5) :=
  w150D5Samples0207Chunk01 ++ w150D5Samples0207Chunk02

theorem w150D5Samples0207_first {row : SampleRow 5} (h : row ∈ w150D5Samples0207) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0207.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0207, List.all_append, Bool.and_self,
      w150D5Samples0207Chunk01_first, w150D5Samples0207Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0207_second {row : SampleRow 5} (h : row ∈ w150D5Samples0207) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0207.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0207, List.all_append, Bool.and_self,
      w150D5Samples0207Chunk01_second, w150D5Samples0207Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0207_third {row : SampleRow 5} (h : row ∈ w150D5Samples0207) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0207.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0207, List.all_append, Bool.and_self,
      w150D5Samples0207Chunk01_third, w150D5Samples0207Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0207_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0207) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0207.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0207, List.all_append, Bool.and_self,
      w150D5Samples0207Chunk01_fourth, w150D5Samples0207Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0207_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0207) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0207.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0207, List.all_append, Bool.and_self,
      w150D5Samples0207Chunk01_fifth, w150D5Samples0207Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
