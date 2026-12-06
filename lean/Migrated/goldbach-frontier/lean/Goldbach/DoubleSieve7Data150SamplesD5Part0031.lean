import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0158Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6378, 7358, 8088, 9646, 11730], 12⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307724⟩, ⟨8000026, 0⟩, ⟨10608956, 0⟩⟩⟩,
  ⟨⟨![7046, 8658, 9436, 11482, 13778], 14⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 153876⟩, ⟨8000026, 0⟩, ⟨17993998, 0⟩⟩⟩]

theorem w150D5Samples0158Chunk01_first : w150D5Samples0158Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0158Chunk01_second : w150D5Samples0158Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0158Chunk01_third : w150D5Samples0158Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0158Chunk01_fourth : w150D5Samples0158Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0158Chunk01_fifth : w150D5Samples0158Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0158 : List (SampleRow 5) :=
  w150D5Samples0158Chunk01

theorem w150D5Samples0158_first {row : SampleRow 5} (h : row ∈ w150D5Samples0158) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0158.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0158, List.all_append, Bool.and_self,
      w150D5Samples0158Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0158_second {row : SampleRow 5} (h : row ∈ w150D5Samples0158) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0158.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0158, List.all_append, Bool.and_self,
      w150D5Samples0158Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0158_third {row : SampleRow 5} (h : row ∈ w150D5Samples0158) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0158.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0158, List.all_append, Bool.and_self,
      w150D5Samples0158Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0158_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0158) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0158.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0158, List.all_append, Bool.and_self,
      w150D5Samples0158Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0158_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0158) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0158.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0158, List.all_append, Bool.and_self,
      w150D5Samples0158Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0159Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4504, 4524, 5392, 6298, 8082], 8⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨7230738, 0⟩, ⟨26, 0⟩, ⟨1230750, 0⟩⟩⟩,
  ⟨⟨![4484, 4504, 5392, 6318, 8102], 8⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨9384586, 0⟩, ⟨26, 0⟩, ⟨8615792, 0⟩⟩⟩,
  ⟨⟨![3954, 4158, 5392, 6980, 8316], 8⟩, ⟨⟨10923050, 0⟩, ⟨0, 0⟩, ⟨0, 7076954⟩, ⟨23333360, 0⟩, ⟨26690152, 0⟩⟩⟩]

theorem w150D5Samples0159Chunk01_first : w150D5Samples0159Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0159Chunk01_second : w150D5Samples0159Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0159Chunk01_third : w150D5Samples0159Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0159Chunk01_fourth : w150D5Samples0159Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0159Chunk01_fifth : w150D5Samples0159Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0159Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4255, 4557, 6072, 8088, 9428], 9⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨2461508, 0⟩, ⟨23333360, 0⟩, ⟨16061946, 0⟩⟩⟩]

theorem w150D5Samples0159Chunk02_first : w150D5Samples0159Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0159Chunk02_second : w150D5Samples0159Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0159Chunk02_third : w150D5Samples0159Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0159Chunk02_fourth : w150D5Samples0159Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0159Chunk02_fifth : w150D5Samples0159Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0159 : List (SampleRow 5) :=
  w150D5Samples0159Chunk01 ++ w150D5Samples0159Chunk02

theorem w150D5Samples0159_first {row : SampleRow 5} (h : row ∈ w150D5Samples0159) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0159.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0159, List.all_append, Bool.and_self,
      w150D5Samples0159Chunk01_first, w150D5Samples0159Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0159_second {row : SampleRow 5} (h : row ∈ w150D5Samples0159) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0159.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0159, List.all_append, Bool.and_self,
      w150D5Samples0159Chunk01_second, w150D5Samples0159Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0159_third {row : SampleRow 5} (h : row ∈ w150D5Samples0159) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0159.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0159, List.all_append, Bool.and_self,
      w150D5Samples0159Chunk01_third, w150D5Samples0159Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0159_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0159) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0159.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0159, List.all_append, Bool.and_self,
      w150D5Samples0159Chunk01_fourth, w150D5Samples0159Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0159_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0159) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0159.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0159, List.all_append, Bool.and_self,
      w150D5Samples0159Chunk01_fifth, w150D5Samples0159Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0160Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6772, 8056, 9436, 11492, 14644], 14⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨2461508, 0⟩, ⟨15333360, 0⟩, ⟨17311946, 0⟩⟩⟩,
  ⟨⟨![6176, 6440, 8088, 9676, 12820], 12⟩, ⟨⟨1692282, 0⟩, ⟨0, 0⟩, ⟨11999970, 0⟩, ⟨7333360, 0⟩, ⟨7933740, 0⟩⟩⟩]

theorem w150D5Samples0160Chunk01_first : w150D5Samples0160Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0160Chunk01_second : w150D5Samples0160Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0160Chunk01_third : w150D5Samples0160Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0160Chunk01_fourth : w150D5Samples0160Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0160Chunk01_fifth : w150D5Samples0160Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0160 : List (SampleRow 5) :=
  w150D5Samples0160Chunk01

theorem w150D5Samples0160_first {row : SampleRow 5} (h : row ∈ w150D5Samples0160) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0160.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0160, List.all_append, Bool.and_self,
      w150D5Samples0160Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0160_second {row : SampleRow 5} (h : row ∈ w150D5Samples0160) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0160.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0160, List.all_append, Bool.and_self,
      w150D5Samples0160Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0160_third {row : SampleRow 5} (h : row ∈ w150D5Samples0160) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0160.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0160, List.all_append, Bool.and_self,
      w150D5Samples0160Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0160_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0160) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0160.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0160, List.all_append, Bool.and_self,
      w150D5Samples0160Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0160_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0160) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0160.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0160, List.all_append, Bool.and_self,
      w150D5Samples0160Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0161Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6084, 7348, 8088, 9472, 12208], 12⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨2153816, 0⟩, ⟨8000026, 0⟩, ⟨17993998, 0⟩⟩⟩,
  ⟨⟨![5570, 5630, 6740, 7880, 10180], 10⟩, ⟨⟨1692282, 0⟩, ⟨0, 0⟩, ⟨11692278, 0⟩, ⟨26, 0⟩, ⟨8615792, 0⟩⟩⟩]

theorem w150D5Samples0161Chunk01_first : w150D5Samples0161Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0161Chunk01_second : w150D5Samples0161Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0161Chunk01_third : w150D5Samples0161Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0161Chunk01_fourth : w150D5Samples0161Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0161Chunk01_fifth : w150D5Samples0161Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0161 : List (SampleRow 5) :=
  w150D5Samples0161Chunk01

theorem w150D5Samples0161_first {row : SampleRow 5} (h : row ∈ w150D5Samples0161) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0161.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0161, List.all_append, Bool.and_self,
      w150D5Samples0161Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0161_second {row : SampleRow 5} (h : row ∈ w150D5Samples0161) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0161.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0161, List.all_append, Bool.and_self,
      w150D5Samples0161Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0161_third {row : SampleRow 5} (h : row ∈ w150D5Samples0161) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0161.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0161, List.all_append, Bool.and_self,
      w150D5Samples0161Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0161_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0161) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0161.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0161, List.all_append, Bool.and_self,
      w150D5Samples0161Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0161_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0161) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0161.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0161, List.all_append, Bool.and_self,
      w150D5Samples0161Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0162Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5686, 6114, 8088, 9860, 13452], 12⟩, ⟨⟨2307664, 0⟩, ⟨0, 0⟩, ⟨12615354, 0⟩, ⟨7333360, 0⟩, ⟨7933742, 0⟩⟩⟩,
  ⟨⟨![4255, 4557, 6072, 7376, 10140], 9⟩, ⟨⟨2307664, 0⟩, ⟨0, 0⟩, ⟨6461510, 0⟩, ⟨7333360, 0⟩, ⟨21075620, 0⟩⟩⟩]

theorem w150D5Samples0162Chunk01_first : w150D5Samples0162Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0162Chunk01_second : w150D5Samples0162Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0162Chunk01_third : w150D5Samples0162Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0162Chunk01_fourth : w150D5Samples0162Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0162Chunk01_fifth : w150D5Samples0162Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0162 : List (SampleRow 5) :=
  w150D5Samples0162Chunk01

theorem w150D5Samples0162_first {row : SampleRow 5} (h : row ∈ w150D5Samples0162) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0162.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0162, List.all_append, Bool.and_self,
      w150D5Samples0162Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0162_second {row : SampleRow 5} (h : row ∈ w150D5Samples0162) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0162.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0162, List.all_append, Bool.and_self,
      w150D5Samples0162Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0162_third {row : SampleRow 5} (h : row ∈ w150D5Samples0162) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0162.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0162, List.all_append, Bool.and_self,
      w150D5Samples0162Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0162_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0162) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0162.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0162, List.all_append, Bool.and_self,
      w150D5Samples0162Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0162_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0162) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0162.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0162, List.all_append, Bool.and_self,
      w150D5Samples0162Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0163Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5600, 5856, 8088, 9688, 13968], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨2923046, 0⟩, ⟨7333360, 0⟩, ⟨21075620, 0⟩⟩⟩,
  ⟨⟨![3676, 3732, 5392, 6344, 9656], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨2923046, 0⟩, ⟨0, 666640⟩, ⟨21075620, 0⟩⟩⟩]

theorem w150D5Samples0163Chunk01_first : w150D5Samples0163Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0163Chunk01_second : w150D5Samples0163Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0163Chunk01_third : w150D5Samples0163Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0163Chunk01_fourth : w150D5Samples0163Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0163Chunk01_fifth : w150D5Samples0163Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0163 : List (SampleRow 5) :=
  w150D5Samples0163Chunk01

theorem w150D5Samples0163_first {row : SampleRow 5} (h : row ∈ w150D5Samples0163) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0163.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0163, List.all_append, Bool.and_self,
      w150D5Samples0163Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0163_second {row : SampleRow 5} (h : row ∈ w150D5Samples0163) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0163.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0163, List.all_append, Bool.and_self,
      w150D5Samples0163Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0163_third {row : SampleRow 5} (h : row ∈ w150D5Samples0163) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0163.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0163, List.all_append, Bool.and_self,
      w150D5Samples0163Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0163_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0163) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0163.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0163, List.all_append, Bool.and_self,
      w150D5Samples0163Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0163_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0163) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0163.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0163, List.all_append, Bool.and_self,
      w150D5Samples0163Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
