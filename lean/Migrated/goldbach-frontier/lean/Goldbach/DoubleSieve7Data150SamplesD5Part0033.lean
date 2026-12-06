import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0169Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2940, 3654, 4410, 4614, 5982], 6⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 4615406⟩, ⟨5333374, 0⟩, ⟨11869652, 0⟩⟩⟩,
  ⟨⟨![5195, 5493, 6379, 6827, 8506], 9⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 9538484⟩, ⟨10666708, 0⟩, ⟨20192302, 0⟩⟩⟩,
  ⟨⟨![7074, 8188, 9048, 9724, 12766], 13⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333374, 0⟩, ⟨10096148, 0⟩⟩⟩]

theorem w150D5Samples0169Chunk01_first : w150D5Samples0169Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0169Chunk01_second : w150D5Samples0169Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0169Chunk01_third : w150D5Samples0169Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0169Chunk01_fourth : w150D5Samples0169Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0169Chunk01_fifth : w150D5Samples0169Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0169 : List (SampleRow 5) :=
  w150D5Samples0169Chunk01

theorem w150D5Samples0169_first {row : SampleRow 5} (h : row ∈ w150D5Samples0169) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0169.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0169, List.all_append, Bool.and_self,
      w150D5Samples0169Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0169_second {row : SampleRow 5} (h : row ∈ w150D5Samples0169) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0169.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0169, List.all_append, Bool.and_self,
      w150D5Samples0169Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0169_third {row : SampleRow 5} (h : row ∈ w150D5Samples0169) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0169.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0169, List.all_append, Bool.and_self,
      w150D5Samples0169Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0169_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0169) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0169.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0169, List.all_append, Bool.and_self,
      w150D5Samples0169Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0169_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0169) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0169.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0169, List.all_append, Bool.and_self,
      w150D5Samples0169Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0170Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7089, 7387, 8195, 8659, 11870], 12⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨9538440, 0⟩, ⟨40, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2603, 2705, 3743, 3845, 5104], 5⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 14153868⟩, ⟨10666708, 0⟩, ⟨21965806, 0⟩⟩⟩,
  ⟨⟨![2552, 2654, 3743, 3896, 5155], 5⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 12846174⟩, ⟨17111152, 0⟩, ⟨31646148, 0⟩⟩⟩]

theorem w150D5Samples0170Chunk01_first : w150D5Samples0170Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0170Chunk01_second : w150D5Samples0170Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0170Chunk01_third : w150D5Samples0170Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0170Chunk01_fourth : w150D5Samples0170Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0170Chunk01_fifth : w150D5Samples0170Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0170Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2450, 2552, 3845, 3896, 5257], 5⟩, ⟨⟨12615358, 0⟩, ⟨0, 0⟩, ⟨0, 11538480⟩, ⟨23555596, 0⟩, ⟨41326490, 0⟩⟩⟩,
  ⟨⟨![3464, 4178, 5060, 5264, 7234], 7⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 4615406⟩, ⟨5333374, 0⟩, ⟨11869652, 0⟩⟩⟩]

theorem w150D5Samples0170Chunk02_first : w150D5Samples0170Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0170Chunk02_second : w150D5Samples0170Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0170Chunk02_third : w150D5Samples0170Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0170Chunk02_fourth : w150D5Samples0170Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0170Chunk02_fifth : w150D5Samples0170Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0170 : List (SampleRow 5) :=
  w150D5Samples0170Chunk01 ++ w150D5Samples0170Chunk02

theorem w150D5Samples0170_first {row : SampleRow 5} (h : row ∈ w150D5Samples0170) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0170.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0170, List.all_append, Bool.and_self,
      w150D5Samples0170Chunk01_first, w150D5Samples0170Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0170_second {row : SampleRow 5} (h : row ∈ w150D5Samples0170) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0170.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0170, List.all_append, Bool.and_self,
      w150D5Samples0170Chunk01_second, w150D5Samples0170Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0170_third {row : SampleRow 5} (h : row ∈ w150D5Samples0170) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0170.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0170, List.all_append, Bool.and_self,
      w150D5Samples0170Chunk01_third, w150D5Samples0170Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0170_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0170) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0170.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0170, List.all_append, Bool.and_self,
      w150D5Samples0170Chunk01_fourth, w150D5Samples0170Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0170_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0170) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0170.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0170, List.all_append, Bool.and_self,
      w150D5Samples0170Chunk01_fifth, w150D5Samples0170Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0171Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5331, 6477, 7713, 8416, 11663], 11⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 3307712⟩, ⟨11777818, 0⟩, ⟨21549994, 0⟩⟩⟩,
  ⟨⟨![2855, 3263, 4427, 4580, 6475], 6⟩, ⟨⟨7999974, 0⟩, ⟨0, 0⟩, ⟨0, 2000018⟩, ⟨18222262, 0⟩, ⟨31230336, 0⟩⟩⟩,
  ⟨⟨![2654, 2858, 3539, 3641, 5308], 5⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923056, 0⟩, ⟨40, 0⟩, ⟨1773498, 0⟩⟩⟩]

theorem w150D5Samples0171Chunk01_first : w150D5Samples0171Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0171Chunk01_second : w150D5Samples0171Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0171Chunk01_third : w150D5Samples0171Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0171Chunk01_fourth : w150D5Samples0171Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0171Chunk01_fifth : w150D5Samples0171Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0171 : List (SampleRow 5) :=
  w150D5Samples0171Chunk01

theorem w150D5Samples0171_first {row : SampleRow 5} (h : row ∈ w150D5Samples0171) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0171.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0171, List.all_append, Bool.and_self,
      w150D5Samples0171Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0171_second {row : SampleRow 5} (h : row ∈ w150D5Samples0171) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0171.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0171, List.all_append, Bool.and_self,
      w150D5Samples0171Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0171_third {row : SampleRow 5} (h : row ∈ w150D5Samples0171) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0171.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0171, List.all_append, Bool.and_self,
      w150D5Samples0171Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0171_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0171) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0171.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0171, List.all_append, Bool.and_self,
      w150D5Samples0171Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0171_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0171) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0171.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0171, List.all_append, Bool.and_self,
      w150D5Samples0171Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0172Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6655, 7291, 8963, 9792, 14099], 13⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨6230750, 0⟩, ⟨6444484, 0⟩, ⟨11453840, 0⟩⟩⟩,
  ⟨⟨![3464, 3770, 5009, 5264, 7693], 7⟩, ⟨⟨3384590, 0⟩, ⟨0, 0⟩, ⟨7538444, 0⟩, ⟨12888928, 0⟩, ⟨21134182, 0⟩⟩⟩,
  ⟨⟨![5086, 6302, 6910, 7366, 10336], 10⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333374, 0⟩, ⟨10096148, 0⟩⟩⟩]

theorem w150D5Samples0172Chunk01_first : w150D5Samples0172Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0172Chunk01_second : w150D5Samples0172Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0172Chunk01_third : w150D5Samples0172Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0172Chunk01_fourth : w150D5Samples0172Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0172Chunk01_fifth : w150D5Samples0172Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0172 : List (SampleRow 5) :=
  w150D5Samples0172Chunk01

theorem w150D5Samples0172_first {row : SampleRow 5} (h : row ∈ w150D5Samples0172) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0172.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0172, List.all_append, Bool.and_self,
      w150D5Samples0172Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0172_second {row : SampleRow 5} (h : row ∈ w150D5Samples0172) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0172.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0172, List.all_append, Bool.and_self,
      w150D5Samples0172Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0172_third {row : SampleRow 5} (h : row ∈ w150D5Samples0172) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0172.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0172, List.all_append, Bool.and_self,
      w150D5Samples0172Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0172_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0172) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0172.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0172, List.all_append, Bool.and_self,
      w150D5Samples0172Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0172_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0172) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0172.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0172, List.all_append, Bool.and_self,
      w150D5Samples0172Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
