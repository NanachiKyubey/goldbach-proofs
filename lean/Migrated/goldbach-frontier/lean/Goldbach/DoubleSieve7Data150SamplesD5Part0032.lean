import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0164Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7082, 8478, 9440, 12668, 12732], 14⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333360, 0⟩, ⟨16061946, 0⟩⟩⟩,
  ⟨⟨![6114, 7318, 8088, 10820, 10860], 12⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2153822, 0⟩, ⟨26, 0⟩, ⟨16743998, 0⟩⟩⟩]

theorem w150D5Samples0164Chunk01_first : w150D5Samples0164Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0164Chunk01_second : w150D5Samples0164Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0164Chunk01_third : w150D5Samples0164Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0164Chunk01_fourth : w150D5Samples0164Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0164Chunk01_fifth : w150D5Samples0164Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0164 : List (SampleRow 5) :=
  w150D5Samples0164Chunk01

theorem w150D5Samples0164_first {row : SampleRow 5} (h : row ∈ w150D5Samples0164) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0164.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0164, List.all_append, Bool.and_self,
      w150D5Samples0164Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0164_second {row : SampleRow 5} (h : row ∈ w150D5Samples0164) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0164.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0164, List.all_append, Bool.and_self,
      w150D5Samples0164Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0164_third {row : SampleRow 5} (h : row ∈ w150D5Samples0164) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0164.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0164, List.all_append, Bool.and_self,
      w150D5Samples0164Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0164_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0164) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0164.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0164, List.all_append, Bool.and_self,
      w150D5Samples0164Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0164_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0164) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0164.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0164, List.all_append, Bool.and_self,
      w150D5Samples0164Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0165Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7876, 9036, 10784, 14496, 15408], 16⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333360, 0⟩, ⟨16061946, 0⟩⟩⟩]

theorem w150D5Samples0165Chunk01_first : w150D5Samples0165Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0165Chunk01_second : w150D5Samples0165Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0165Chunk01_third : w150D5Samples0165Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0165Chunk01_fourth : w150D5Samples0165Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0165Chunk01_fifth : w150D5Samples0165Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0165 : List (SampleRow 5) :=
  w150D5Samples0165Chunk01

theorem w150D5Samples0165_first {row : SampleRow 5} (h : row ∈ w150D5Samples0165) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0165.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0165, List.all_append, Bool.and_self,
      w150D5Samples0165Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0165_second {row : SampleRow 5} (h : row ∈ w150D5Samples0165) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0165.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0165, List.all_append, Bool.and_self,
      w150D5Samples0165Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0165_third {row : SampleRow 5} (h : row ∈ w150D5Samples0165) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0165.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0165, List.all_append, Bool.and_self,
      w150D5Samples0165Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0165_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0165) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0165.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0165, List.all_append, Bool.and_self,
      w150D5Samples0165Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0165_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0165) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0165.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0165, List.all_append, Bool.and_self,
      w150D5Samples0165Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0166Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5660, 6036, 8088, 10872, 12544], 12⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333360, 0⟩, ⟨16061946, 0⟩⟩⟩,
  ⟨⟨![5750, 6306, 8088, 11310, 11746], 12⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333360, 0⟩, ⟨16061946, 0⟩⟩⟩]

theorem w150D5Samples0166Chunk01_first : w150D5Samples0166Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0166Chunk01_second : w150D5Samples0166Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0166Chunk01_third : w150D5Samples0166Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0166Chunk01_fourth : w150D5Samples0166Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0166Chunk01_fifth : w150D5Samples0166Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0166 : List (SampleRow 5) :=
  w150D5Samples0166Chunk01

theorem w150D5Samples0166_first {row : SampleRow 5} (h : row ∈ w150D5Samples0166) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0166.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0166, List.all_append, Bool.and_self,
      w150D5Samples0166Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0166_second {row : SampleRow 5} (h : row ∈ w150D5Samples0166) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0166.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0166, List.all_append, Bool.and_self,
      w150D5Samples0166Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0166_third {row : SampleRow 5} (h : row ∈ w150D5Samples0166) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0166.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0166, List.all_append, Bool.and_self,
      w150D5Samples0166Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0166_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0166) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0166.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0166, List.all_append, Bool.and_self,
      w150D5Samples0166Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0166_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0166) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0166.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0166, List.all_append, Bool.and_self,
      w150D5Samples0166Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0167Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3736, 3912, 5392, 7472, 8288], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨2461514, 0⟩, ⟨7333360, 0⟩, ⟨16061946, 0⟩⟩⟩,
  ⟨⟨![3183, 3261, 3787, 3865, 3904], 5⟩, ⟨⟨13846118, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨24000044, 0⟩, ⟨53115382, 0⟩⟩⟩,
  ⟨⟨![3183, 3261, 3735, 3813, 4008], 5⟩, ⟨⟨13846118, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨40000040, 0⟩, ⟨48499994, 0⟩⟩⟩]

theorem w150D5Samples0167Chunk01_first : w150D5Samples0167Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0167Chunk01_second : w150D5Samples0167Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0167Chunk01_third : w150D5Samples0167Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0167Chunk01_fourth : w150D5Samples0167Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0167Chunk01_fifth : w150D5Samples0167Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0167Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5046, 5202, 5692, 6132, 6728], 8⟩, ⟨⟨9230734, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨37333374, 0⟩, ⟨34346148, 0⟩⟩⟩]

theorem w150D5Samples0167Chunk02_first : w150D5Samples0167Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0167Chunk02_second : w150D5Samples0167Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0167Chunk02_third : w150D5Samples0167Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0167Chunk02_fourth : w150D5Samples0167Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0167Chunk02_fifth : w150D5Samples0167Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0167 : List (SampleRow 5) :=
  w150D5Samples0167Chunk01 ++ w150D5Samples0167Chunk02

theorem w150D5Samples0167_first {row : SampleRow 5} (h : row ∈ w150D5Samples0167) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0167.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0167, List.all_append, Bool.and_self,
      w150D5Samples0167Chunk01_first, w150D5Samples0167Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0167_second {row : SampleRow 5} (h : row ∈ w150D5Samples0167) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0167.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0167, List.all_append, Bool.and_self,
      w150D5Samples0167Chunk01_second, w150D5Samples0167Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0167_third {row : SampleRow 5} (h : row ∈ w150D5Samples0167) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0167.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0167, List.all_append, Bool.and_self,
      w150D5Samples0167Chunk01_third, w150D5Samples0167Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0167_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0167) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0167.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0167, List.all_append, Bool.and_self,
      w150D5Samples0167Chunk01_fourth, w150D5Samples0167Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0167_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0167) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0167.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0167, List.all_append, Bool.and_self,
      w150D5Samples0167Chunk01_fifth, w150D5Samples0167Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0168Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7275, 7705, 8598, 9098, 10524], 12⟩, ⟨⟨4615350, 0⟩, ⟨0, 0⟩, ⟨0, 9538490⟩, ⟨34666708, 0⟩, ⟨20192302, 0⟩⟩⟩,
  ⟨⟨![7062, 7634, 8574, 9058, 10872], 12⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 9538484⟩, ⟨10666708, 0⟩, ⟨20192302, 0⟩⟩⟩,
  ⟨⟨![3093, 3399, 4563, 4665, 5880], 6⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 14153868⟩, ⟨10666708, 0⟩, ⟨21965806, 0⟩⟩⟩]

theorem w150D5Samples0168Chunk01_first : w150D5Samples0168Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0168Chunk01_second : w150D5Samples0168Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0168Chunk01_third : w150D5Samples0168Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0168Chunk01_fourth : w150D5Samples0168Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0168Chunk01_fifth : w150D5Samples0168Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0168 : List (SampleRow 5) :=
  w150D5Samples0168Chunk01

theorem w150D5Samples0168_first {row : SampleRow 5} (h : row ∈ w150D5Samples0168) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0168.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0168, List.all_append, Bool.and_self,
      w150D5Samples0168Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0168_second {row : SampleRow 5} (h : row ∈ w150D5Samples0168) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0168.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0168, List.all_append, Bool.and_self,
      w150D5Samples0168Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0168_third {row : SampleRow 5} (h : row ∈ w150D5Samples0168) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0168.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0168, List.all_append, Bool.and_self,
      w150D5Samples0168Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0168_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0168) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0168.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0168, List.all_append, Bool.and_self,
      w150D5Samples0168Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0168_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0168) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0168.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0168, List.all_append, Bool.and_self,
      w150D5Samples0168Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
