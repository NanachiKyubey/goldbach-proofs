import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0265Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7992, 8080, 8096, 8848, 10184], 12⟩, ⟨⟨9230736, 0⟩, ⟨124000000, 0⟩, ⟨101999968, 0⟩, ⟨0, 89333330⟩, ⟨51737590, 0⟩⟩⟩,
  ⟨⟨![5328, 5384, 5400, 5504, 7184], 8⟩, ⟨⟨4615352, 0⟩, ⟨124000000, 0⟩, ⟨111538430, 0⟩, ⟨0, 91999996⟩, ⟨41720282, 0⟩⟩⟩,
  ⟨⟨![5328, 5392, 5400, 5488, 7192], 8⟩, ⟨⟨0, 32⟩, ⟨124000000, 0⟩, ⟨121076892, 0⟩, ⟨0, 94666662⟩, ⟨31702974, 0⟩⟩⟩]

theorem w150D5Samples0265Chunk01_first : w150D5Samples0265Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0265Chunk01_second : w150D5Samples0265Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0265Chunk01_third : w150D5Samples0265Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0265Chunk01_fourth : w150D5Samples0265Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0265Chunk01_fifth : w150D5Samples0265Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0265 : List (SampleRow 5) :=
  w150D5Samples0265Chunk01

theorem w150D5Samples0265_first {row : SampleRow 5} (h : row ∈ w150D5Samples0265) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0265.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0265, List.all_append, Bool.and_self,
      w150D5Samples0265Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0265_second {row : SampleRow 5} (h : row ∈ w150D5Samples0265) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0265.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0265, List.all_append, Bool.and_self,
      w150D5Samples0265Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0265_third {row : SampleRow 5} (h : row ∈ w150D5Samples0265) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0265.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0265, List.all_append, Bool.and_self,
      w150D5Samples0265Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0265_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0265) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0265.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0265, List.all_append, Bool.and_self,
      w150D5Samples0265Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0265_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0265) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0265.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0265, List.all_append, Bool.and_self,
      w150D5Samples0265Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0266Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5976, 6060, 6072, 6156, 8136], 9⟩, ⟨⟨0, 24⟩, ⟨124000000, 0⟩, ⟨121076898, 0⟩, ⟨0, 118666662⟩, ⟨35390154, 0⟩⟩⟩,
  ⟨⟨![6672, 6728, 6744, 6784, 9072], 10⟩, ⟨⟨125846130, 0⟩, ⟨248000000, 0⟩, ⟨251692284, 0⟩, ⟨0, 254666662⟩, ⟨22856820, 0⟩⟩⟩,
  ⟨⟨![4632, 4708, 4720, 4744, 6396], 7⟩, ⟨⟨125846130, 0⟩, ⟨248000000, 0⟩, ⟨251692284, 0⟩, ⟨0, 254666662⟩, ⟨22856820, 0⟩⟩⟩]

theorem w150D5Samples0266Chunk01_first : w150D5Samples0266Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0266Chunk01_second : w150D5Samples0266Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0266Chunk01_third : w150D5Samples0266Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0266Chunk01_fourth : w150D5Samples0266Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0266Chunk01_fifth : w150D5Samples0266Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0266 : List (SampleRow 5) :=
  w150D5Samples0266Chunk01

theorem w150D5Samples0266_first {row : SampleRow 5} (h : row ∈ w150D5Samples0266) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0266.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0266, List.all_append, Bool.and_self,
      w150D5Samples0266Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0266_second {row : SampleRow 5} (h : row ∈ w150D5Samples0266) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0266.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0266, List.all_append, Bool.and_self,
      w150D5Samples0266Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0266_third {row : SampleRow 5} (h : row ∈ w150D5Samples0266) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0266.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0266, List.all_append, Bool.and_self,
      w150D5Samples0266Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0266_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0266) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0266.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0266, List.all_append, Bool.and_self,
      w150D5Samples0266Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0266_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0266) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0266.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0266, List.all_append, Bool.and_self,
      w150D5Samples0266Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0267Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7992, 8080, 8096, 9474, 9558], 12⟩, ⟨⟨9230736, 0⟩, ⟨124000000, 0⟩, ⟨101999962, 0⟩, ⟨0, 73333342⟩, ⟨33994854, 0⟩⟩⟩,
  ⟨⟨![10656, 10792, 11724, 12116, 12312], 16⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨24000018, 0⟩, ⟨66516022, 0⟩⟩⟩]

theorem w150D5Samples0267Chunk01_first : w150D5Samples0267Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0267Chunk01_second : w150D5Samples0267Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0267Chunk01_third : w150D5Samples0267Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0267Chunk01_fourth : w150D5Samples0267Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0267Chunk01_fifth : w150D5Samples0267Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0267 : List (SampleRow 5) :=
  w150D5Samples0267Chunk01

theorem w150D5Samples0267_first {row : SampleRow 5} (h : row ∈ w150D5Samples0267) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0267.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0267, List.all_append, Bool.and_self,
      w150D5Samples0267Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0267_second {row : SampleRow 5} (h : row ∈ w150D5Samples0267) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0267.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0267, List.all_append, Bool.and_self,
      w150D5Samples0267Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0267_third {row : SampleRow 5} (h : row ∈ w150D5Samples0267) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0267.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0267, List.all_append, Bool.and_self,
      w150D5Samples0267Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0267_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0267) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0267.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0267, List.all_append, Bool.and_self,
      w150D5Samples0267Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0267_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0267) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0267.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0267, List.all_append, Bool.and_self,
      w150D5Samples0267Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0268Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7992, 8088, 8452, 8844, 9824], 12⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨40000010, 0⟩, ⟨56760036, 0⟩⟩⟩]

theorem w150D5Samples0268Chunk01_first : w150D5Samples0268Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0268Chunk01_second : w150D5Samples0268Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0268Chunk01_third : w150D5Samples0268Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0268Chunk01_fourth : w150D5Samples0268Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0268Chunk01_fifth : w150D5Samples0268Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0268 : List (SampleRow 5) :=
  w150D5Samples0268Chunk01

theorem w150D5Samples0268_first {row : SampleRow 5} (h : row ∈ w150D5Samples0268) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0268.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0268, List.all_append, Bool.and_self,
      w150D5Samples0268Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0268_second {row : SampleRow 5} (h : row ∈ w150D5Samples0268) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0268.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0268, List.all_append, Bool.and_self,
      w150D5Samples0268Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0268_third {row : SampleRow 5} (h : row ∈ w150D5Samples0268) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0268.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0268, List.all_append, Bool.and_self,
      w150D5Samples0268Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0268_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0268) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0268.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0268, List.all_append, Bool.and_self,
      w150D5Samples0268Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0268_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0268) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0268.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0268, List.all_append, Bool.and_self,
      w150D5Samples0268Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0269Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10656, 10784, 10912, 11792, 13456], 16⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨37333344, 0⟩, ⟨45704268, 0⟩⟩⟩]

theorem w150D5Samples0269Chunk01_first : w150D5Samples0269Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0269Chunk01_second : w150D5Samples0269Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0269Chunk01_third : w150D5Samples0269Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0269Chunk01_fourth : w150D5Samples0269Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0269Chunk01_fifth : w150D5Samples0269Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0269 : List (SampleRow 5) :=
  w150D5Samples0269Chunk01

theorem w150D5Samples0269_first {row : SampleRow 5} (h : row ∈ w150D5Samples0269) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0269.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0269, List.all_append, Bool.and_self,
      w150D5Samples0269Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0269_second {row : SampleRow 5} (h : row ∈ w150D5Samples0269) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0269.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0269, List.all_append, Bool.and_self,
      w150D5Samples0269Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0269_third {row : SampleRow 5} (h : row ∈ w150D5Samples0269) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0269.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0269, List.all_append, Bool.and_self,
      w150D5Samples0269Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0269_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0269) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0269.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0269, List.all_append, Bool.and_self,
      w150D5Samples0269Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0269_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0269) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0269.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0269, List.all_append, Bool.and_self,
      w150D5Samples0269Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0270Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9324, 9432, 9532, 9600, 12512], 14⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538490⟩, ⟨34666678, 0⟩, ⟨34648500, 0⟩⟩⟩,
  ⟨⟨![7320, 7420, 7462, 7514, 9884], 11⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 101333322⟩, ⟨24977346, 0⟩⟩⟩]

theorem w150D5Samples0270Chunk01_first : w150D5Samples0270Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0270Chunk01_second : w150D5Samples0270Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0270Chunk01_third : w150D5Samples0270Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0270Chunk01_fourth : w150D5Samples0270Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0270Chunk01_fifth : w150D5Samples0270Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0270 : List (SampleRow 5) :=
  w150D5Samples0270Chunk01

theorem w150D5Samples0270_first {row : SampleRow 5} (h : row ∈ w150D5Samples0270) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0270.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0270, List.all_append, Bool.and_self,
      w150D5Samples0270Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0270_second {row : SampleRow 5} (h : row ∈ w150D5Samples0270) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0270.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0270, List.all_append, Bool.and_self,
      w150D5Samples0270Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0270_third {row : SampleRow 5} (h : row ∈ w150D5Samples0270) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0270.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0270, List.all_append, Bool.and_self,
      w150D5Samples0270Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0270_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0270) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0270.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0270, List.all_append, Bool.and_self,
      w150D5Samples0270Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0270_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0270) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0270.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0270, List.all_append, Bool.and_self,
      w150D5Samples0270Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
