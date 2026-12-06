import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0061Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4708, 4966, 5095, 6636, 7395], 8⟩, ⟨⟨9230738, 0⟩, ⟨0, 0⟩, ⟨0, 21384648⟩, ⟨24000036, 0⟩, ⟨30961524, 0⟩⟩⟩,
  ⟨⟨![4442, 4814, 5000, 7092, 7452], 8⟩, ⟨⟨13230738, 0⟩, ⟨0, 0⟩, ⟨0, 18615416⟩, ⟨26666702, 0⟩, ⟨37576908, 0⟩⟩⟩,
  ⟨⟨![4626, 4884, 5181, 6546, 7563], 8⟩, ⟨⟨4615354, 0⟩, ⟨0, 0⟩, ⟨0, 11846186⟩, ⟨16000036, 0⟩, ⟨21410242, 0⟩⟩⟩]

theorem w150D5Samples0061Chunk01_first : w150D5Samples0061Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0061Chunk01_second : w150D5Samples0061Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0061Chunk01_third : w150D5Samples0061Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0061Chunk01_fourth : w150D5Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0061Chunk01_fifth : w150D5Samples0061Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0061 : List (SampleRow 5) :=
  w150D5Samples0061Chunk01

theorem w150D5Samples0061_first {row : SampleRow 5} (h : row ∈ w150D5Samples0061) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0061.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0061, List.all_append, Bool.and_self,
      w150D5Samples0061Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0061_second {row : SampleRow 5} (h : row ∈ w150D5Samples0061) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0061.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0061, List.all_append, Bool.and_self,
      w150D5Samples0061Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0061_third {row : SampleRow 5} (h : row ∈ w150D5Samples0061) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0061.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0061, List.all_append, Bool.and_self,
      w150D5Samples0061Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0061_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0061) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0061.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0061, List.all_append, Bool.and_self,
      w150D5Samples0061Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0061_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0061) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0061.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0061, List.all_append, Bool.and_self,
      w150D5Samples0061Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0062Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5958, 6510, 7014, 9612, 10506], 11⟩, ⟨⟨8615354, 0⟩, ⟨0, 0⟩, ⟨0, 9076954⟩, ⟨18666702, 0⟩, ⟨28025626, 0⟩⟩⟩,
  ⟨⟨![5031, 5556, 5802, 7230, 8781], 9⟩, ⟨⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 2307724⟩, ⟨8000036, 0⟩, ⟨11858960, 0⟩⟩⟩]

theorem w150D5Samples0062Chunk01_first : w150D5Samples0062Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0062Chunk01_second : w150D5Samples0062Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0062Chunk01_third : w150D5Samples0062Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0062Chunk01_fourth : w150D5Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0062Chunk01_fifth : w150D5Samples0062Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0062 : List (SampleRow 5) :=
  w150D5Samples0062Chunk01

theorem w150D5Samples0062_first {row : SampleRow 5} (h : row ∈ w150D5Samples0062) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0062.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0062, List.all_append, Bool.and_self,
      w150D5Samples0062Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0062_second {row : SampleRow 5} (h : row ∈ w150D5Samples0062) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0062.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0062, List.all_append, Bool.and_self,
      w150D5Samples0062Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0062_third {row : SampleRow 5} (h : row ∈ w150D5Samples0062) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0062.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0062, List.all_append, Bool.and_self,
      w150D5Samples0062Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0062_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0062) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0062.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0062, List.all_append, Bool.and_self,
      w150D5Samples0062Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0062_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0062) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0062.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0062, List.all_append, Bool.and_self,
      w150D5Samples0062Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0063Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7878, 9135, 9429, 12792, 14766], 15⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨461508, 0⟩, ⟨10666702, 0⟩, ⟨18474344, 0⟩⟩⟩,
  ⟨⟨![4659, 4746, 5082, 6342, 7971], 8⟩, ⟨⟨0, 4615414⟩, ⟨0, 0⟩, ⟨7230738, 0⟩, ⟨36, 0⟩, ⟨2307678, 0⟩⟩⟩]

theorem w150D5Samples0063Chunk01_first : w150D5Samples0063Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0063Chunk01_second : w150D5Samples0063Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0063Chunk01_third : w150D5Samples0063Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0063Chunk01_fourth : w150D5Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0063Chunk01_fifth : w150D5Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0063 : List (SampleRow 5) :=
  w150D5Samples0063Chunk01

theorem w150D5Samples0063_first {row : SampleRow 5} (h : row ∈ w150D5Samples0063) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0063.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0063, List.all_append, Bool.and_self,
      w150D5Samples0063Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0063_second {row : SampleRow 5} (h : row ∈ w150D5Samples0063) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0063.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0063, List.all_append, Bool.and_self,
      w150D5Samples0063Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0063_third {row : SampleRow 5} (h : row ∈ w150D5Samples0063) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0063.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0063, List.all_append, Bool.and_self,
      w150D5Samples0063Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0063_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0063) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0063.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0063, List.all_append, Bool.and_self,
      w150D5Samples0063Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0063_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0063) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0063.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0063, List.all_append, Bool.and_self,
      w150D5Samples0063Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0064Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6256, 6349, 6721, 9180, 11094], 11⟩, ⟨⟨0, 615414⟩, ⟨0, 0⟩, ⟨9999970, 0⟩, ⟨2666702, 0⟩, ⟨8923062, 0⟩⟩⟩,
  ⟨⟨![5241, 6495, 6855, 9354, 11655], 11⟩, ⟨⟨11538430, 0⟩, ⟨0, 0⟩, ⟨7384584, 0⟩, ⟨20000034, 0⟩, ⟨15269216, 0⟩⟩⟩,
  ⟨⟨![2580, 2670, 2850, 4410, 5490], 5⟩, ⟨⟨9538430, 0⟩, ⟨0, 0⟩, ⟨19230738, 0⟩, ⟨16666700, 0⟩, ⟨4115370, 0⟩⟩⟩]

theorem w150D5Samples0064Chunk01_first : w150D5Samples0064Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0064Chunk01_second : w150D5Samples0064Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0064Chunk01_third : w150D5Samples0064Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0064Chunk01_fourth : w150D5Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0064Chunk01_fifth : w150D5Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0064 : List (SampleRow 5) :=
  w150D5Samples0064Chunk01

theorem w150D5Samples0064_first {row : SampleRow 5} (h : row ∈ w150D5Samples0064) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0064.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0064, List.all_append, Bool.and_self,
      w150D5Samples0064Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0064_second {row : SampleRow 5} (h : row ∈ w150D5Samples0064) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0064.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0064, List.all_append, Bool.and_self,
      w150D5Samples0064Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0064_third {row : SampleRow 5} (h : row ∈ w150D5Samples0064) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0064.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0064, List.all_append, Bool.and_self,
      w150D5Samples0064Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0064_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0064) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0064.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0064, List.all_append, Bool.and_self,
      w150D5Samples0064Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0064_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0064) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0064.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0064, List.all_append, Bool.and_self,
      w150D5Samples0064Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0065Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5457, 6144, 6594, 9354, 12051], 11⟩, ⟨⟨6923046, 0⟩, ⟨0, 0⟩, ⟨16923046, 0⟩, ⟨12000034, 0⟩, ⟨5717934, 0⟩⟩⟩,
  ⟨⟨![2565, 2655, 3210, 4410, 5160], 5⟩, ⟨⟨13538430, 0⟩, ⟨0, 0⟩, ⟨0, 4461570⟩, ⟨23333368, 0⟩, ⟨26423062, 0⟩⟩⟩,
  ⟨⟨![6459, 7419, 8265, 11064, 13593], 13⟩, ⟨⟨8923046, 0⟩, ⟨0, 0⟩, ⟨5076892, 0⟩, ⟨15333368, 0⟩, ⟨16871780, 0⟩⟩⟩]

theorem w150D5Samples0065Chunk01_first : w150D5Samples0065Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0065Chunk01_second : w150D5Samples0065Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0065Chunk01_third : w150D5Samples0065Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0065Chunk01_fourth : w150D5Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0065Chunk01_fifth : w150D5Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0065 : List (SampleRow 5) :=
  w150D5Samples0065Chunk01

theorem w150D5Samples0065_first {row : SampleRow 5} (h : row ∈ w150D5Samples0065) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0065.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0065, List.all_append, Bool.and_self,
      w150D5Samples0065Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0065_second {row : SampleRow 5} (h : row ∈ w150D5Samples0065) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0065.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0065, List.all_append, Bool.and_self,
      w150D5Samples0065Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0065_third {row : SampleRow 5} (h : row ∈ w150D5Samples0065) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0065.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0065, List.all_append, Bool.and_self,
      w150D5Samples0065Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0065_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0065) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0065.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0065, List.all_append, Bool.and_self,
      w150D5Samples0065Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0065_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0065) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0065.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0065, List.all_append, Bool.and_self,
      w150D5Samples0065Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0066Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8292, 8664, 9963, 13422, 17259], 16⟩, ⟨⟨4307662, 0⟩, ⟨0, 0⟩, ⟨14615354, 0⟩, ⟨7333368, 0⟩, ⟨7320498, 0⟩⟩⟩]

theorem w150D5Samples0066Chunk01_first : w150D5Samples0066Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0066Chunk01_second : w150D5Samples0066Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0066Chunk01_third : w150D5Samples0066Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0066Chunk01_fourth : w150D5Samples0066Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0066Chunk01_fifth : w150D5Samples0066Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0066 : List (SampleRow 5) :=
  w150D5Samples0066Chunk01

theorem w150D5Samples0066_first {row : SampleRow 5} (h : row ∈ w150D5Samples0066) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0066.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0066, List.all_append, Bool.and_self,
      w150D5Samples0066Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0066_second {row : SampleRow 5} (h : row ∈ w150D5Samples0066) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0066.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0066, List.all_append, Bool.and_self,
      w150D5Samples0066Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0066_third {row : SampleRow 5} (h : row ∈ w150D5Samples0066) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0066.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0066, List.all_append, Bool.and_self,
      w150D5Samples0066Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0066_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0066) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0066.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0066, List.all_append, Bool.and_self,
      w150D5Samples0066Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0066_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0066) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0066.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0066, List.all_append, Bool.and_self,
      w150D5Samples0066Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
