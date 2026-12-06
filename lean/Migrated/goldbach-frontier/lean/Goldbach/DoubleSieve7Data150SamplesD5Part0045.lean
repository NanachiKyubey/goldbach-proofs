import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0226Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5112, 5328, 5980, 6148, 6232], 8⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨24000024, 0⟩, ⟨51613464, 0⟩⟩⟩,
  ⟨⟨![5112, 5328, 5868, 6036, 6456], 8⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨40000018, 0⟩, ⟨46998076, 0⟩⟩⟩,
  ⟨⟨![7584, 7992, 8436, 9096, 10092], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨37333352, 0⟩, ⟨34346154, 0⟩⟩⟩]

theorem w150D5Samples0226Chunk01_first : w150D5Samples0226Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0226Chunk01_second : w150D5Samples0226Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0226Chunk01_third : w150D5Samples0226Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0226Chunk01_fourth : w150D5Samples0226Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0226Chunk01_fifth : w150D5Samples0226Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0226 : List (SampleRow 5) :=
  w150D5Samples0226Chunk01

theorem w150D5Samples0226_first {row : SampleRow 5} (h : row ∈ w150D5Samples0226) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0226.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0226, List.all_append, Bool.and_self,
      w150D5Samples0226Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0226_second {row : SampleRow 5} (h : row ∈ w150D5Samples0226) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0226.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0226, List.all_append, Bool.and_self,
      w150D5Samples0226Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0226_third {row : SampleRow 5} (h : row ∈ w150D5Samples0226) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0226.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0226, List.all_append, Bool.and_self,
      w150D5Samples0226Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0226_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0226) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0226.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0226, List.all_append, Bool.and_self,
      w150D5Samples0226Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0226_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0226) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0226.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0226, List.all_append, Bool.and_self,
      w150D5Samples0226Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0227Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9652, 10656, 11330, 11866, 14096], 16⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538490⟩, ⟨34666686, 0⟩, ⟨21694232, 0⟩⟩⟩]

theorem w150D5Samples0227Chunk01_first : w150D5Samples0227Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0227Chunk01_second : w150D5Samples0227Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0227Chunk01_third : w150D5Samples0227Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0227Chunk01_fourth : w150D5Samples0227Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0227Chunk01_fifth : w150D5Samples0227Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0227 : List (SampleRow 5) :=
  w150D5Samples0227Chunk01

theorem w150D5Samples0227_first {row : SampleRow 5} (h : row ∈ w150D5Samples0227) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0227.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0227, List.all_append, Bool.and_self,
      w150D5Samples0227Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0227_second {row : SampleRow 5} (h : row ∈ w150D5Samples0227) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0227.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0227, List.all_append, Bool.and_self,
      w150D5Samples0227Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0227_third {row : SampleRow 5} (h : row ∈ w150D5Samples0227) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0227.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0227, List.all_append, Bool.and_self,
      w150D5Samples0227Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0227_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0227) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0227.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0227, List.all_append, Bool.and_self,
      w150D5Samples0227Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0227_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0227) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0227.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0227, List.all_append, Bool.and_self,
      w150D5Samples0227Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0228Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7050, 7968, 8472, 8862, 10848], 12⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨0, 9538484⟩, ⟨10666686, 0⟩, ⟨25381412, 0⟩⟩⟩,
  ⟨⟨![7470, 8688, 9228, 9606, 11808], 13⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333352, 0⟩, ⟨11598078, 0⟩⟩⟩]

theorem w150D5Samples0228Chunk01_first : w150D5Samples0228Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0228Chunk01_second : w150D5Samples0228Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0228Chunk01_third : w150D5Samples0228Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0228Chunk01_fourth : w150D5Samples0228Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0228Chunk01_fifth : w150D5Samples0228Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0228 : List (SampleRow 5) :=
  w150D5Samples0228Chunk01

theorem w150D5Samples0228_first {row : SampleRow 5} (h : row ∈ w150D5Samples0228) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0228.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0228, List.all_append, Bool.and_self,
      w150D5Samples0228Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0228_second {row : SampleRow 5} (h : row ∈ w150D5Samples0228) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0228.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0228, List.all_append, Bool.and_self,
      w150D5Samples0228Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0228_third {row : SampleRow 5} (h : row ∈ w150D5Samples0228) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0228.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0228, List.all_append, Bool.and_self,
      w150D5Samples0228Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0228_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0228) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0228.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0228, List.all_append, Bool.and_self,
      w150D5Samples0228Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0228_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0228) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0228.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0228, List.all_append, Bool.and_self,
      w150D5Samples0228Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0229Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10560, 13328, 13972, 14782, 19358], 20⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333352, 0⟩, ⟨11598078, 0⟩⟩⟩]

theorem w150D5Samples0229Chunk01_first : w150D5Samples0229Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0229Chunk01_second : w150D5Samples0229Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0229Chunk01_third : w150D5Samples0229Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0229Chunk01_fourth : w150D5Samples0229Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0229Chunk01_fifth : w150D5Samples0229Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0229 : List (SampleRow 5) :=
  w150D5Samples0229Chunk01

theorem w150D5Samples0229_first {row : SampleRow 5} (h : row ∈ w150D5Samples0229) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0229.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0229, List.all_append, Bool.and_self,
      w150D5Samples0229Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0229_second {row : SampleRow 5} (h : row ∈ w150D5Samples0229) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0229.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0229, List.all_append, Bool.and_self,
      w150D5Samples0229Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0229_third {row : SampleRow 5} (h : row ∈ w150D5Samples0229) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0229.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0229, List.all_append, Bool.and_self,
      w150D5Samples0229Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0229_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0229) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0229.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0229, List.all_append, Bool.and_self,
      w150D5Samples0229Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0229_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0229) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0229.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0229, List.all_append, Bool.and_self,
      w150D5Samples0229Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0230Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7328, 7992, 8132, 8172, 11576], 12⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538440, 0⟩, ⟨0, 130666648⟩, ⟨3003848, 0⟩⟩⟩,
  ⟨⟨![7264, 9988, 10280, 10756, 15712], 15⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨5333352, 0⟩, ⟨11598078, 0⟩⟩⟩]

theorem w150D5Samples0230Chunk01_first : w150D5Samples0230Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0230Chunk01_second : w150D5Samples0230Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0230Chunk01_third : w150D5Samples0230Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0230Chunk01_fourth : w150D5Samples0230Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0230Chunk01_fifth : w150D5Samples0230Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0230 : List (SampleRow 5) :=
  w150D5Samples0230Chunk01

theorem w150D5Samples0230_first {row : SampleRow 5} (h : row ∈ w150D5Samples0230) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0230.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0230, List.all_append, Bool.and_self,
      w150D5Samples0230Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0230_second {row : SampleRow 5} (h : row ∈ w150D5Samples0230) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0230.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0230, List.all_append, Bool.and_self,
      w150D5Samples0230Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0230_third {row : SampleRow 5} (h : row ∈ w150D5Samples0230) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0230.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0230, List.all_append, Bool.and_self,
      w150D5Samples0230Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0230_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0230) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0230.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0230, List.all_append, Bool.and_self,
      w150D5Samples0230Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0230_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0230) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0230.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0230, List.all_append, Bool.and_self,
      w150D5Samples0230Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0231Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3664, 5296, 5424, 5896, 8520], 8⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 141230790⟩, ⟨144000018, 0⟩, ⟨176730770, 0⟩⟩⟩,
  ⟨⟨![7052, 9320, 9484, 9540, 15004], 14⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538440, 0⟩, ⟨0, 130666648⟩, ⟨3003848, 0⟩⟩⟩,
  ⟨⟨![2296, 3308, 3388, 3436, 5572], 5⟩, ⟨⟨0, 615408⟩, ⟨0, 0⟩, ⟨0, 131692328⟩, ⟨8000018, 0⟩, ⟨168136540, 0⟩⟩⟩]

theorem w150D5Samples0231Chunk01_first : w150D5Samples0231Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0231Chunk01_second : w150D5Samples0231Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0231Chunk01_third : w150D5Samples0231Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0231Chunk01_fourth : w150D5Samples0231Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0231Chunk01_fifth : w150D5Samples0231Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0231 : List (SampleRow 5) :=
  w150D5Samples0231Chunk01

theorem w150D5Samples0231_first {row : SampleRow 5} (h : row ∈ w150D5Samples0231) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0231.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0231, List.all_append, Bool.and_self,
      w150D5Samples0231Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0231_second {row : SampleRow 5} (h : row ∈ w150D5Samples0231) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0231.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0231, List.all_append, Bool.and_self,
      w150D5Samples0231Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0231_third {row : SampleRow 5} (h : row ∈ w150D5Samples0231) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0231.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0231, List.all_append, Bool.and_self,
      w150D5Samples0231Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0231_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0231) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0231.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0231, List.all_append, Bool.and_self,
      w150D5Samples0231Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0231_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0231) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0231.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0231, List.all_append, Bool.and_self,
      w150D5Samples0231Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
