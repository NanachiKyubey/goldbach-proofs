import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0354Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7263, 7287, 7299, 7323, 8756, 8872], 13⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 92923164⟩, ⟨10666794, 0⟩, ⟨101450784, 0⟩⟩⟩]

theorem w150D6Samples0354Chunk01_first : w150D6Samples0354Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0354Chunk01_second : w150D6Samples0354Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0354Chunk01_third : w150D6Samples0354Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0354Chunk01_fourth : w150D6Samples0354Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0354Chunk01_fifth : w150D6Samples0354Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0354 : List (SampleRow 6) :=
  w150D6Samples0354Chunk01

theorem w150D6Samples0354_first {row : SampleRow 6} (h : row ∈ w150D6Samples0354) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0354.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0354, List.all_append, Bool.and_self,
      w150D6Samples0354Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0354_second {row : SampleRow 6} (h : row ∈ w150D6Samples0354) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0354.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0354, List.all_append, Bool.and_self,
      w150D6Samples0354Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0354_third {row : SampleRow 6} (h : row ∈ w150D6Samples0354) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0354.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0354, List.all_append, Bool.and_self,
      w150D6Samples0354Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0354_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0354) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0354.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0354, List.all_append, Bool.and_self,
      w150D6Samples0354Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0354_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0354) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0354.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0354, List.all_append, Bool.and_self,
      w150D6Samples0354Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0355Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4696, 5036, 5240, 5648, 6740, 8640], 10⟩, ⟨⟨0, 165384714⟩, ⟨0, 240000000⟩, ⟨0, 93846256⟩, ⟨162666770, 0⟩, ⟨95348640, 0⟩⟩⟩]

theorem w150D6Samples0355Chunk01_first : w150D6Samples0355Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0355Chunk01_second : w150D6Samples0355Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0355Chunk01_third : w150D6Samples0355Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0355Chunk01_fourth : w150D6Samples0355Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0355Chunk01_fifth : w150D6Samples0355Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0355Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4798, 4934, 5138, 5546, 6740, 8844], 10⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 104000102⟩, ⟨180000104, 0⟩, ⟨104699922, 0⟩⟩⟩]

theorem w150D6Samples0355Chunk02_first : w150D6Samples0355Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0355Chunk02_second : w150D6Samples0355Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0355Chunk02_third : w150D6Samples0355Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0355Chunk02_fourth : w150D6Samples0355Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0355Chunk02_fifth : w150D6Samples0355Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0355 : List (SampleRow 6) :=
  w150D6Samples0355Chunk01 ++ w150D6Samples0355Chunk02

theorem w150D6Samples0355_first {row : SampleRow 6} (h : row ∈ w150D6Samples0355) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0355.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0355, List.all_append, Bool.and_self,
      w150D6Samples0355Chunk01_first, w150D6Samples0355Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0355_second {row : SampleRow 6} (h : row ∈ w150D6Samples0355) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0355.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0355, List.all_append, Bool.and_self,
      w150D6Samples0355Chunk01_second, w150D6Samples0355Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0355_third {row : SampleRow 6} (h : row ∈ w150D6Samples0355) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0355.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0355, List.all_append, Bool.and_self,
      w150D6Samples0355Chunk01_third, w150D6Samples0355Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0355_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0355) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0355.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0355, List.all_append, Bool.and_self,
      w150D6Samples0355Chunk01_fourth, w150D6Samples0355Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0355_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0355) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0355.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0355, List.all_append, Bool.and_self,
      w150D6Samples0355Chunk01_fifth, w150D6Samples0355Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0356Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4798, 5002, 5308, 5716, 6740, 8436], 10⟩, ⟨⟨0, 164923174⟩, ⟨0, 240000000⟩, ⟨0, 83692410⟩, ⟨145333436, 0⟩, ⟨85997358, 0⟩⟩⟩]

theorem w150D6Samples0356Chunk01_first : w150D6Samples0356Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0356Chunk01_second : w150D6Samples0356Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0356Chunk01_third : w150D6Samples0356Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0356Chunk01_fourth : w150D6Samples0356Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0356Chunk01_fifth : w150D6Samples0356Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0356 : List (SampleRow 6) :=
  w150D6Samples0356Chunk01

theorem w150D6Samples0356_first {row : SampleRow 6} (h : row ∈ w150D6Samples0356) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0356.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0356, List.all_append, Bool.and_self,
      w150D6Samples0356Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0356_second {row : SampleRow 6} (h : row ∈ w150D6Samples0356) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0356.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0356, List.all_append, Bool.and_self,
      w150D6Samples0356Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0356_third {row : SampleRow 6} (h : row ∈ w150D6Samples0356) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0356.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0356, List.all_append, Bool.and_self,
      w150D6Samples0356Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0356_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0356) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0356.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0356, List.all_append, Bool.and_self,
      w150D6Samples0356Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0356_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0356) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0356.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0356, List.all_append, Bool.and_self,
      w150D6Samples0356Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0357Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7934, 8282, 8456, 9216, 10784, 12928], 16⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 73538564⟩, ⟨128000102, 0⟩, ⟨76646076, 0⟩⟩⟩]

theorem w150D6Samples0357Chunk01_first : w150D6Samples0357Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0357Chunk01_second : w150D6Samples0357Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0357Chunk01_third : w150D6Samples0357Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0357Chunk01_fourth : w150D6Samples0357Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0357Chunk01_fifth : w150D6Samples0357Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0357 : List (SampleRow 6) :=
  w150D6Samples0357Chunk01

theorem w150D6Samples0357_first {row : SampleRow 6} (h : row ∈ w150D6Samples0357) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0357.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0357, List.all_append, Bool.and_self,
      w150D6Samples0357Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0357_second {row : SampleRow 6} (h : row ∈ w150D6Samples0357) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0357.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0357, List.all_append, Bool.and_self,
      w150D6Samples0357Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0357_third {row : SampleRow 6} (h : row ∈ w150D6Samples0357) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0357.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0357, List.all_append, Bool.and_self,
      w150D6Samples0357Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0357_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0357) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0357.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0357, List.all_append, Bool.and_self,
      w150D6Samples0357Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0357_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0357) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0357.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0357, List.all_append, Bool.and_self,
      w150D6Samples0357Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0358Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10094, 10626, 10892, 11060, 13480, 15848], 20⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 63384718⟩, ⟨110666768, 0⟩, ⟨67294794, 0⟩⟩⟩]

theorem w150D6Samples0358Chunk01_first : w150D6Samples0358Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0358Chunk01_second : w150D6Samples0358Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0358Chunk01_third : w150D6Samples0358Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0358Chunk01_fourth : w150D6Samples0358Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0358Chunk01_fifth : w150D6Samples0358Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0358 : List (SampleRow 6) :=
  w150D6Samples0358Chunk01

theorem w150D6Samples0358_first {row : SampleRow 6} (h : row ∈ w150D6Samples0358) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0358.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0358, List.all_append, Bool.and_self,
      w150D6Samples0358Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0358_second {row : SampleRow 6} (h : row ∈ w150D6Samples0358) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0358.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0358, List.all_append, Bool.and_self,
      w150D6Samples0358Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0358_third {row : SampleRow 6} (h : row ∈ w150D6Samples0358) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0358.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0358, List.all_append, Bool.and_self,
      w150D6Samples0358Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0358_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0358) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0358.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0358, List.all_append, Bool.and_self,
      w150D6Samples0358Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0358_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0358) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0358.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0358, List.all_append, Bool.and_self,
      w150D6Samples0358Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
