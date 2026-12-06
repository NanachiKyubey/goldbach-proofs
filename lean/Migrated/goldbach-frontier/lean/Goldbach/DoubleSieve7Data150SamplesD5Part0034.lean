import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0173Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4418, 5650, 6108, 6784, 9440], 9⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777818, 0⟩, ⟨19776490, 0⟩⟩⟩,
  ⟨⟨![8085, 9167, 10231, 10601, 15916], 15⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨9538440, 0⟩, ⟨40, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D5Samples0173Chunk01_first : w150D5Samples0173Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0173Chunk01_second : w150D5Samples0173Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0173Chunk01_third : w150D5Samples0173Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0173Chunk01_fourth : w150D5Samples0173Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0173Chunk01_fifth : w150D5Samples0173Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0173 : List (SampleRow 5) :=
  w150D5Samples0173Chunk01

theorem w150D5Samples0173_first {row : SampleRow 5} (h : row ∈ w150D5Samples0173) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0173.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0173, List.all_append, Bool.and_self,
      w150D5Samples0173Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0173_second {row : SampleRow 5} (h : row ∈ w150D5Samples0173) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0173.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0173, List.all_append, Bool.and_self,
      w150D5Samples0173Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0173_third {row : SampleRow 5} (h : row ∈ w150D5Samples0173) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0173.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0173, List.all_append, Bool.and_self,
      w150D5Samples0173Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0173_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0173) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0173.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0173, List.all_append, Bool.and_self,
      w150D5Samples0173Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0173_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0173) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0173.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0173, List.all_append, Bool.and_self,
      w150D5Samples0173Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0174Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6304, 7128, 8136, 8742, 12890], 12⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨10846134, 0⟩, ⟨6444484, 0⟩, ⟨9680336, 0⟩⟩⟩,
  ⟨⟨![5935, 6861, 8144, 8836, 13424], 12⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨6846134, 0⟩, ⟨6444484, 0⟩, ⟨11453840, 0⟩⟩⟩]

theorem w150D5Samples0174Chunk01_first : w150D5Samples0174Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0174Chunk01_second : w150D5Samples0174Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0174Chunk01_third : w150D5Samples0174Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0174Chunk01_fourth : w150D5Samples0174Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0174Chunk01_fifth : w150D5Samples0174Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0174 : List (SampleRow 5) :=
  w150D5Samples0174Chunk01

theorem w150D5Samples0174_first {row : SampleRow 5} (h : row ∈ w150D5Samples0174) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0174.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0174, List.all_append, Bool.and_self,
      w150D5Samples0174Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0174_second {row : SampleRow 5} (h : row ∈ w150D5Samples0174) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0174.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0174, List.all_append, Bool.and_self,
      w150D5Samples0174Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0174_third {row : SampleRow 5} (h : row ∈ w150D5Samples0174) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0174.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0174, List.all_append, Bool.and_self,
      w150D5Samples0174Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0174_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0174) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0174.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0174, List.all_append, Bool.and_self,
      w150D5Samples0174Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0174_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0174) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0174.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0174, List.all_append, Bool.and_self,
      w150D5Samples0174Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0175Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8311, 9429, 11840, 12520, 19100], 17⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨4153828, 0⟩, ⟨12888928, 0⟩, ⟨21134182, 0⟩⟩⟩,
  ⟨⟨![4104, 4888, 5424, 5440, 8944], 8⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨14153824, 0⟩, ⟨40, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D5Samples0175Chunk01_first : w150D5Samples0175Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0175Chunk01_second : w150D5Samples0175Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0175Chunk01_third : w150D5Samples0175Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0175Chunk01_fourth : w150D5Samples0175Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0175Chunk01_fifth : w150D5Samples0175Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0175 : List (SampleRow 5) :=
  w150D5Samples0175Chunk01

theorem w150D5Samples0175_first {row : SampleRow 5} (h : row ∈ w150D5Samples0175) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0175.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0175, List.all_append, Bool.and_self,
      w150D5Samples0175Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0175_second {row : SampleRow 5} (h : row ∈ w150D5Samples0175) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0175.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0175, List.all_append, Bool.and_self,
      w150D5Samples0175Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0175_third {row : SampleRow 5} (h : row ∈ w150D5Samples0175) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0175.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0175, List.all_append, Bool.and_self,
      w150D5Samples0175Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0175_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0175) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0175.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0175, List.all_append, Bool.and_self,
      w150D5Samples0175Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0175_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0175) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0175.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0175, List.all_append, Bool.and_self,
      w150D5Samples0175Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0176Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5094, 6098, 6776, 6840, 11192], 10⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨11461518, 0⟩, ⟨6444484, 0⟩, ⟨9680336, 0⟩⟩⟩,
  ⟨⟨![6102, 7314, 8132, 8156, 13496], 12⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨8769212, 0⟩, ⟨12888928, 0⟩, ⟨19360678, 0⟩⟩⟩]

theorem w150D5Samples0176Chunk01_first : w150D5Samples0176Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0176Chunk01_second : w150D5Samples0176Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0176Chunk01_third : w150D5Samples0176Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0176Chunk01_fourth : w150D5Samples0176Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0176Chunk01_fifth : w150D5Samples0176Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0176 : List (SampleRow 5) :=
  w150D5Samples0176Chunk01

theorem w150D5Samples0176_first {row : SampleRow 5} (h : row ∈ w150D5Samples0176) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0176.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0176, List.all_append, Bool.and_self,
      w150D5Samples0176Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0176_second {row : SampleRow 5} (h : row ∈ w150D5Samples0176) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0176.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0176, List.all_append, Bool.and_self,
      w150D5Samples0176Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0176_third {row : SampleRow 5} (h : row ∈ w150D5Samples0176) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0176.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0176, List.all_append, Bool.and_self,
      w150D5Samples0176Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0176_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0176) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0176.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0176, List.all_append, Bool.and_self,
      w150D5Samples0176Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0176_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0176) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0176.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0176, List.all_append, Bool.and_self,
      w150D5Samples0176Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0177Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7732, 8604, 11116, 11660, 18488], 16⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨2923056, 0⟩, ⟨12888928, 0⟩, ⟨21134182, 0⟩⟩⟩,
  ⟨⟨![4062, 4874, 5412, 5420, 9032], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨7538440, 0⟩, ⟨12888928, 0⟩, ⟨19360678, 0⟩⟩⟩]

theorem w150D5Samples0177Chunk01_first : w150D5Samples0177Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0177Chunk01_second : w150D5Samples0177Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0177Chunk01_third : w150D5Samples0177Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0177Chunk01_fourth : w150D5Samples0177Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0177Chunk01_fifth : w150D5Samples0177Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0177 : List (SampleRow 5) :=
  w150D5Samples0177Chunk01

theorem w150D5Samples0177_first {row : SampleRow 5} (h : row ∈ w150D5Samples0177) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0177.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0177, List.all_append, Bool.and_self,
      w150D5Samples0177Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0177_second {row : SampleRow 5} (h : row ∈ w150D5Samples0177) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0177.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0177, List.all_append, Bool.and_self,
      w150D5Samples0177Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0177_third {row : SampleRow 5} (h : row ∈ w150D5Samples0177) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0177.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0177, List.all_append, Bool.and_self,
      w150D5Samples0177Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0177_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0177) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0177.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0177, List.all_append, Bool.and_self,
      w150D5Samples0177Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0177_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0177) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0177.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0177, List.all_append, Bool.and_self,
      w150D5Samples0177Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0178Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3729, 3891, 5502, 5916, 9762], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨2923056, 0⟩, ⟨4888928, 0⟩, ⟨21134182, 0⟩⟩⟩,
  ⟨⟨![4005, 4719, 6084, 6894, 7098], 8⟩, ⟨⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 2307726⟩, ⟨37333368, 0⟩, ⟨5861104, 0⟩⟩⟩,
  ⟨⟨![5424, 5768, 6336, 7310, 7562], 9⟩, ⟨⟨9230734, 0⟩, ⟨0, 0⟩, ⟨0, 19076954⟩, ⟨53333368, 0⟩, ⟨28307684, 0⟩⟩⟩]

theorem w150D5Samples0178Chunk01_first : w150D5Samples0178Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0178Chunk01_second : w150D5Samples0178Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0178Chunk01_third : w150D5Samples0178Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0178Chunk01_fourth : w150D5Samples0178Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0178Chunk01_fifth : w150D5Samples0178Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0178 : List (SampleRow 5) :=
  w150D5Samples0178Chunk01

theorem w150D5Samples0178_first {row : SampleRow 5} (h : row ∈ w150D5Samples0178) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0178.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0178, List.all_append, Bool.and_self,
      w150D5Samples0178Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0178_second {row : SampleRow 5} (h : row ∈ w150D5Samples0178) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0178.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0178, List.all_append, Bool.and_self,
      w150D5Samples0178Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0178_third {row : SampleRow 5} (h : row ∈ w150D5Samples0178) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0178.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0178, List.all_append, Bool.and_self,
      w150D5Samples0178Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0178_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0178) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0178.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0178, List.all_append, Bool.and_self,
      w150D5Samples0178Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0178_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0178) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0178.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0178, List.all_append, Bool.and_self,
      w150D5Samples0178Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
