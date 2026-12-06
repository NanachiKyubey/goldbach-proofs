import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0081Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12103, 12588, 12777, 14891, 15377, 18664], 24⟩, ⟨⟨0, 172307794⟩, ⟨0, 240000000⟩, ⟨0, 85538554⟩, ⟨80666804, 0⟩, ⟨89479418, 0⟩⟩⟩]

theorem w150D6Samples0081Chunk01_first : w150D6Samples0081Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0081Chunk01_second : w150D6Samples0081Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0081Chunk01_third : w150D6Samples0081Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0081Chunk01_fourth : w150D6Samples0081Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0081Chunk01_fifth : w150D6Samples0081Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0081 : List (SampleRow 6) :=
  w150D6Samples0081Chunk01

theorem w150D6Samples0081_first {row : SampleRow 6} (h : row ∈ w150D6Samples0081) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0081.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0081, List.all_append, Bool.and_self,
      w150D6Samples0081Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0081_second {row : SampleRow 6} (h : row ∈ w150D6Samples0081) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0081.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0081, List.all_append, Bool.and_self,
      w150D6Samples0081Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0081_third {row : SampleRow 6} (h : row ∈ w150D6Samples0081) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0081.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0081, List.all_append, Bool.and_self,
      w150D6Samples0081Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0081_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0081) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0081.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0081, List.all_append, Bool.and_self,
      w150D6Samples0081Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0081_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0081) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0081.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0081, List.all_append, Bool.and_self,
      w150D6Samples0081Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0082Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8969, 9626, 10070, 11372, 11624, 13139], 18⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 78307784⟩, ⟨76222360, 0⟩, ⟨83597796, 0⟩⟩⟩]

theorem w150D6Samples0082Chunk01_first : w150D6Samples0082Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0082Chunk01_second : w150D6Samples0082Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0082Chunk01_third : w150D6Samples0082Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0082Chunk01_fourth : w150D6Samples0082Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0082Chunk01_fifth : w150D6Samples0082Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0082 : List (SampleRow 6) :=
  w150D6Samples0082Chunk01

theorem w150D6Samples0082_first {row : SampleRow 6} (h : row ∈ w150D6Samples0082) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0082.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0082, List.all_append, Bool.and_self,
      w150D6Samples0082Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0082_second {row : SampleRow 6} (h : row ∈ w150D6Samples0082) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0082.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0082, List.all_append, Bool.and_self,
      w150D6Samples0082Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0082_third {row : SampleRow 6} (h : row ∈ w150D6Samples0082) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0082.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0082, List.all_append, Bool.and_self,
      w150D6Samples0082Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0082_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0082) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0082.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0082, List.all_append, Bool.and_self,
      w150D6Samples0082Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0082_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0082) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0082.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0082, List.all_append, Bool.and_self,
      w150D6Samples0082Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0083Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8304, 8518, 8946, 10272, 10464, 11096], 16⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 79769322⟩, ⟨80000138, 0⟩, ⟨86662754, 0⟩⟩⟩]

theorem w150D6Samples0083Chunk01_first : w150D6Samples0083Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0083Chunk01_second : w150D6Samples0083Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0083Chunk01_third : w150D6Samples0083Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0083Chunk01_fourth : w150D6Samples0083Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0083Chunk01_fifth : w150D6Samples0083Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0083 : List (SampleRow 6) :=
  w150D6Samples0083Chunk01

theorem w150D6Samples0083_first {row : SampleRow 6} (h : row ∈ w150D6Samples0083) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0083.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0083, List.all_append, Bool.and_self,
      w150D6Samples0083Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0083_second {row : SampleRow 6} (h : row ∈ w150D6Samples0083) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0083.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0083, List.all_append, Bool.and_self,
      w150D6Samples0083Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0083_third {row : SampleRow 6} (h : row ∈ w150D6Samples0083) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0083.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0083, List.all_append, Bool.and_self,
      w150D6Samples0083Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0083_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0083) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0083.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0083, List.all_append, Bool.and_self,
      w150D6Samples0083Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0083_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0083) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0083.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0083, List.all_append, Bool.and_self,
      w150D6Samples0083Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0084Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12098, 12533, 13616, 14903, 15329, 17921], 24⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 76846246⟩, ⟨72444582, 0⟩, ⟨80532838, 0⟩⟩⟩]

theorem w150D6Samples0084Chunk01_first : w150D6Samples0084Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0084Chunk01_second : w150D6Samples0084Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0084Chunk01_third : w150D6Samples0084Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0084Chunk01_fourth : w150D6Samples0084Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0084Chunk01_fifth : w150D6Samples0084Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0084 : List (SampleRow 6) :=
  w150D6Samples0084Chunk01

theorem w150D6Samples0084_first {row : SampleRow 6} (h : row ∈ w150D6Samples0084) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0084.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0084, List.all_append, Bool.and_self,
      w150D6Samples0084Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0084_second {row : SampleRow 6} (h : row ∈ w150D6Samples0084) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0084.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0084, List.all_append, Bool.and_self,
      w150D6Samples0084Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0084_third {row : SampleRow 6} (h : row ∈ w150D6Samples0084) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0084.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0084, List.all_append, Bool.and_self,
      w150D6Samples0084Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0084_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0084) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0084.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0084, List.all_append, Bool.and_self,
      w150D6Samples0084Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0084_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0084) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0084.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0084, List.all_append, Bool.and_self,
      w150D6Samples0084Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0085Chunk01 : List (SampleRow 6) := [
  ⟨⟨![15035, 15557, 15953, 17539, 18217, 22099], 29⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 75384708⟩, ⟨68666804, 0⟩, ⟨77467880, 0⟩⟩⟩]

theorem w150D6Samples0085Chunk01_first : w150D6Samples0085Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0085Chunk01_second : w150D6Samples0085Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0085Chunk01_third : w150D6Samples0085Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0085Chunk01_fourth : w150D6Samples0085Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0085Chunk01_fifth : w150D6Samples0085Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0085 : List (SampleRow 6) :=
  w150D6Samples0085Chunk01

theorem w150D6Samples0085_first {row : SampleRow 6} (h : row ∈ w150D6Samples0085) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0085.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0085, List.all_append, Bool.and_self,
      w150D6Samples0085Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0085_second {row : SampleRow 6} (h : row ∈ w150D6Samples0085) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0085.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0085, List.all_append, Bool.and_self,
      w150D6Samples0085Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0085_third {row : SampleRow 6} (h : row ∈ w150D6Samples0085) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0085.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0085, List.all_append, Bool.and_self,
      w150D6Samples0085Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0085_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0085) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0085.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0085, List.all_append, Bool.and_self,
      w150D6Samples0085Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0085_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0085) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0085.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0085, List.all_append, Bool.and_self,
      w150D6Samples0085Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0086Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7808, 9040, 9712, 10088, 10112, 10840], 16⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 85846244⟩, ⟨69777918, 0⟩, ⟨93648652, 0⟩⟩⟩]

theorem w150D6Samples0086Chunk01_first : w150D6Samples0086Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0086Chunk01_second : w150D6Samples0086Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0086Chunk01_third : w150D6Samples0086Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0086Chunk01_fourth : w150D6Samples0086Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0086Chunk01_fifth : w150D6Samples0086Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0086 : List (SampleRow 6) :=
  w150D6Samples0086Chunk01

theorem w150D6Samples0086_first {row : SampleRow 6} (h : row ∈ w150D6Samples0086) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0086.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0086, List.all_append, Bool.and_self,
      w150D6Samples0086Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0086_second {row : SampleRow 6} (h : row ∈ w150D6Samples0086) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0086.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0086, List.all_append, Bool.and_self,
      w150D6Samples0086Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0086_third {row : SampleRow 6} (h : row ∈ w150D6Samples0086) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0086.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0086, List.all_append, Bool.and_self,
      w150D6Samples0086Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0086_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0086) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0086.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0086, List.all_append, Bool.and_self,
      w150D6Samples0086Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0086_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0086) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0086.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0086, List.all_append, Bool.and_self,
      w150D6Samples0086Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
