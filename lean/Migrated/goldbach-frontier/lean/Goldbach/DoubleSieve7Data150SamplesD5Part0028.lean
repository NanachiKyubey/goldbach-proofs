import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0135Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6723, 7521, 8080, 8096, 12780], 12⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨14666694, 0⟩, ⟨11523902, 0⟩⟩⟩,
  ⟨⟨![6222, 7354, 8080, 8096, 13448], 12⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨9538430, 0⟩, ⟨14666694, 0⟩, ⟨11523906, 0⟩⟩⟩]

theorem w150D5Samples0135Chunk01_first : w150D5Samples0135Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0135Chunk01_second : w150D5Samples0135Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0135Chunk01_third : w150D5Samples0135Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0135Chunk01_fourth : w150D5Samples0135Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0135Chunk01_fifth : w150D5Samples0135Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0135 : List (SampleRow 5) :=
  w150D5Samples0135Chunk01

theorem w150D5Samples0135_first {row : SampleRow 5} (h : row ∈ w150D5Samples0135) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0135.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0135, List.all_append, Bool.and_self,
      w150D5Samples0135Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0135_second {row : SampleRow 5} (h : row ∈ w150D5Samples0135) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0135.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0135, List.all_append, Bool.and_self,
      w150D5Samples0135Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0135_third {row : SampleRow 5} (h : row ∈ w150D5Samples0135) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0135.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0135, List.all_append, Bool.and_self,
      w150D5Samples0135Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0135_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0135) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0135.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0135, List.all_append, Bool.and_self,
      w150D5Samples0135Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0135_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0135) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0135.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0135, List.all_append, Bool.and_self,
      w150D5Samples0135Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0136Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4116, 4892, 5384, 5400, 9008], 8⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨7692278, 0⟩, ⟨14666694, 0⟩, ⟨18908946, 0⟩⟩⟩,
  ⟨⟨![4104, 4888, 5392, 5400, 9016], 8⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨5846126, 0⟩, ⟨14666694, 0⟩, ⟨26293986, 0⟩⟩⟩,
  ⟨⟨![5988, 7020, 8080, 8096, 14016], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨5230738, 0⟩, ⟨29333362, 0⟩, ⟨24929882, 0⟩⟩⟩]

theorem w150D5Samples0136Chunk01_first : w150D5Samples0136Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0136Chunk01_second : w150D5Samples0136Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0136Chunk01_third : w150D5Samples0136Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0136Chunk01_fourth : w150D5Samples0136Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0136Chunk01_fifth : w150D5Samples0136Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0136 : List (SampleRow 5) :=
  w150D5Samples0136Chunk01

theorem w150D5Samples0136_first {row : SampleRow 5} (h : row ∈ w150D5Samples0136) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0136.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0136, List.all_append, Bool.and_self,
      w150D5Samples0136Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0136_second {row : SampleRow 5} (h : row ∈ w150D5Samples0136) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0136.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0136, List.all_append, Bool.and_self,
      w150D5Samples0136Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0136_third {row : SampleRow 5} (h : row ∈ w150D5Samples0136) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0136.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0136, List.all_append, Bool.and_self,
      w150D5Samples0136Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0136_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0136) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0136.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0136, List.all_append, Bool.and_self,
      w150D5Samples0136Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0136_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0136) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0136.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0136, List.all_append, Bool.and_self,
      w150D5Samples0136Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0137Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6120, 7320, 8080, 8096, 13584], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4615354, 0⟩, ⟨14666694, 0⟩, ⟨26293986, 0⟩⟩⟩,
  ⟨⟨![4314, 4734, 6060, 6072, 11220], 9⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨5230738, 0⟩, ⟨21333362, 0⟩, ⟨24929882, 0⟩⟩⟩,
  ⟨⟨![5046, 5202, 5392, 6132, 7028], 8⟩, ⟨⟨9230734, 0⟩, ⟨0, 0⟩, ⟨0, 21384648⟩, ⟨32000034, 0⟩, ⟨43217506, 0⟩⟩⟩]

theorem w150D5Samples0137Chunk01_first : w150D5Samples0137Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0137Chunk01_second : w150D5Samples0137Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0137Chunk01_third : w150D5Samples0137Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0137Chunk01_fourth : w150D5Samples0137Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0137Chunk01_fifth : w150D5Samples0137Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0137 : List (SampleRow 5) :=
  w150D5Samples0137Chunk01

theorem w150D5Samples0137_first {row : SampleRow 5} (h : row ∈ w150D5Samples0137) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0137.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0137, List.all_append, Bool.and_self,
      w150D5Samples0137Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0137_second {row : SampleRow 5} (h : row ∈ w150D5Samples0137) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0137.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0137, List.all_append, Bool.and_self,
      w150D5Samples0137Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0137_third {row : SampleRow 5} (h : row ∈ w150D5Samples0137) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0137.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0137, List.all_append, Bool.and_self,
      w150D5Samples0137Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0137_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0137) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0137.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0137, List.all_append, Bool.and_self,
      w150D5Samples0137Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0137_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0137) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0137.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0137, List.all_append, Bool.and_self,
      w150D5Samples0137Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0138Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5583, 5821, 6072, 6836, 8088], 9⟩, ⟨⟨4615350, 0⟩, ⟨0, 0⟩, ⟨0, 11846186⟩, ⟨29333368, 0⟩, ⟨30102120, 0⟩⟩⟩,
  ⟨⟨![7404, 7748, 8088, 9088, 10872], 12⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846180⟩, ⟨5333368, 0⟩, ⟨30102120, 0⟩⟩⟩,
  ⟨⟨![4820, 5004, 5392, 6104, 7480], 8⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846180⟩, ⟨5333368, 0⟩, ⟨30102120, 0⟩⟩⟩]

theorem w150D5Samples0138Chunk01_first : w150D5Samples0138Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0138Chunk01_second : w150D5Samples0138Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0138Chunk01_third : w150D5Samples0138Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0138Chunk01_fourth : w150D5Samples0138Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0138Chunk01_fifth : w150D5Samples0138Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0138 : List (SampleRow 5) :=
  w150D5Samples0138Chunk01

theorem w150D5Samples0138_first {row : SampleRow 5} (h : row ∈ w150D5Samples0138) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0138.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0138, List.all_append, Bool.and_self,
      w150D5Samples0138Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0138_second {row : SampleRow 5} (h : row ∈ w150D5Samples0138) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0138.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0138, List.all_append, Bool.and_self,
      w150D5Samples0138Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0138_third {row : SampleRow 5} (h : row ∈ w150D5Samples0138) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0138.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0138, List.all_append, Bool.and_self,
      w150D5Samples0138Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0138_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0138) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0138.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0138, List.all_append, Bool.and_self,
      w150D5Samples0138Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0138_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0138) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0138.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0138, List.all_append, Bool.and_self,
      w150D5Samples0138Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0139Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6756, 7552, 8088, 9064, 11740], 12⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨2666702, 0⟩, ⟨19659812, 0⟩⟩⟩]

theorem w150D5Samples0139Chunk01_first : w150D5Samples0139Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0139Chunk01_second : w150D5Samples0139Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0139Chunk01_third : w150D5Samples0139Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0139Chunk01_fourth : w150D5Samples0139Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0139Chunk01_fifth : w150D5Samples0139Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0139 : List (SampleRow 5) :=
  w150D5Samples0139Chunk01

theorem w150D5Samples0139_first {row : SampleRow 5} (h : row ∈ w150D5Samples0139) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0139.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0139, List.all_append, Bool.and_self,
      w150D5Samples0139Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0139_second {row : SampleRow 5} (h : row ∈ w150D5Samples0139) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0139.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0139, List.all_append, Bool.and_self,
      w150D5Samples0139Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0139_third {row : SampleRow 5} (h : row ∈ w150D5Samples0139) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0139.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0139, List.all_append, Bool.and_self,
      w150D5Samples0139Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0139_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0139) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0139.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0139, List.all_append, Bool.and_self,
      w150D5Samples0139Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0139_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0139) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0139.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0139, List.all_append, Bool.and_self,
      w150D5Samples0139Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0140Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9522, 9914, 10784, 11548, 15832], 16⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨7230744, 0⟩, ⟨36, 0⟩, ⟨9217504, 0⟩⟩⟩,
  ⟨⟨![3832, 4912, 5392, 6104, 8560], 8⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 2153870⟩, ⟨10000036, 0⟩, ⟨27249554, 0⟩⟩⟩]

theorem w150D5Samples0140Chunk01_first : w150D5Samples0140Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0140Chunk01_second : w150D5Samples0140Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0140Chunk01_third : w150D5Samples0140Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0140Chunk01_fourth : w150D5Samples0140Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0140Chunk01_fifth : w150D5Samples0140Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0140 : List (SampleRow 5) :=
  w150D5Samples0140Chunk01

theorem w150D5Samples0140_first {row : SampleRow 5} (h : row ∈ w150D5Samples0140) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0140.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0140, List.all_append, Bool.and_self,
      w150D5Samples0140Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0140_second {row : SampleRow 5} (h : row ∈ w150D5Samples0140) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0140.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0140, List.all_append, Bool.and_self,
      w150D5Samples0140Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0140_third {row : SampleRow 5} (h : row ∈ w150D5Samples0140) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0140.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0140, List.all_append, Bool.and_self,
      w150D5Samples0140Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0140_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0140) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0140.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0140, List.all_append, Bool.and_self,
      w150D5Samples0140Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0140_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0140) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0140.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0140, List.all_append, Bool.and_self,
      w150D5Samples0140Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
