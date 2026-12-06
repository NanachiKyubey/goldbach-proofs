import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0139Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2801, 3088, 3166, 3817, 3934, 4794], 6⟩, ⟨⟨0, 164461642⟩, ⟨0, 240000000⟩, ⟨0, 81538564⟩, ⟨94666784, 0⟩, ⟨92577282, 0⟩⟩⟩]

theorem w150D6Samples0139Chunk01_first : w150D6Samples0139Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0139Chunk01_second : w150D6Samples0139Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0139Chunk01_third : w150D6Samples0139Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0139Chunk01_fourth : w150D6Samples0139Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0139Chunk01_fifth : w150D6Samples0139Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0139 : List (SampleRow 6) :=
  w150D6Samples0139Chunk01

theorem w150D6Samples0139_first {row : SampleRow 6} (h : row ∈ w150D6Samples0139) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0139.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0139, List.all_append, Bool.and_self,
      w150D6Samples0139Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0139_second {row : SampleRow 6} (h : row ∈ w150D6Samples0139) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0139.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0139, List.all_append, Bool.and_self,
      w150D6Samples0139Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0139_third {row : SampleRow 6} (h : row ∈ w150D6Samples0139) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0139.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0139, List.all_append, Bool.and_self,
      w150D6Samples0139Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0139_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0139) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0139.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0139, List.all_append, Bool.and_self,
      w150D6Samples0139Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0139_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0139) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0139.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0139, List.all_append, Bool.and_self,
      w150D6Samples0139Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0140Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7154, 7624, 8218, 9286, 9724, 11994], 15⟩, ⟨⟨0, 164461642⟩, ⟨0, 240000000⟩, ⟨0, 76615488⟩, ⟨97333450, 0⟩, ⟨86050786, 0⟩⟩⟩]

theorem w150D6Samples0140Chunk01_first : w150D6Samples0140Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0140Chunk01_second : w150D6Samples0140Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0140Chunk01_third : w150D6Samples0140Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0140Chunk01_fourth : w150D6Samples0140Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0140Chunk01_fifth : w150D6Samples0140Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0140 : List (SampleRow 6) :=
  w150D6Samples0140Chunk01

theorem w150D6Samples0140_first {row : SampleRow 6} (h : row ∈ w150D6Samples0140) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0140.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0140, List.all_append, Bool.and_self,
      w150D6Samples0140Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0140_second {row : SampleRow 6} (h : row ∈ w150D6Samples0140) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0140.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0140, List.all_append, Bool.and_self,
      w150D6Samples0140Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0140_third {row : SampleRow 6} (h : row ∈ w150D6Samples0140) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0140.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0140, List.all_append, Bool.and_self,
      w150D6Samples0140Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0140_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0140) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0140.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0140, List.all_append, Bool.and_self,
      w150D6Samples0140Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0140_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0140) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0140.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0140, List.all_append, Bool.and_self,
      w150D6Samples0140Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0141Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11106, 11711, 11978, 14196, 14875, 18934], 23⟩, ⟨⟨0, 164461642⟩, ⟨0, 240000000⟩, ⟨0, 71692412⟩, ⟨100000116, 0⟩, ⟨79524290, 0⟩⟩⟩]

theorem w150D6Samples0141Chunk01_first : w150D6Samples0141Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0141Chunk01_second : w150D6Samples0141Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0141Chunk01_third : w150D6Samples0141Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0141Chunk01_fourth : w150D6Samples0141Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0141Chunk01_fifth : w150D6Samples0141Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0141 : List (SampleRow 6) :=
  w150D6Samples0141Chunk01

theorem w150D6Samples0141_first {row : SampleRow 6} (h : row ∈ w150D6Samples0141) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0141.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0141, List.all_append, Bool.and_self,
      w150D6Samples0141Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0141_second {row : SampleRow 6} (h : row ∈ w150D6Samples0141) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0141.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0141, List.all_append, Bool.and_self,
      w150D6Samples0141Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0141_third {row : SampleRow 6} (h : row ∈ w150D6Samples0141) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0141.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0141, List.all_append, Bool.and_self,
      w150D6Samples0141Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0141_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0141) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0141.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0141, List.all_append, Bool.and_self,
      w150D6Samples0141Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0141_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0141) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0141.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0141, List.all_append, Bool.and_self,
      w150D6Samples0141Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0142Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5301, 5781, 6270, 6543, 7035, 8670], 11⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 66461642⟩, ⟨80000116, 0⟩, ⟨76526428, 0⟩⟩⟩]

theorem w150D6Samples0142Chunk01_first : w150D6Samples0142Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0142Chunk01_second : w150D6Samples0142Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0142Chunk01_third : w150D6Samples0142Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0142Chunk01_fourth : w150D6Samples0142Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0142Chunk01_fifth : w150D6Samples0142Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0142 : List (SampleRow 6) :=
  w150D6Samples0142Chunk01

theorem w150D6Samples0142_first {row : SampleRow 6} (h : row ∈ w150D6Samples0142) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0142.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0142, List.all_append, Bool.and_self,
      w150D6Samples0142Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0142_second {row : SampleRow 6} (h : row ∈ w150D6Samples0142) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0142.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0142, List.all_append, Bool.and_self,
      w150D6Samples0142Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0142_third {row : SampleRow 6} (h : row ∈ w150D6Samples0142) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0142.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0142, List.all_append, Bool.and_self,
      w150D6Samples0142Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0142_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0142) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0142.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0142, List.all_append, Bool.and_self,
      w150D6Samples0142Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0142_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0142) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0142.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0142, List.all_append, Bool.and_self,
      w150D6Samples0142Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0143Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10012, 10735, 11137, 11744, 12522, 15850], 20⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 61538566⟩, ⟨82666782, 0⟩, ⟨69999932, 0⟩⟩⟩]

theorem w150D6Samples0143Chunk01_first : w150D6Samples0143Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0143Chunk01_second : w150D6Samples0143Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0143Chunk01_third : w150D6Samples0143Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0143Chunk01_fourth : w150D6Samples0143Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0143Chunk01_fifth : w150D6Samples0143Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0143 : List (SampleRow 6) :=
  w150D6Samples0143Chunk01

theorem w150D6Samples0143_first {row : SampleRow 6} (h : row ∈ w150D6Samples0143) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0143.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0143, List.all_append, Bool.and_self,
      w150D6Samples0143Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0143_second {row : SampleRow 6} (h : row ∈ w150D6Samples0143) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0143.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0143, List.all_append, Bool.and_self,
      w150D6Samples0143Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0143_third {row : SampleRow 6} (h : row ∈ w150D6Samples0143) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0143.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0143, List.all_append, Bool.and_self,
      w150D6Samples0143Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0143_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0143) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0143.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0143, List.all_append, Bool.and_self,
      w150D6Samples0143Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0143_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0143) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0143.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0143, List.all_append, Bool.and_self,
      w150D6Samples0143Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
