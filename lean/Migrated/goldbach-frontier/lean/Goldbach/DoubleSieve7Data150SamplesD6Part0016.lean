import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0069Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9943, 10614, 10776, 12215, 12864, 15588], 20⟩, ⟨⟨0, 164461642⟩, ⟨0, 240000000⟩, ⟨0, 80923170⟩, ⟨94666802, 0⟩, ⟨85558478, 0⟩⟩⟩]

theorem w150D6Samples0069Chunk01_first : w150D6Samples0069Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0069Chunk01_second : w150D6Samples0069Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0069Chunk01_third : w150D6Samples0069Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0069Chunk01_fourth : w150D6Samples0069Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0069Chunk01_fifth : w150D6Samples0069Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0069 : List (SampleRow 6) :=
  w150D6Samples0069Chunk01

theorem w150D6Samples0069_first {row : SampleRow 6} (h : row ∈ w150D6Samples0069) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0069.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0069, List.all_append, Bool.and_self,
      w150D6Samples0069Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0069_second {row : SampleRow 6} (h : row ∈ w150D6Samples0069) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0069.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0069, List.all_append, Bool.and_self,
      w150D6Samples0069Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0069_third {row : SampleRow 6} (h : row ∈ w150D6Samples0069) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0069.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0069, List.all_append, Bool.and_self,
      w150D6Samples0069Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0069_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0069) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0069.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0069, List.all_append, Bool.and_self,
      w150D6Samples0069Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0069_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0069) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0069.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0069, List.all_append, Bool.and_self,
      w150D6Samples0069Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0070Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5341, 5956, 6112, 6857, 7065, 8269], 11⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 73692400⟩, ⟨90222358, 0⟩, ⟨79676856, 0⟩⟩⟩]

theorem w150D6Samples0070Chunk01_first : w150D6Samples0070Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0070Chunk01_second : w150D6Samples0070Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0070Chunk01_third : w150D6Samples0070Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0070Chunk01_fourth : w150D6Samples0070Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0070Chunk01_fifth : w150D6Samples0070Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0070 : List (SampleRow 6) :=
  w150D6Samples0070Chunk01

theorem w150D6Samples0070_first {row : SampleRow 6} (h : row ∈ w150D6Samples0070) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0070.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0070, List.all_append, Bool.and_self,
      w150D6Samples0070Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0070_second {row : SampleRow 6} (h : row ∈ w150D6Samples0070) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0070.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0070, List.all_append, Bool.and_self,
      w150D6Samples0070Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0070_third {row : SampleRow 6} (h : row ∈ w150D6Samples0070) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0070.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0070, List.all_append, Bool.and_self,
      w150D6Samples0070Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0070_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0070) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0070.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0070, List.all_append, Bool.and_self,
      w150D6Samples0070Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0070_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0070) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0070.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0070, List.all_append, Bool.and_self,
      w150D6Samples0070Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0071Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10807, 11608, 12496, 13403, 14085, 16801], 22⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 72230862⟩, ⟨86444580, 0⟩, ⟨76611898, 0⟩⟩⟩]

theorem w150D6Samples0071Chunk01_first : w150D6Samples0071Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0071Chunk01_second : w150D6Samples0071Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0071Chunk01_third : w150D6Samples0071Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0071Chunk01_fourth : w150D6Samples0071Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0071Chunk01_fifth : w150D6Samples0071Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0071 : List (SampleRow 6) :=
  w150D6Samples0071Chunk01

theorem w150D6Samples0071_first {row : SampleRow 6} (h : row ∈ w150D6Samples0071) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0071.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0071, List.all_append, Bool.and_self,
      w150D6Samples0071Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0071_second {row : SampleRow 6} (h : row ∈ w150D6Samples0071) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0071.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0071, List.all_append, Bool.and_self,
      w150D6Samples0071Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0071_third {row : SampleRow 6} (h : row ∈ w150D6Samples0071) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0071.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0071, List.all_append, Bool.and_self,
      w150D6Samples0071Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0071_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0071) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0071.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0071, List.all_append, Bool.and_self,
      w150D6Samples0071Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0071_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0071) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0071.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0071, List.all_append, Bool.and_self,
      w150D6Samples0071Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0072Chunk01 : List (SampleRow 6) := [
  ⟨⟨![14150, 15068, 15509, 16726, 17762, 21585], 28⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 70769324⟩, ⟨82666802, 0⟩, ⟨73546940, 0⟩⟩⟩]

theorem w150D6Samples0072Chunk01_first : w150D6Samples0072Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0072Chunk01_second : w150D6Samples0072Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0072Chunk01_third : w150D6Samples0072Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0072Chunk01_fourth : w150D6Samples0072Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0072Chunk01_fifth : w150D6Samples0072Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0072 : List (SampleRow 6) :=
  w150D6Samples0072Chunk01

theorem w150D6Samples0072_first {row : SampleRow 6} (h : row ∈ w150D6Samples0072) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0072.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0072, List.all_append, Bool.and_self,
      w150D6Samples0072Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0072_second {row : SampleRow 6} (h : row ∈ w150D6Samples0072) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0072.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0072, List.all_append, Bool.and_self,
      w150D6Samples0072Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0072_third {row : SampleRow 6} (h : row ∈ w150D6Samples0072) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0072.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0072, List.all_append, Bool.and_self,
      w150D6Samples0072Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0072_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0072) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0072.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0072, List.all_append, Bool.and_self,
      w150D6Samples0072Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0072_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0072) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0072.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0072, List.all_append, Bool.and_self,
      w150D6Samples0072Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0073Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7612, 9198, 9706, 9960, 10276, 10848], 16⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 81230860⟩, ⟨83777916, 0⟩, ⟨89727712, 0⟩⟩⟩]

theorem w150D6Samples0073Chunk01_first : w150D6Samples0073Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0073Chunk01_second : w150D6Samples0073Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0073Chunk01_third : w150D6Samples0073Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0073Chunk01_fourth : w150D6Samples0073Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0073Chunk01_fifth : w150D6Samples0073Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0073 : List (SampleRow 6) :=
  w150D6Samples0073Chunk01

theorem w150D6Samples0073_first {row : SampleRow 6} (h : row ∈ w150D6Samples0073) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0073.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0073, List.all_append, Bool.and_self,
      w150D6Samples0073Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0073_second {row : SampleRow 6} (h : row ∈ w150D6Samples0073) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0073.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0073, List.all_append, Bool.and_self,
      w150D6Samples0073Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0073_third {row : SampleRow 6} (h : row ∈ w150D6Samples0073) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0073.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0073, List.all_append, Bool.and_self,
      w150D6Samples0073Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0073_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0073) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0073.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0073, List.all_append, Bool.and_self,
      w150D6Samples0073Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0073_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0073) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0073.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0073, List.all_append, Bool.and_self,
      w150D6Samples0073Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0074Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5336, 6234, 6570, 6738, 7148, 7574], 11⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 79769322⟩, ⟨80000138, 0⟩, ⟨86662754, 0⟩⟩⟩]

theorem w150D6Samples0074Chunk01_first : w150D6Samples0074Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0074Chunk01_second : w150D6Samples0074Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0074Chunk01_third : w150D6Samples0074Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0074Chunk01_fourth : w150D6Samples0074Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0074Chunk01_fifth : w150D6Samples0074Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0074 : List (SampleRow 6) :=
  w150D6Samples0074Chunk01

theorem w150D6Samples0074_first {row : SampleRow 6} (h : row ∈ w150D6Samples0074) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0074.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0074, List.all_append, Bool.and_self,
      w150D6Samples0074Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0074_second {row : SampleRow 6} (h : row ∈ w150D6Samples0074) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0074.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0074, List.all_append, Bool.and_self,
      w150D6Samples0074Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0074_third {row : SampleRow 6} (h : row ∈ w150D6Samples0074) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0074.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0074, List.all_append, Bool.and_self,
      w150D6Samples0074Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0074_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0074) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0074.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0074, List.all_append, Bool.and_self,
      w150D6Samples0074Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0074_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0074) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0074.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0074, List.all_append, Bool.and_self,
      w150D6Samples0074Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
