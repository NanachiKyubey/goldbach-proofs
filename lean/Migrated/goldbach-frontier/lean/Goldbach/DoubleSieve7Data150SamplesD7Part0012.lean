import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0027Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8582, 8633, 9126, 9228, 9398, 9823, 10010], 18⟩, ⟨⟨0, 329231094⟩, ⟨0, 480000000⟩, ⟨0, 166410512⟩, ⟨776666982, 0⟩, ⟨249454908, 0⟩⟩⟩]

theorem w150D7Samples0027Chunk01_first : w150D7Samples0027Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0027Chunk01_second : w150D7Samples0027Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0027Chunk01_third : w150D7Samples0027Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0027Chunk01_fourth : w150D7Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0027Chunk01_fifth : w150D7Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0027 : List (SampleRow 7) :=
  w150D7Samples0027Chunk01

theorem w150D7Samples0027_first {row : SampleRow 7} (h : row ∈ w150D7Samples0027) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0027.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0027, List.all_append, Bool.and_self,
      w150D7Samples0027Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0027_second {row : SampleRow 7} (h : row ∈ w150D7Samples0027) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0027.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0027, List.all_append, Bool.and_self,
      w150D7Samples0027Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0027_third {row : SampleRow 7} (h : row ∈ w150D7Samples0027) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0027.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0027, List.all_append, Bool.and_self,
      w150D7Samples0027Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0027_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0027) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0027.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0027, List.all_append, Bool.and_self,
      w150D7Samples0027Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0027_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0027) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0027.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0027, List.all_append, Bool.and_self,
      w150D7Samples0027Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0028Chunk01 : List (SampleRow 7) := [
  ⟨⟨![6639, 6690, 7132, 7234, 7285, 7676, 7744], 14⟩, ⟨⟨0, 304384940⟩, ⟨0, 432000000⟩, ⟨0, 139436152⟩, ⟨763333648, 0⟩, ⟨226661320, 0⟩⟩⟩]

theorem w150D7Samples0028Chunk01_first : w150D7Samples0028Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0028Chunk01_second : w150D7Samples0028Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0028Chunk01_third : w150D7Samples0028Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0028Chunk01_fourth : w150D7Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0028Chunk01_fifth : w150D7Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0028 : List (SampleRow 7) :=
  w150D7Samples0028Chunk01

theorem w150D7Samples0028_first {row : SampleRow 7} (h : row ∈ w150D7Samples0028) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0028.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0028, List.all_append, Bool.and_self,
      w150D7Samples0028Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0028_second {row : SampleRow 7} (h : row ∈ w150D7Samples0028) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0028.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0028, List.all_append, Bool.and_self,
      w150D7Samples0028Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0028_third {row : SampleRow 7} (h : row ∈ w150D7Samples0028) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0028.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0028, List.all_append, Bool.and_self,
      w150D7Samples0028Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0028_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0028) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0028.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0028, List.all_append, Bool.and_self,
      w150D7Samples0028Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0028_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0028) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0028.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0028, List.all_append, Bool.and_self,
      w150D7Samples0028Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0029Chunk01 : List (SampleRow 7) := [
  ⟨⟨![14986, 15241, 15360, 15598, 16159, 16720, 17536], 31⟩, ⟨⟨0, 378923402⟩, ⟨0, 576000000⟩, ⟨0, 220359232⟩, ⟨803333650, 0⟩, ⟨295042084, 0⟩⟩⟩]

theorem w150D7Samples0029Chunk01_first : w150D7Samples0029Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0029Chunk01_second : w150D7Samples0029Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0029Chunk01_third : w150D7Samples0029Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0029Chunk01_fourth : w150D7Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0029Chunk01_fifth : w150D7Samples0029Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0029 : List (SampleRow 7) :=
  w150D7Samples0029Chunk01

theorem w150D7Samples0029_first {row : SampleRow 7} (h : row ∈ w150D7Samples0029) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0029.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0029, List.all_append, Bool.and_self,
      w150D7Samples0029Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0029_second {row : SampleRow 7} (h : row ∈ w150D7Samples0029) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0029.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0029, List.all_append, Bool.and_self,
      w150D7Samples0029Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0029_third {row : SampleRow 7} (h : row ∈ w150D7Samples0029) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0029.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0029, List.all_append, Bool.and_self,
      w150D7Samples0029Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0029_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0029) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0029.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0029, List.all_append, Bool.and_self,
      w150D7Samples0029Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0029_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0029) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0029.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0029, List.all_append, Bool.and_self,
      w150D7Samples0029Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0030Chunk01 : List (SampleRow 7) := [
  ⟨⟨![12451, 12706, 12825, 13165, 13726, 14083, 14644], 26⟩, ⟨⟨0, 354077248⟩, ⟨0, 528000000⟩, ⟨0, 193384872⟩, ⟨790000316, 0⟩, ⟨272248496, 0⟩⟩⟩]

theorem w150D7Samples0030Chunk01_first : w150D7Samples0030Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0030Chunk01_second : w150D7Samples0030Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0030Chunk01_third : w150D7Samples0030Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0030Chunk01_fourth : w150D7Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0030Chunk01_fifth : w150D7Samples0030Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0030 : List (SampleRow 7) :=
  w150D7Samples0030Chunk01

theorem w150D7Samples0030_first {row : SampleRow 7} (h : row ∈ w150D7Samples0030) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0030.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0030, List.all_append, Bool.and_self,
      w150D7Samples0030Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0030_second {row : SampleRow 7} (h : row ∈ w150D7Samples0030) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0030.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0030, List.all_append, Bool.and_self,
      w150D7Samples0030Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0030_third {row : SampleRow 7} (h : row ∈ w150D7Samples0030) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0030.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0030, List.all_append, Bool.and_self,
      w150D7Samples0030Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0030_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0030) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0030.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0030, List.all_append, Bool.and_self,
      w150D7Samples0030Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0030_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0030) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0030.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0030, List.all_append, Bool.and_self,
      w150D7Samples0030Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
