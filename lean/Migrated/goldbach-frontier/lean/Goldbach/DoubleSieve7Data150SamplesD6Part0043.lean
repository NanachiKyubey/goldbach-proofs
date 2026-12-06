import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0181Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4934, 5036, 5291, 5546, 5818, 9375], 10⟩, ⟨⟨0, 83230868⟩, ⟨0, 192000000⟩, ⟨0, 4769326⟩, ⟨171333440, 0⟩, ⟨65010188, 0⟩⟩⟩]

theorem w150D6Samples0181Chunk01_first : w150D6Samples0181Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk01_second : w150D6Samples0181Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk01_third : w150D6Samples0181Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk01_fourth : w150D6Samples0181Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk01_fifth : w150D6Samples0181Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0181Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2974, 3076, 3127, 3416, 3484, 5523], 6⟩, ⟨⟨0, 82769328⟩, ⟨0, 192000000⟩, ⟨5384520, 0⟩, ⟨162000106, 0⟩, ⟨55485830, 0⟩⟩⟩]

theorem w150D6Samples0181Chunk02_first : w150D6Samples0181Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk02_second : w150D6Samples0181Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk02_third : w150D6Samples0181Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk02_fourth : w150D6Samples0181Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk02_fifth : w150D6Samples0181Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0181Chunk03 : List (SampleRow 6) := [
  ⟨⟨![5710, 5880, 5982, 6577, 7121, 11930], 12⟩, ⟨⟨0, 65307798⟩, ⟨0, 144000000⟩, ⟨0, 19025734⟩, ⟨204666776, 0⟩, ⟨80287108, 0⟩⟩⟩]

theorem w150D6Samples0181Chunk03_first : w150D6Samples0181Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk03_second : w150D6Samples0181Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk03_third : w150D6Samples0181Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk03_fourth : w150D6Samples0181Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0181Chunk03_fifth : w150D6Samples0181Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0181 : List (SampleRow 6) :=
  w150D6Samples0181Chunk01 ++ w150D6Samples0181Chunk02 ++ w150D6Samples0181Chunk03

theorem w150D6Samples0181_first {row : SampleRow 6} (h : row ∈ w150D6Samples0181) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0181.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0181, List.all_append, Bool.and_self,
      w150D6Samples0181Chunk01_first, w150D6Samples0181Chunk02_first, w150D6Samples0181Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0181_second {row : SampleRow 6} (h : row ∈ w150D6Samples0181) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0181.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0181, List.all_append, Bool.and_self,
      w150D6Samples0181Chunk01_second, w150D6Samples0181Chunk02_second, w150D6Samples0181Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0181_third {row : SampleRow 6} (h : row ∈ w150D6Samples0181) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0181.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0181, List.all_append, Bool.and_self,
      w150D6Samples0181Chunk01_third, w150D6Samples0181Chunk02_third, w150D6Samples0181Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0181_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0181) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0181.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0181, List.all_append, Bool.and_self,
      w150D6Samples0181Chunk01_fourth, w150D6Samples0181Chunk02_fourth, w150D6Samples0181Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0181_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0181) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0181.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0181, List.all_append, Bool.and_self,
      w150D6Samples0181Chunk01_fifth, w150D6Samples0181Chunk02_fifth, w150D6Samples0181Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0182Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5288, 5339, 5441, 6104, 6478, 10950], 11⟩, ⟨⟨0, 65769338⟩, ⟨0, 144000000⟩, ⟨0, 29179580⟩, ⟨214000110, 0⟩, ⟨89811466, 0⟩⟩⟩]

theorem w150D6Samples0182Chunk01_first : w150D6Samples0182Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0182Chunk01_second : w150D6Samples0182Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0182Chunk01_third : w150D6Samples0182Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0182Chunk01_fourth : w150D6Samples0182Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0182Chunk01_fifth : w150D6Samples0182Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0182Chunk02 : List (SampleRow 6) := [
  ⟨⟨![6707, 6826, 7013, 7557, 8373, 13924], 14⟩, ⟨⟨0, 64846258⟩, ⟨0, 144000000⟩, ⟨0, 8871888⟩, ⟨195333442, 0⟩, ⟨70762750, 0⟩⟩⟩]

theorem w150D6Samples0182Chunk02_first : w150D6Samples0182Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0182Chunk02_second : w150D6Samples0182Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0182Chunk02_third : w150D6Samples0182Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0182Chunk02_fourth : w150D6Samples0182Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0182Chunk02_fifth : w150D6Samples0182Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0182 : List (SampleRow 6) :=
  w150D6Samples0182Chunk01 ++ w150D6Samples0182Chunk02

theorem w150D6Samples0182_first {row : SampleRow 6} (h : row ∈ w150D6Samples0182) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0182.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0182, List.all_append, Bool.and_self,
      w150D6Samples0182Chunk01_first, w150D6Samples0182Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0182_second {row : SampleRow 6} (h : row ∈ w150D6Samples0182) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0182.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0182, List.all_append, Bool.and_self,
      w150D6Samples0182Chunk01_second, w150D6Samples0182Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0182_third {row : SampleRow 6} (h : row ∈ w150D6Samples0182) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0182.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0182, List.all_append, Bool.and_self,
      w150D6Samples0182Chunk01_third, w150D6Samples0182Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0182_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0182) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0182.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0182, List.all_append, Bool.and_self,
      w150D6Samples0182Chunk01_fourth, w150D6Samples0182Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0182_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0182) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0182.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0182, List.all_append, Bool.and_self,
      w150D6Samples0182Chunk01_fifth, w150D6Samples0182Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
