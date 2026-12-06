import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0189Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5863, 6016, 6118, 6424, 6475, 12304], 12⟩, ⟨⟨0, 78153956⟩, ⟨0, 192000000⟩, ⟨0, 58769326⟩, ⟨241333442, 0⟩, ⟨117348644, 0⟩⟩⟩]

theorem w150D6Samples0189Chunk01_first : w150D6Samples0189Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk01_second : w150D6Samples0189Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk01_third : w150D6Samples0189Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk01_fourth : w150D6Samples0189Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk01_fifth : w150D6Samples0189Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0189Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5407, 5458, 5560, 5934, 5985, 11256], 11⟩, ⟨⟨0, 77692416⟩, ⟨0, 192000000⟩, ⟨0, 48615480⟩, ⟨232000108, 0⟩, ⟨107824286, 0⟩⟩⟩]

theorem w150D6Samples0189Chunk02_first : w150D6Samples0189Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk02_second : w150D6Samples0189Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk02_third : w150D6Samples0189Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk02_fourth : w150D6Samples0189Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk02_fifth : w150D6Samples0189Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0189Chunk03 : List (SampleRow 6) := [
  ⟨⟨![6404, 6506, 6659, 6914, 6965, 13352], 13⟩, ⟨⟨0, 78615496⟩, ⟨0, 192000000⟩, ⟨0, 68923172⟩, ⟨250666776, 0⟩, ⟨126873002, 0⟩⟩⟩]

theorem w150D6Samples0189Chunk03_first : w150D6Samples0189Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk03_second : w150D6Samples0189Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk03_third : w150D6Samples0189Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk03_fourth : w150D6Samples0189Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0189Chunk03_fifth : w150D6Samples0189Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0189 : List (SampleRow 6) :=
  w150D6Samples0189Chunk01 ++ w150D6Samples0189Chunk02 ++ w150D6Samples0189Chunk03

theorem w150D6Samples0189_first {row : SampleRow 6} (h : row ∈ w150D6Samples0189) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0189.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0189, List.all_append, Bool.and_self,
      w150D6Samples0189Chunk01_first, w150D6Samples0189Chunk02_first, w150D6Samples0189Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0189_second {row : SampleRow 6} (h : row ∈ w150D6Samples0189) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0189.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0189, List.all_append, Bool.and_self,
      w150D6Samples0189Chunk01_second, w150D6Samples0189Chunk02_second, w150D6Samples0189Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0189_third {row : SampleRow 6} (h : row ∈ w150D6Samples0189) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0189.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0189, List.all_append, Bool.and_self,
      w150D6Samples0189Chunk01_third, w150D6Samples0189Chunk02_third, w150D6Samples0189Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0189_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0189) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0189.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0189, List.all_append, Bool.and_self,
      w150D6Samples0189Chunk01_fourth, w150D6Samples0189Chunk02_fourth, w150D6Samples0189Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0189_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0189) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0189.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0189, List.all_append, Bool.and_self,
      w150D6Samples0189Chunk01_fifth, w150D6Samples0189Chunk02_fifth, w150D6Samples0189Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0190Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9041, 9143, 9194, 9449, 9500, 18473], 18⟩, ⟨⟨0, 79077036⟩, ⟨0, 192000000⟩, ⟨0, 79077018⟩, ⟨260000110, 0⟩, ⟨136397360, 0⟩⟩⟩]

theorem w150D6Samples0190Chunk01_first : w150D6Samples0190Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk01_second : w150D6Samples0190Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk01_third : w150D6Samples0190Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk01_fourth : w150D6Samples0190Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk01_fifth : w150D6Samples0190Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0190Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3243, 3481, 3583, 3634, 4025, 7234], 7⟩, ⟨⟨0, 57923186⟩, ⟨0, 144000000⟩, ⟨0, 22256504⟩, ⟨228000108, 0⟩, ⟨85003774, 0⟩⟩⟩]

theorem w150D6Samples0190Chunk02_first : w150D6Samples0190Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk02_second : w150D6Samples0190Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk02_third : w150D6Samples0190Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk02_fourth : w150D6Samples0190Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk02_fifth : w150D6Samples0190Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0190Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4815, 4934, 5036, 5291, 5546, 10378], 10⟩, ⟨⟨0, 58384726⟩, ⟨0, 144000000⟩, ⟨0, 32410350⟩, ⟨237333442, 0⟩, ⟨94528132, 0⟩⟩⟩]

theorem w150D6Samples0190Chunk03_first : w150D6Samples0190Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk03_second : w150D6Samples0190Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk03_third : w150D6Samples0190Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk03_fourth : w150D6Samples0190Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0190Chunk03_fifth : w150D6Samples0190Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0190 : List (SampleRow 6) :=
  w150D6Samples0190Chunk01 ++ w150D6Samples0190Chunk02 ++ w150D6Samples0190Chunk03

theorem w150D6Samples0190_first {row : SampleRow 6} (h : row ∈ w150D6Samples0190) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0190.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0190, List.all_append, Bool.and_self,
      w150D6Samples0190Chunk01_first, w150D6Samples0190Chunk02_first, w150D6Samples0190Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0190_second {row : SampleRow 6} (h : row ∈ w150D6Samples0190) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0190.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0190, List.all_append, Bool.and_self,
      w150D6Samples0190Chunk01_second, w150D6Samples0190Chunk02_second, w150D6Samples0190Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0190_third {row : SampleRow 6} (h : row ∈ w150D6Samples0190) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0190.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0190, List.all_append, Bool.and_self,
      w150D6Samples0190Chunk01_third, w150D6Samples0190Chunk02_third, w150D6Samples0190Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0190_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0190) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0190.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0190, List.all_append, Bool.and_self,
      w150D6Samples0190Chunk01_fourth, w150D6Samples0190Chunk02_fourth, w150D6Samples0190Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0190_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0190) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0190.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0190, List.all_append, Bool.and_self,
      w150D6Samples0190Chunk01_fifth, w150D6Samples0190Chunk02_fifth, w150D6Samples0190Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
