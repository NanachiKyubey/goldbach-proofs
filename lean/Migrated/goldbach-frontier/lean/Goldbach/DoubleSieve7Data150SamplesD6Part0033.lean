import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0156Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4659, 4857, 5478, 5874, 6072, 9060], 10⟩, ⟨⟨0, 99384712⟩, ⟨0, 192000000⟩, ⟨0, 28769324⟩, ⟨152666778, 0⟩, ⟨84149930, 0⟩⟩⟩]

theorem w150D6Samples0156Chunk01_first : w150D6Samples0156Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0156Chunk01_second : w150D6Samples0156Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0156Chunk01_third : w150D6Samples0156Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0156Chunk01_fourth : w150D6Samples0156Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0156Chunk01_fifth : w150D6Samples0156Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0156 : List (SampleRow 6) :=
  w150D6Samples0156Chunk01

theorem w150D6Samples0156_first {row : SampleRow 6} (h : row ∈ w150D6Samples0156) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0156.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0156, List.all_append, Bool.and_self,
      w150D6Samples0156Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0156_second {row : SampleRow 6} (h : row ∈ w150D6Samples0156) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0156.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0156, List.all_append, Bool.and_self,
      w150D6Samples0156Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0156_third {row : SampleRow 6} (h : row ∈ w150D6Samples0156) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0156.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0156, List.all_append, Bool.and_self,
      w150D6Samples0156Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0156_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0156) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0156.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0156, List.all_append, Bool.and_self,
      w150D6Samples0156Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0156_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0156) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0156.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0156, List.all_append, Bool.and_self,
      w150D6Samples0156Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0157Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5658, 5934, 6444, 6996, 7320, 10848], 12⟩, ⟨⟨0, 98923172⟩, ⟨0, 192000000⟩, ⟨0, 18615478⟩, ⟨143333444, 0⟩, ⟨74625572, 0⟩⟩⟩]

theorem w150D6Samples0157Chunk01_first : w150D6Samples0157Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0157Chunk01_second : w150D6Samples0157Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0157Chunk01_third : w150D6Samples0157Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0157Chunk01_fourth : w150D6Samples0157Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0157Chunk01_fifth : w150D6Samples0157Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0157 : List (SampleRow 6) :=
  w150D6Samples0157Chunk01

theorem w150D6Samples0157_first {row : SampleRow 6} (h : row ∈ w150D6Samples0157) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0157.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0157, List.all_append, Bool.and_self,
      w150D6Samples0157Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0157_second {row : SampleRow 6} (h : row ∈ w150D6Samples0157) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0157.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0157, List.all_append, Bool.and_self,
      w150D6Samples0157Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0157_third {row : SampleRow 6} (h : row ∈ w150D6Samples0157) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0157.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0157, List.all_append, Bool.and_self,
      w150D6Samples0157Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0157_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0157) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0157.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0157, List.all_append, Bool.and_self,
      w150D6Samples0157Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0157_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0157) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0157.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0157, List.all_append, Bool.and_self,
      w150D6Samples0157Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0158Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5724, 6084, 6336, 7092, 7128, 10836], 12⟩, ⟨⟨0, 98461632⟩, ⟨0, 192000000⟩, ⟨0, 8461632⟩, ⟨134000110, 0⟩, ⟨65101214, 0⟩⟩⟩]

theorem w150D6Samples0158Chunk01_first : w150D6Samples0158Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0158Chunk01_second : w150D6Samples0158Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0158Chunk01_third : w150D6Samples0158Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0158Chunk01_fourth : w150D6Samples0158Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0158Chunk01_fifth : w150D6Samples0158Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0158 : List (SampleRow 6) :=
  w150D6Samples0158Chunk01

theorem w150D6Samples0158_first {row : SampleRow 6} (h : row ∈ w150D6Samples0158) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0158.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0158, List.all_append, Bool.and_self,
      w150D6Samples0158Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0158_second {row : SampleRow 6} (h : row ∈ w150D6Samples0158) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0158.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0158, List.all_append, Bool.and_self,
      w150D6Samples0158Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0158_third {row : SampleRow 6} (h : row ∈ w150D6Samples0158) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0158.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0158, List.all_append, Bool.and_self,
      w150D6Samples0158Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0158_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0158) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0158.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0158, List.all_append, Bool.and_self,
      w150D6Samples0158Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0158_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0158) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0158.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0158, List.all_append, Bool.and_self,
      w150D6Samples0158Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0159Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4857, 5307, 5580, 5604, 5628, 9024], 10⟩, ⟨⟨0, 98000092⟩, ⟨0, 192000000⟩, ⟨1692214, 0⟩, ⟨124666776, 0⟩, ⟨55576856, 0⟩⟩⟩]

theorem w150D6Samples0159Chunk01_first : w150D6Samples0159Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0159Chunk01_second : w150D6Samples0159Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0159Chunk01_third : w150D6Samples0159Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0159Chunk01_fourth : w150D6Samples0159Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0159Chunk01_fifth : w150D6Samples0159Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0159Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4688, 5068, 5260, 5644, 6280, 9060], 10⟩, ⟨⟨0, 99384712⟩, ⟨0, 192000000⟩, ⟨0, 28769324⟩, ⟨152666778, 0⟩, ⟨84149930, 0⟩⟩⟩]

theorem w150D6Samples0159Chunk02_first : w150D6Samples0159Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0159Chunk02_second : w150D6Samples0159Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0159Chunk02_third : w150D6Samples0159Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0159Chunk02_fourth : w150D6Samples0159Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0159Chunk02_fifth : w150D6Samples0159Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0159 : List (SampleRow 6) :=
  w150D6Samples0159Chunk01 ++ w150D6Samples0159Chunk02

theorem w150D6Samples0159_first {row : SampleRow 6} (h : row ∈ w150D6Samples0159) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0159.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0159, List.all_append, Bool.and_self,
      w150D6Samples0159Chunk01_first, w150D6Samples0159Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0159_second {row : SampleRow 6} (h : row ∈ w150D6Samples0159) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0159.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0159, List.all_append, Bool.and_self,
      w150D6Samples0159Chunk01_second, w150D6Samples0159Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0159_third {row : SampleRow 6} (h : row ∈ w150D6Samples0159) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0159.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0159, List.all_append, Bool.and_self,
      w150D6Samples0159Chunk01_third, w150D6Samples0159Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0159_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0159) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0159.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0159, List.all_append, Bool.and_self,
      w150D6Samples0159Chunk01_fourth, w150D6Samples0159Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0159_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0159) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0159.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0159, List.all_append, Bool.and_self,
      w150D6Samples0159Chunk01_fifth, w150D6Samples0159Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0160Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5700, 6018, 6336, 6876, 7422, 10848], 12⟩, ⟨⟨0, 98923172⟩, ⟨0, 192000000⟩, ⟨0, 18615478⟩, ⟨143333444, 0⟩, ⟨74625572, 0⟩⟩⟩]

theorem w150D6Samples0160Chunk01_first : w150D6Samples0160Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0160Chunk01_second : w150D6Samples0160Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0160Chunk01_third : w150D6Samples0160Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0160Chunk01_fourth : w150D6Samples0160Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0160Chunk01_fifth : w150D6Samples0160Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0160 : List (SampleRow 6) :=
  w150D6Samples0160Chunk01

theorem w150D6Samples0160_first {row : SampleRow 6} (h : row ∈ w150D6Samples0160) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0160.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0160, List.all_append, Bool.and_self,
      w150D6Samples0160Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0160_second {row : SampleRow 6} (h : row ∈ w150D6Samples0160) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0160.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0160, List.all_append, Bool.and_self,
      w150D6Samples0160Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0160_third {row : SampleRow 6} (h : row ∈ w150D6Samples0160) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0160.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0160, List.all_append, Bool.and_self,
      w150D6Samples0160Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0160_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0160) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0160.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0160, List.all_append, Bool.and_self,
      w150D6Samples0160Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0160_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0160) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0160.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0160, List.all_append, Bool.and_self,
      w150D6Samples0160Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
