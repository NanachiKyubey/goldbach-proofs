import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0513Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4580, 4620, 6560, 6620, 6740, 6880], 10⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 96692398⟩, ⟨319777858, 0⟩, ⟨418148880, 0⟩⟩⟩]

theorem w150D6Samples0513Chunk01_first : w150D6Samples0513Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0513Chunk01_second : w150D6Samples0513Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0513Chunk01_third : w150D6Samples0513Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0513Chunk01_fourth : w150D6Samples0513Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0513Chunk01_fifth : w150D6Samples0513Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0513Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4592, 4692, 6584, 6616, 6740, 6776], 10⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 236923166⟩, ⟨309555634, 0⟩, ⟨421391402, 0⟩⟩⟩]

theorem w150D6Samples0513Chunk02_first : w150D6Samples0513Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0513Chunk02_second : w150D6Samples0513Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0513Chunk02_third : w150D6Samples0513Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0513Chunk02_fourth : w150D6Samples0513Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0513Chunk02_fifth : w150D6Samples0513Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0513 : List (SampleRow 6) :=
  w150D6Samples0513Chunk01 ++ w150D6Samples0513Chunk02

theorem w150D6Samples0513_first {row : SampleRow 6} (h : row ∈ w150D6Samples0513) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0513.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0513, List.all_append, Bool.and_self,
      w150D6Samples0513Chunk01_first, w150D6Samples0513Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0513_second {row : SampleRow 6} (h : row ∈ w150D6Samples0513) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0513.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0513, List.all_append, Bool.and_self,
      w150D6Samples0513Chunk01_second, w150D6Samples0513Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0513_third {row : SampleRow 6} (h : row ∈ w150D6Samples0513) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0513.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0513, List.all_append, Bool.and_self,
      w150D6Samples0513Chunk01_third, w150D6Samples0513Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0513_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0513) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0513.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0513, List.all_append, Bool.and_self,
      w150D6Samples0513Chunk01_fourth, w150D6Samples0513Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0513_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0513) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0513.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0513, List.all_append, Bool.and_self,
      w150D6Samples0513Chunk01_fifth, w150D6Samples0513Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0514Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7380, 7460, 10508, 10612, 10776, 10864], 16⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 93538550⟩, ⟨170888968, 0⟩, ⟨263643752, 0⟩⟩⟩]

theorem w150D6Samples0514Chunk01_first : w150D6Samples0514Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0514Chunk01_second : w150D6Samples0514Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0514Chunk01_third : w150D6Samples0514Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0514Chunk01_fourth : w150D6Samples0514Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0514Chunk01_fifth : w150D6Samples0514Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0514 : List (SampleRow 6) :=
  w150D6Samples0514Chunk01

theorem w150D6Samples0514_first {row : SampleRow 6} (h : row ∈ w150D6Samples0514) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0514.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0514, List.all_append, Bool.and_self,
      w150D6Samples0514Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0514_second {row : SampleRow 6} (h : row ∈ w150D6Samples0514) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0514.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0514, List.all_append, Bool.and_self,
      w150D6Samples0514Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0514_third {row : SampleRow 6} (h : row ∈ w150D6Samples0514) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0514.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0514, List.all_append, Bool.and_self,
      w150D6Samples0514Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0514_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0514) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0514.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0514, List.all_append, Bool.and_self,
      w150D6Samples0514Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0514_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0514) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0514.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0514, List.all_append, Bool.and_self,
      w150D6Samples0514Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0515Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8786, 8822, 12448, 12656, 12808, 12880], 19⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 89769318⟩, ⟨41333412, 0⟩, ⟨107152940, 0⟩⟩⟩]

theorem w150D6Samples0515Chunk01_first : w150D6Samples0515Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0515Chunk01_second : w150D6Samples0515Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0515Chunk01_third : w150D6Samples0515Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0515Chunk01_fourth : w150D6Samples0515Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0515Chunk01_fifth : w150D6Samples0515Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0515 : List (SampleRow 6) :=
  w150D6Samples0515Chunk01

theorem w150D6Samples0515_first {row : SampleRow 6} (h : row ∈ w150D6Samples0515) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0515.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0515, List.all_append, Bool.and_self,
      w150D6Samples0515Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0515_second {row : SampleRow 6} (h : row ∈ w150D6Samples0515) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0515.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0515, List.all_append, Bool.and_self,
      w150D6Samples0515Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0515_third {row : SampleRow 6} (h : row ∈ w150D6Samples0515) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0515.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0515, List.all_append, Bool.and_self,
      w150D6Samples0515Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0515_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0515) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0515.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0515, List.all_append, Bool.and_self,
      w150D6Samples0515Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0515_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0515) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0515.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0515, List.all_append, Bool.and_self,
      w150D6Samples0515Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0516Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5994, 6018, 8556, 8604, 8756, 8872], 13⟩, ⟨⟨0, 192769312⟩, ⟨0, 240000000⟩, ⟨0, 97307782⟩, ⟨300444524, 0⟩, ⟨420134564, 0⟩⟩⟩]

theorem w150D6Samples0516Chunk01_first : w150D6Samples0516Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0516Chunk01_second : w150D6Samples0516Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0516Chunk01_third : w150D6Samples0516Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0516Chunk01_fourth : w150D6Samples0516Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0516Chunk01_fifth : w150D6Samples0516Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0516 : List (SampleRow 6) :=
  w150D6Samples0516Chunk01

theorem w150D6Samples0516_first {row : SampleRow 6} (h : row ∈ w150D6Samples0516) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0516.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0516, List.all_append, Bool.and_self,
      w150D6Samples0516Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0516_second {row : SampleRow 6} (h : row ∈ w150D6Samples0516) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0516.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0516, List.all_append, Bool.and_self,
      w150D6Samples0516Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0516_third {row : SampleRow 6} (h : row ∈ w150D6Samples0516) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0516.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0516, List.all_append, Bool.and_self,
      w150D6Samples0516Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0516_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0516) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0516.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0516, List.all_append, Bool.and_self,
      w150D6Samples0516Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0516_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0516) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0516.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0516, List.all_append, Bool.and_self,
      w150D6Samples0516Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0517Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8268, 8604, 9156, 11940, 12132, 14700], 18⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102461638⟩, ⟨214000058, 0⟩, ⟨257947800, 0⟩⟩⟩]

theorem w150D6Samples0517Chunk01_first : w150D6Samples0517Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0517Chunk01_second : w150D6Samples0517Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0517Chunk01_third : w150D6Samples0517Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0517Chunk01_fourth : w150D6Samples0517Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0517Chunk01_fifth : w150D6Samples0517Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0517 : List (SampleRow 6) :=
  w150D6Samples0517Chunk01

theorem w150D6Samples0517_first {row : SampleRow 6} (h : row ∈ w150D6Samples0517) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0517.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0517, List.all_append, Bool.and_self,
      w150D6Samples0517Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0517_second {row : SampleRow 6} (h : row ∈ w150D6Samples0517) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0517.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0517, List.all_append, Bool.and_self,
      w150D6Samples0517Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0517_third {row : SampleRow 6} (h : row ∈ w150D6Samples0517) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0517.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0517, List.all_append, Bool.and_self,
      w150D6Samples0517Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0517_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0517) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0517.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0517, List.all_append, Bool.and_self,
      w150D6Samples0517Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0517_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0517) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0517.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0517, List.all_append, Bool.and_self,
      w150D6Samples0517Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
