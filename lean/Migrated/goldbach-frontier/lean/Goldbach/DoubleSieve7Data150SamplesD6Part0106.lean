import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0450Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2748, 3324, 3364, 3380, 4064, 4720], 6⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 78384706⟩, ⟨80222342, 0⟩, ⟨85846962, 0⟩⟩⟩]

theorem w150D6Samples0450Chunk01_first : w150D6Samples0450Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk01_second : w150D6Samples0450Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk01_third : w150D6Samples0450Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk01_fourth : w150D6Samples0450Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk01_fifth : w150D6Samples0450Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0450Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3684, 4440, 4464, 4496, 5416, 6300], 8⟩, ⟨⟨0, 174461630⟩, ⟨0, 240000000⟩, ⟨0, 74923168⟩, ⟨86666786, 0⟩, ⟨82385424, 0⟩⟩⟩]

theorem w150D6Samples0450Chunk02_first : w150D6Samples0450Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk02_second : w150D6Samples0450Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk02_third : w150D6Samples0450Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk02_fourth : w150D6Samples0450Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk02_fifth : w150D6Samples0450Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0450Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2740, 3332, 3368, 3376, 4064, 4720], 6⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 80692398⟩, ⟨70889010, 0⟩, ⟨88165338, 0⟩⟩⟩]

theorem w150D6Samples0450Chunk03_first : w150D6Samples0450Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk03_second : w150D6Samples0450Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk03_third : w150D6Samples0450Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk03_fourth : w150D6Samples0450Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0450Chunk03_fifth : w150D6Samples0450Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0450 : List (SampleRow 6) :=
  w150D6Samples0450Chunk01 ++ w150D6Samples0450Chunk02 ++ w150D6Samples0450Chunk03

theorem w150D6Samples0450_first {row : SampleRow 6} (h : row ∈ w150D6Samples0450) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0450.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0450, List.all_append, Bool.and_self,
      w150D6Samples0450Chunk01_first, w150D6Samples0450Chunk02_first, w150D6Samples0450Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0450_second {row : SampleRow 6} (h : row ∈ w150D6Samples0450) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0450.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0450, List.all_append, Bool.and_self,
      w150D6Samples0450Chunk01_second, w150D6Samples0450Chunk02_second, w150D6Samples0450Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0450_third {row : SampleRow 6} (h : row ∈ w150D6Samples0450) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0450.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0450, List.all_append, Bool.and_self,
      w150D6Samples0450Chunk01_third, w150D6Samples0450Chunk02_third, w150D6Samples0450Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0450_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0450) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0450.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0450, List.all_append, Bool.and_self,
      w150D6Samples0450Chunk01_fourth, w150D6Samples0450Chunk02_fourth, w150D6Samples0450Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0450_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0450) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0450.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0450, List.all_append, Bool.and_self,
      w150D6Samples0450Chunk01_fifth, w150D6Samples0450Chunk02_fifth, w150D6Samples0450Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0451Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4572, 5580, 5600, 5608, 6768, 7872], 10⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 77230860⟩, ⟨77333454, 0⟩, ⟨84703800, 0⟩⟩⟩]

theorem w150D6Samples0451Chunk01_first : w150D6Samples0451Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0451Chunk01_second : w150D6Samples0451Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0451Chunk01_third : w150D6Samples0451Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0451Chunk01_fourth : w150D6Samples0451Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0451Chunk01_fifth : w150D6Samples0451Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0451 : List (SampleRow 6) :=
  w150D6Samples0451Chunk01

theorem w150D6Samples0451_first {row : SampleRow 6} (h : row ∈ w150D6Samples0451) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0451.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0451, List.all_append, Bool.and_self,
      w150D6Samples0451Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0451_second {row : SampleRow 6} (h : row ∈ w150D6Samples0451) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0451.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0451, List.all_append, Bool.and_self,
      w150D6Samples0451Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0451_third {row : SampleRow 6} (h : row ∈ w150D6Samples0451) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0451.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0451, List.all_append, Bool.and_self,
      w150D6Samples0451Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0451_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0451) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0451.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0451, List.all_append, Bool.and_self,
      w150D6Samples0451Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0451_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0451) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0451.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0451, List.all_append, Bool.and_self,
      w150D6Samples0451Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0452Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5645, 5818, 6100, 7779, 8144, 9714], 12⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 94307782⟩, ⟨84444566, 0⟩, ⟨99920464, 0⟩⟩⟩]

theorem w150D6Samples0452Chunk01_first : w150D6Samples0452Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0452Chunk01_second : w150D6Samples0452Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0452Chunk01_third : w150D6Samples0452Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0452Chunk01_fourth : w150D6Samples0452Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0452Chunk01_fifth : w150D6Samples0452Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0452 : List (SampleRow 6) :=
  w150D6Samples0452Chunk01

theorem w150D6Samples0452_first {row : SampleRow 6} (h : row ∈ w150D6Samples0452) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0452.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0452, List.all_append, Bool.and_self,
      w150D6Samples0452Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0452_second {row : SampleRow 6} (h : row ∈ w150D6Samples0452) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0452.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0452, List.all_append, Bool.and_self,
      w150D6Samples0452Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0452_third {row : SampleRow 6} (h : row ∈ w150D6Samples0452) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0452.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0452, List.all_append, Bool.and_self,
      w150D6Samples0452Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0452_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0452) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0452.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0452, List.all_append, Bool.and_self,
      w150D6Samples0452Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0452_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0452) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0452.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0452, List.all_append, Bool.and_self,
      w150D6Samples0452Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0453Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5708, 5802, 5990, 7826, 8254, 9620], 12⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 97769320⟩, ⟨78000122, 0⟩, ⟨103382002, 0⟩⟩⟩]

theorem w150D6Samples0453Chunk01_first : w150D6Samples0453Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0453Chunk01_second : w150D6Samples0453Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0453Chunk01_third : w150D6Samples0453Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0453Chunk01_fourth : w150D6Samples0453Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0453Chunk01_fifth : w150D6Samples0453Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0453 : List (SampleRow 6) :=
  w150D6Samples0453Chunk01

theorem w150D6Samples0453_first {row : SampleRow 6} (h : row ∈ w150D6Samples0453) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0453.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0453, List.all_append, Bool.and_self,
      w150D6Samples0453Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0453_second {row : SampleRow 6} (h : row ∈ w150D6Samples0453) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0453.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0453, List.all_append, Bool.and_self,
      w150D6Samples0453Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0453_third {row : SampleRow 6} (h : row ∈ w150D6Samples0453) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0453.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0453, List.all_append, Bool.and_self,
      w150D6Samples0453Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0453_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0453) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0453.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0453, List.all_append, Bool.and_self,
      w150D6Samples0453Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0453_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0453) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0453.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0453, List.all_append, Bool.and_self,
      w150D6Samples0453Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
