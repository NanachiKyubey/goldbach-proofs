import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0023Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4464, 4500, 4536, 5328, 9972], 8⟩, ⟨⟨6769202, 0⟩, ⟨0, 0⟩, ⟨4923046, 0⟩, ⟨0, 5333312⟩, ⟨36408312, 0⟩⟩⟩,
  ⟨⟨![5800, 6184, 6952, 7992, 16272], 12⟩, ⟨⟨0, 14000032⟩, ⟨0, 48000000⟩, ⟨0, 15846180⟩, ⟨38666688, 0⟩, ⟨29837160, 0⟩⟩⟩,
  ⟨⟨![4304, 4604, 5204, 6012, 12276], 9⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 16461566⟩, ⟨48000022, 0⟩, ⟨34085236, 0⟩⟩⟩]

theorem w150D5Samples0023Chunk01_first : w150D5Samples0023Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0023Chunk01_second : w150D5Samples0023Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0023Chunk01_third : w150D5Samples0023Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0023Chunk01_fourth : w150D5Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0023Chunk01_fifth : w150D5Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0023 : List (SampleRow 5) :=
  w150D5Samples0023Chunk01

theorem w150D5Samples0023_first {row : SampleRow 5} (h : row ∈ w150D5Samples0023) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0023.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0023, List.all_append, Bool.and_self,
      w150D5Samples0023Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0023_second {row : SampleRow 5} (h : row ∈ w150D5Samples0023) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0023.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0023, List.all_append, Bool.and_self,
      w150D5Samples0023Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0023_third {row : SampleRow 5} (h : row ∈ w150D5Samples0023) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0023.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0023, List.all_append, Bool.and_self,
      w150D5Samples0023Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0023_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0023) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0023.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0023, List.all_append, Bool.and_self,
      w150D5Samples0023Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0023_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0023) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0023.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0023, List.all_append, Bool.and_self,
      w150D5Samples0023Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0024Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5520, 6144, 7296, 7992, 16248], 12⟩, ⟨⟨0, 16615416⟩, ⟨0, 48000000⟩, ⟨0, 18461564⟩, ⟨26666688, 0⟩, ⟨32027544, 0⟩⟩⟩,
  ⟨⟨![3684, 3708, 5256, 5328, 10824], 8⟩, ⟨⟨0, 19230800⟩, ⟨0, 48000000⟩, ⟨0, 21076948⟩, ⟨14666688, 0⟩, ⟨34217928, 0⟩⟩⟩,
  ⟨⟨![3780, 3978, 4374, 5328, 11340], 8⟩, ⟨⟨0, 19076956⟩, ⟨0, 48000000⟩, ⟨0, 16461566⟩, ⟨48000022, 0⟩, ⟨34085236, 0⟩⟩⟩]

theorem w150D5Samples0024Chunk01_first : w150D5Samples0024Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0024Chunk01_second : w150D5Samples0024Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0024Chunk01_third : w150D5Samples0024Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0024Chunk01_fourth : w150D5Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0024Chunk01_fifth : w150D5Samples0024Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0024 : List (SampleRow 5) :=
  w150D5Samples0024Chunk01

theorem w150D5Samples0024_first {row : SampleRow 5} (h : row ∈ w150D5Samples0024) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0024.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0024, List.all_append, Bool.and_self,
      w150D5Samples0024Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0024_second {row : SampleRow 5} (h : row ∈ w150D5Samples0024) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0024.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0024, List.all_append, Bool.and_self,
      w150D5Samples0024Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0024_third {row : SampleRow 5} (h : row ∈ w150D5Samples0024) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0024.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0024, List.all_append, Bool.and_self,
      w150D5Samples0024Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0024_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0024) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0024.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0024, List.all_append, Bool.and_self,
      w150D5Samples0024Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0024_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0024) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0024.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0024, List.all_append, Bool.and_self,
      w150D5Samples0024Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0025Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6304, 6440, 6508, 6744, 10004], 10⟩, ⟨⟨0, 4615414⟩, ⟨0, 0⟩, ⟨307662, 0⟩, ⟨36, 0⟩, ⟨9230746, 0⟩⟩⟩,
  ⟨⟨![9526, 10002, 10240, 10792, 17040], 16⟩, ⟨⟨0, 4615414⟩, ⟨0, 0⟩, ⟨307662, 0⟩, ⟨36, 0⟩, ⟨9230746, 0⟩⟩⟩]

theorem w150D5Samples0025Chunk01_first : w150D5Samples0025Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0025Chunk01_second : w150D5Samples0025Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0025Chunk01_third : w150D5Samples0025Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0025Chunk01_fourth : w150D5Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0025Chunk01_fifth : w150D5Samples0025Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0025 : List (SampleRow 5) :=
  w150D5Samples0025Chunk01

theorem w150D5Samples0025_first {row : SampleRow 5} (h : row ∈ w150D5Samples0025) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0025.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0025, List.all_append, Bool.and_self,
      w150D5Samples0025Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0025_second {row : SampleRow 5} (h : row ∈ w150D5Samples0025) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0025.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0025, List.all_append, Bool.and_self,
      w150D5Samples0025Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0025_third {row : SampleRow 5} (h : row ∈ w150D5Samples0025) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0025.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0025, List.all_append, Bool.and_self,
      w150D5Samples0025Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0025_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0025) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0025.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0025, List.all_append, Bool.and_self,
      w150D5Samples0025Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0025_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0025) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0025.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0025, List.all_append, Bool.and_self,
      w150D5Samples0025Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0026Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7842, 8542, 8892, 9440, 15684], 14⟩, ⟨⟨0, 3153878⟩, ⟨0, 0⟩, ⟨1769200, 0⟩, ⟨36, 0⟩, ⟨9230748, 0⟩⟩⟩,
  ⟨⟨![6140, 6684, 6956, 7424, 12396], 11⟩, ⟨⟨0, 3153878⟩, ⟨0, 0⟩, ⟨538432, 0⟩, ⟨2666702, 0⟩, ⟨15846130, 0⟩⟩⟩,
  ⟨⟨![3748, 5030, 5130, 5392, 9500], 8⟩, ⟨⟨7999970, 0⟩, ⟨0, 0⟩, ⟨7999968, 0⟩, ⟨26666702, 0⟩, ⟨26046978, 0⟩⟩⟩]

theorem w150D5Samples0026Chunk01_first : w150D5Samples0026Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0026Chunk01_second : w150D5Samples0026Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0026Chunk01_third : w150D5Samples0026Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0026Chunk01_fourth : w150D5Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0026Chunk01_fifth : w150D5Samples0026Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0026 : List (SampleRow 5) :=
  w150D5Samples0026Chunk01

theorem w150D5Samples0026_first {row : SampleRow 5} (h : row ∈ w150D5Samples0026) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0026.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0026, List.all_append, Bool.and_self,
      w150D5Samples0026Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0026_second {row : SampleRow 5} (h : row ∈ w150D5Samples0026) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0026.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0026, List.all_append, Bool.and_self,
      w150D5Samples0026Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0026_third {row : SampleRow 5} (h : row ∈ w150D5Samples0026) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0026.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0026, List.all_append, Bool.and_self,
      w150D5Samples0026Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0026_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0026) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0026.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0026, List.all_append, Bool.and_self,
      w150D5Samples0026Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0026_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0026) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0026.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0026, List.all_append, Bool.and_self,
      w150D5Samples0026Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0027Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6194, 6998, 7720, 8088, 14200], 12⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨3230738, 0⟩, ⟨14666702, 0⟩, ⟨20946554, 0⟩⟩⟩,
  ⟨⟨![5732, 7460, 7720, 8088, 14200], 12⟩, ⟨⟨5384586, 0⟩, ⟨0, 0⟩, ⟨5384584, 0⟩, ⟨14666702, 0⟩, ⟨28331594, 0⟩⟩⟩]

theorem w150D5Samples0027Chunk01_first : w150D5Samples0027Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0027Chunk01_second : w150D5Samples0027Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0027Chunk01_third : w150D5Samples0027Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0027Chunk01_fourth : w150D5Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0027Chunk01_fifth : w150D5Samples0027Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0027 : List (SampleRow 5) :=
  w150D5Samples0027Chunk01

theorem w150D5Samples0027_first {row : SampleRow 5} (h : row ∈ w150D5Samples0027) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0027.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0027, List.all_append, Bool.and_self,
      w150D5Samples0027Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0027_second {row : SampleRow 5} (h : row ∈ w150D5Samples0027) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0027.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0027, List.all_append, Bool.and_self,
      w150D5Samples0027Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0027_third {row : SampleRow 5} (h : row ∈ w150D5Samples0027) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0027.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0027, List.all_append, Bool.and_self,
      w150D5Samples0027Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0027_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0027) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0027.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0027, List.all_append, Bool.and_self,
      w150D5Samples0027Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0027_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0027) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0027.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0027, List.all_append, Bool.and_self,
      w150D5Samples0027Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0028Chunk01 : List (SampleRow 5) := [
  ⟨⟨![11026, 11926, 12376, 13488, 23184], 20⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨0, 1538492⟩, ⟨2666702, 0⟩, ⟨15846130, 0⟩⟩⟩]

theorem w150D5Samples0028Chunk01_first : w150D5Samples0028Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0028Chunk01_second : w150D5Samples0028Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0028Chunk01_third : w150D5Samples0028Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0028Chunk01_fourth : w150D5Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0028Chunk01_fifth : w150D5Samples0028Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0028 : List (SampleRow 5) :=
  w150D5Samples0028Chunk01

theorem w150D5Samples0028_first {row : SampleRow 5} (h : row ∈ w150D5Samples0028) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0028.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0028, List.all_append, Bool.and_self,
      w150D5Samples0028Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0028_second {row : SampleRow 5} (h : row ∈ w150D5Samples0028) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0028.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0028, List.all_append, Bool.and_self,
      w150D5Samples0028Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0028_third {row : SampleRow 5} (h : row ∈ w150D5Samples0028) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0028.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0028, List.all_append, Bool.and_self,
      w150D5Samples0028Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0028_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0028) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0028.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0028, List.all_append, Bool.and_self,
      w150D5Samples0028Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0028_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0028) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0028.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0028, List.all_append, Bool.and_self,
      w150D5Samples0028Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
