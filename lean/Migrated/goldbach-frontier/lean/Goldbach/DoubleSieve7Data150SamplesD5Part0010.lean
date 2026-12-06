import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0046Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5271, 6111, 6867, 8280, 13071], 11⟩, ⟨⟨3999970, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨18444486, 0⟩, ⟨17171778, 0⟩⟩⟩,
  ⟨⟨![3760, 4970, 5082, 5500, 9488], 8⟩, ⟨⟨7999970, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨24888930, 0⟩, ⟨26852118, 0⟩⟩⟩]

theorem w150D5Samples0046Chunk01_first : w150D5Samples0046Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0046Chunk01_second : w150D5Samples0046Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0046Chunk01_third : w150D5Samples0046Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0046Chunk01_fourth : w150D5Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0046Chunk01_fifth : w150D5Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0046 : List (SampleRow 5) :=
  w150D5Samples0046Chunk01

theorem w150D5Samples0046_first {row : SampleRow 5} (h : row ∈ w150D5Samples0046) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0046.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0046, List.all_append, Bool.and_self,
      w150D5Samples0046Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0046_second {row : SampleRow 5} (h : row ∈ w150D5Samples0046) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0046.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0046, List.all_append, Bool.and_self,
      w150D5Samples0046Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0046_third {row : SampleRow 5} (h : row ∈ w150D5Samples0046) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0046.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0046, List.all_append, Bool.and_self,
      w150D5Samples0046Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0046_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0046) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0046.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0046, List.all_append, Bool.and_self,
      w150D5Samples0046Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0046_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0046) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0046.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0046, List.all_append, Bool.and_self,
      w150D5Samples0046Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0047Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8277, 9009, 9945, 11910, 18459], 16⟩, ⟨⟨0, 2615414⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨7333376, 0⟩, ⟨8207250, 0⟩⟩⟩]

theorem w150D5Samples0047Chunk01_first : w150D5Samples0047Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0047Chunk01_second : w150D5Samples0047Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0047Chunk01_third : w150D5Samples0047Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0047Chunk01_fourth : w150D5Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0047Chunk01_fifth : w150D5Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0047 : List (SampleRow 5) :=
  w150D5Samples0047Chunk01

theorem w150D5Samples0047_first {row : SampleRow 5} (h : row ∈ w150D5Samples0047) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0047.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0047, List.all_append, Bool.and_self,
      w150D5Samples0047Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0047_second {row : SampleRow 5} (h : row ∈ w150D5Samples0047) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0047.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0047, List.all_append, Bool.and_self,
      w150D5Samples0047Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0047_third {row : SampleRow 5} (h : row ∈ w150D5Samples0047) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0047.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0047, List.all_append, Bool.and_self,
      w150D5Samples0047Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0047_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0047) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0047.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0047, List.all_append, Bool.and_self,
      w150D5Samples0047Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0047_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0047) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0047.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0047, List.all_append, Bool.and_self,
      w150D5Samples0047Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0048Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9053, 10037, 11503, 12960, 21247], 18⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨13777820, 0⟩, ⟨17887590, 0⟩⟩⟩,
  ⟨⟨![4292, 5588, 5776, 6108, 10636], 9⟩, ⟨⟨5384586, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨20222264, 0⟩, ⟨27567930, 0⟩⟩⟩]

theorem w150D5Samples0048Chunk01_first : w150D5Samples0048Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0048Chunk01_second : w150D5Samples0048Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0048Chunk01_third : w150D5Samples0048Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0048Chunk01_fourth : w150D5Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0048Chunk01_fifth : w150D5Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0048 : List (SampleRow 5) :=
  w150D5Samples0048Chunk01

theorem w150D5Samples0048_first {row : SampleRow 5} (h : row ∈ w150D5Samples0048) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0048.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0048, List.all_append, Bool.and_self,
      w150D5Samples0048Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0048_second {row : SampleRow 5} (h : row ∈ w150D5Samples0048) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0048.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0048, List.all_append, Bool.and_self,
      w150D5Samples0048Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0048_third {row : SampleRow 5} (h : row ∈ w150D5Samples0048) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0048.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0048, List.all_append, Bool.and_self,
      w150D5Samples0048Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0048_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0048) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0048.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0048, List.all_append, Bool.and_self,
      w150D5Samples0048Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0048_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0048) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0048.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0048, List.all_append, Bool.and_self,
      w150D5Samples0048Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0049Chunk01 : List (SampleRow 5) := [
  ⟨⟨![12560, 13532, 14018, 16110, 26580], 23⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨2666710, 0⟩, ⟨8923062, 0⟩⟩⟩]

theorem w150D5Samples0049Chunk01_first : w150D5Samples0049Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0049Chunk01_second : w150D5Samples0049Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0049Chunk01_third : w150D5Samples0049Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0049Chunk01_fourth : w150D5Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0049Chunk01_fifth : w150D5Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0049 : List (SampleRow 5) :=
  w150D5Samples0049Chunk01

theorem w150D5Samples0049_first {row : SampleRow 5} (h : row ∈ w150D5Samples0049) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0049.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0049, List.all_append, Bool.and_self,
      w150D5Samples0049Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0049_second {row : SampleRow 5} (h : row ∈ w150D5Samples0049) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0049.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0049, List.all_append, Bool.and_self,
      w150D5Samples0049Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0049_third {row : SampleRow 5} (h : row ∈ w150D5Samples0049) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0049.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0049, List.all_append, Bool.and_self,
      w150D5Samples0049Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0049_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0049) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0049.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0049, List.all_append, Bool.and_self,
      w150D5Samples0049Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0049_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0049) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0049.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0049, List.all_append, Bool.and_self,
      w150D5Samples0049Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0050Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6296, 7128, 7576, 8144, 14056], 12⟩, ⟨⟨0, 1230798⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨9111154, 0⟩, ⟨18603402, 0⟩⟩⟩,
  ⟨⟨![3904, 5040, 5056, 5424, 9376], 8⟩, ⟨⟨2769202, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨15555598, 0⟩, ⟨28283742, 0⟩⟩⟩,
  ⟨⟨![5684, 5864, 6176, 8432, 13444], 11⟩, ⟨⟨2615354, 0⟩, ⟨0, 0⟩, ⟨5384590, 0⟩, ⟨8666708, 0⟩, ⟨6775626, 0⟩⟩⟩]

theorem w150D5Samples0050Chunk01_first : w150D5Samples0050Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0050Chunk01_second : w150D5Samples0050Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0050Chunk01_third : w150D5Samples0050Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0050Chunk01_fourth : w150D5Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0050Chunk01_fifth : w150D5Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0050 : List (SampleRow 5) :=
  w150D5Samples0050Chunk01

theorem w150D5Samples0050_first {row : SampleRow 5} (h : row ∈ w150D5Samples0050) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0050.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0050, List.all_append, Bool.and_self,
      w150D5Samples0050Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0050_second {row : SampleRow 5} (h : row ∈ w150D5Samples0050) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0050.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0050, List.all_append, Bool.and_self,
      w150D5Samples0050Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0050_third {row : SampleRow 5} (h : row ∈ w150D5Samples0050) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0050.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0050, List.all_append, Bool.and_self,
      w150D5Samples0050Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0050_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0050) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0050.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0050, List.all_append, Bool.and_self,
      w150D5Samples0050Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0050_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0050) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0050.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0050, List.all_append, Bool.and_self,
      w150D5Samples0050Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0051Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2518, 2620, 2671, 3896, 6295], 5⟩, ⟨⟨0, 12000032⟩, ⟨0, 16000000⟩, ⟨0, 4769256⟩, ⟨24666708, 0⟩, ⟨9235882, 0⟩⟩⟩,
  ⟨⟨![4976, 5096, 5936, 7604, 12388], 10⟩, ⟨⟨6615354, 0⟩, ⟨0, 0⟩, ⟨6692282, 0⟩, ⟨15111152, 0⟩, ⟨16455966, 0⟩⟩⟩,
  ⟨⟨![3362, 3464, 4025, 5366, 8983], 7⟩, ⟨⟨0, 8000032⟩, ⟨0, 16000000⟩, ⟨0, 3461564⟩, ⟨31111152, 0⟩, ⟨18916222, 0⟩⟩⟩]

theorem w150D5Samples0051Chunk01_first : w150D5Samples0051Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0051Chunk01_second : w150D5Samples0051Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0051Chunk01_third : w150D5Samples0051Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0051Chunk01_fourth : w150D5Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0051Chunk01_fifth : w150D5Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0051Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2450, 2654, 2858, 3590, 6448], 5⟩, ⟨⟨10615354, 0⟩, ⟨0, 0⟩, ⟨7999974, 0⟩, ⟨21555596, 0⟩, ⟨26136306, 0⟩⟩⟩,
  ⟨⟨![3311, 3566, 3872, 5264, 9187], 7⟩, ⟨⟨0, 4000032⟩, ⟨0, 16000000⟩, ⟨0, 2153872⟩, ⟨37555596, 0⟩, ⟨28596562, 0⟩⟩⟩]

theorem w150D5Samples0051Chunk02_first : w150D5Samples0051Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0051Chunk02_second : w150D5Samples0051Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0051Chunk02_third : w150D5Samples0051Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0051Chunk02_fourth : w150D5Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0051Chunk02_fifth : w150D5Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0051 : List (SampleRow 5) :=
  w150D5Samples0051Chunk01 ++ w150D5Samples0051Chunk02

theorem w150D5Samples0051_first {row : SampleRow 5} (h : row ∈ w150D5Samples0051) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0051.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0051, List.all_append, Bool.and_self,
      w150D5Samples0051Chunk01_first, w150D5Samples0051Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0051_second {row : SampleRow 5} (h : row ∈ w150D5Samples0051) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0051.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0051, List.all_append, Bool.and_self,
      w150D5Samples0051Chunk01_second, w150D5Samples0051Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0051_third {row : SampleRow 5} (h : row ∈ w150D5Samples0051) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0051.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0051, List.all_append, Bool.and_self,
      w150D5Samples0051Chunk01_third, w150D5Samples0051Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0051_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0051) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0051.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0051, List.all_append, Bool.and_self,
      w150D5Samples0051Chunk01_fourth, w150D5Samples0051Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0051_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0051) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0051.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0051, List.all_append, Bool.and_self,
      w150D5Samples0051Chunk01_fifth, w150D5Samples0051Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
