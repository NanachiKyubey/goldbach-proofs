import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0044Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3998, 4060, 5438, 8104], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4584, 5952, 7068], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![7982, 8642, 11426, 15150], 12⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2642, 2706, 3650, 5402], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4548, 6444, 6612], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0044Chunk01_first : w150D4Samples0044Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0044Chunk01_second : w150D4Samples0044Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0044Chunk01_third : w150D4Samples0044Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0044Chunk01_fourth : w150D4Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0044Chunk01_fifth : w150D4Samples0044Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0044Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5328, 5928, 8568, 8976], 8⟩, ⟨⟨10269226, 0⟩, ⟨16000000, 0⟩, ⟨10269228, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3984, 4422, 6402, 6792], 6⟩, ⟨⟨13538458, 0⟩, ⟨16000000, 0⟩, ⟨13538458, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0044Chunk02_first : w150D4Samples0044Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0044Chunk02_second : w150D4Samples0044Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0044Chunk02_third : w150D4Samples0044Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0044Chunk02_fourth : w150D4Samples0044Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0044Chunk02_fifth : w150D4Samples0044Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0044 : List (SampleRow 4) :=
  w150D4Samples0044Chunk01 ++ w150D4Samples0044Chunk02

theorem w150D4Samples0044_first {row : SampleRow 4} (h : row ∈ w150D4Samples0044) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0044.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0044, List.all_append, Bool.and_self,
      w150D4Samples0044Chunk01_first, w150D4Samples0044Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0044_second {row : SampleRow 4} (h : row ∈ w150D4Samples0044) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0044.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0044, List.all_append, Bool.and_self,
      w150D4Samples0044Chunk01_second, w150D4Samples0044Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0044_third {row : SampleRow 4} (h : row ∈ w150D4Samples0044) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0044.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0044, List.all_append, Bool.and_self,
      w150D4Samples0044Chunk01_third, w150D4Samples0044Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0044_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0044) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0044.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0044, List.all_append, Bool.and_self,
      w150D4Samples0044Chunk01_fourth, w150D4Samples0044Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0044_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0044) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0044.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0044, List.all_append, Bool.and_self,
      w150D4Samples0044Chunk01_fifth, w150D4Samples0044Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0045Chunk01 : List (SampleRow 4) := [
  ⟨⟨![6660, 7084, 10636, 11620], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4144, 6172, 7288], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5336, 5496, 8970, 8998], 8⟩, ⟨⟨10999994, 0⟩, ⟨16000000, 0⟩, ⟨10999996, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5312, 5452, 8980, 9056], 8⟩, ⟨⟨14269226, 0⟩, ⟨16000000, 0⟩, ⟨14269226, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4072, 6712, 6820], 6⟩, ⟨⟨14269226, 0⟩, ⟨16000000, 0⟩, ⟨14269224, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0045Chunk01_first : w150D4Samples0045Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0045Chunk01_second : w150D4Samples0045Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0045Chunk01_third : w150D4Samples0045Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0045Chunk01_fourth : w150D4Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0045Chunk01_fifth : w150D4Samples0045Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0045Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2648, 2712, 4516, 4524], 4⟩, ⟨⟨17538458, 0⟩, ⟨16000000, 0⟩, ⟨17538456, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 5202, 5334, 7068], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨15999994, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0045Chunk02_first : w150D4Samples0045Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0045Chunk02_second : w150D4Samples0045Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0045Chunk02_third : w150D4Samples0045Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0045Chunk02_fourth : w150D4Samples0045Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0045Chunk02_fifth : w150D4Samples0045Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0045 : List (SampleRow 4) :=
  w150D4Samples0045Chunk01 ++ w150D4Samples0045Chunk02

theorem w150D4Samples0045_first {row : SampleRow 4} (h : row ∈ w150D4Samples0045) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0045.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0045, List.all_append, Bool.and_self,
      w150D4Samples0045Chunk01_first, w150D4Samples0045Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0045_second {row : SampleRow 4} (h : row ∈ w150D4Samples0045) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0045.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0045, List.all_append, Bool.and_self,
      w150D4Samples0045Chunk01_second, w150D4Samples0045Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0045_third {row : SampleRow 4} (h : row ∈ w150D4Samples0045) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0045.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0045, List.all_append, Bool.and_self,
      w150D4Samples0045Chunk01_third, w150D4Samples0045Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0045_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0045) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0045.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0045, List.all_append, Bool.and_self,
      w150D4Samples0045Chunk01_fourth, w150D4Samples0045Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0045_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0045) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0045.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0045, List.all_append, Bool.and_self,
      w150D4Samples0045Chunk01_fifth, w150D4Samples0045Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0046Chunk01 : List (SampleRow 4) := [
  ⟨⟨![6660, 8130, 8514, 12696], 10⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨19999994, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4728, 4752, 8124], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨15999994, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2676, 3588, 3636, 4500], 4⟩, ⟨⟨12576918, 0⟩, ⟨16000000, 0⟩, ⟨12576918, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2652, 3588, 3624, 4536], 4⟩, ⟨⟨3999996, 0⟩, ⟨0, 0⟩, ⟨3999994, 0⟩, ⟨7999994, 0⟩, ⟨3687180, 0⟩⟩⟩,
  ⟨⟨![3984, 5184, 5424, 7008], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨7999994, 0⟩, ⟨3687180, 0⟩⟩⟩]

theorem w150D4Samples0046Chunk01_first : w150D4Samples0046Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0046Chunk01_second : w150D4Samples0046Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0046Chunk01_third : w150D4Samples0046Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0046Chunk01_fourth : w150D4Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0046Chunk01_fifth : w150D4Samples0046Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0046Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2664, 3576, 3636, 4524], 4⟩, ⟨⟨13538458, 0⟩, ⟨16000000, 0⟩, ⟨13538456, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4008, 5148, 5448, 6996], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3984, 4854, 5424, 7338], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨11999994, 0⟩, ⟨3687180, 0⟩⟩⟩,
  ⟨⟨![4008, 4830, 5448, 7314], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0046Chunk02_first : w150D4Samples0046Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0046Chunk02_second : w150D4Samples0046Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0046Chunk02_third : w150D4Samples0046Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0046Chunk02_fourth : w150D4Samples0046Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0046Chunk02_fifth : w150D4Samples0046Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0046 : List (SampleRow 4) :=
  w150D4Samples0046Chunk01 ++ w150D4Samples0046Chunk02

theorem w150D4Samples0046_first {row : SampleRow 4} (h : row ∈ w150D4Samples0046) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0046.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0046, List.all_append, Bool.and_self,
      w150D4Samples0046Chunk01_first, w150D4Samples0046Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0046_second {row : SampleRow 4} (h : row ∈ w150D4Samples0046) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0046.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0046, List.all_append, Bool.and_self,
      w150D4Samples0046Chunk01_second, w150D4Samples0046Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0046_third {row : SampleRow 4} (h : row ∈ w150D4Samples0046) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0046.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0046, List.all_append, Bool.and_self,
      w150D4Samples0046Chunk01_third, w150D4Samples0046Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0046_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0046) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0046.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0046, List.all_append, Bool.and_self,
      w150D4Samples0046Chunk01_fourth, w150D4Samples0046Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0046_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0046) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0046.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0046, List.all_append, Bool.and_self,
      w150D4Samples0046Chunk01_fifth, w150D4Samples0046Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0047Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3996, 5208, 5892, 6504], 6⟩, ⟨⟨11846150, 0⟩, ⟨16000000, 0⟩, ⟨11846150, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5328, 6780, 7716, 8976], 8⟩, ⟨⟨12576918, 0⟩, ⟨16000000, 0⟩, ⟨12576918, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3984, 5046, 5778, 6792], 6⟩, ⟨⟨13538458, 0⟩, ⟨16000000, 0⟩, ⟨13538456, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5328, 6564, 7572, 9336], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 4788, 5544, 7272], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0047Chunk01_first : w150D4Samples0047Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0047Chunk01_second : w150D4Samples0047Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0047Chunk01_third : w150D4Samples0047Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0047Chunk01_fourth : w150D4Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0047Chunk01_fifth : w150D4Samples0047Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0047Chunk02 : List (SampleRow 4) := [
  ⟨⟨![5988, 7452, 9288, 9672], 9⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4656, 5550, 7146, 7848], 7⟩, ⟨⟨14884610, 0⟩, ⟨16000000, 0⟩, ⟨14884610, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2652, 3156, 4068, 4524], 4⟩, ⟨⟨15846150, 0⟩, ⟨16000000, 0⟩, ⟨15846148, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0047Chunk02_first : w150D4Samples0047Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0047Chunk02_second : w150D4Samples0047Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0047Chunk02_third : w150D4Samples0047Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0047Chunk02_fourth : w150D4Samples0047Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0047Chunk02_fifth : w150D4Samples0047Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0047 : List (SampleRow 4) :=
  w150D4Samples0047Chunk01 ++ w150D4Samples0047Chunk02

theorem w150D4Samples0047_first {row : SampleRow 4} (h : row ∈ w150D4Samples0047) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0047.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0047, List.all_append, Bool.and_self,
      w150D4Samples0047Chunk01_first, w150D4Samples0047Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0047_second {row : SampleRow 4} (h : row ∈ w150D4Samples0047) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0047.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0047, List.all_append, Bool.and_self,
      w150D4Samples0047Chunk01_second, w150D4Samples0047Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0047_third {row : SampleRow 4} (h : row ∈ w150D4Samples0047) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0047.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0047, List.all_append, Bool.and_self,
      w150D4Samples0047Chunk01_third, w150D4Samples0047Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0047_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0047) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0047.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0047, List.all_append, Bool.and_self,
      w150D4Samples0047Chunk01_fourth, w150D4Samples0047Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0047_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0047) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0047.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0047, List.all_append, Bool.and_self,
      w150D4Samples0047Chunk01_fifth, w150D4Samples0047Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
