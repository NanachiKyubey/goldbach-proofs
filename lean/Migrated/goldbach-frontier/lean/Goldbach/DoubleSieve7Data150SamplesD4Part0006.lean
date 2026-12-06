import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0018Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4716, 5328, 6744, 12012], 8⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨8000000, 0⟩, ⟨9050640, 0⟩⟩⟩,
  ⟨⟨![4482, 5988, 7542, 14388], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3330, 4656, 5640, 11574], 7⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1836, 2652, 3156, 6756], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2628, 2676, 3636, 5460], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩]

theorem w150D4Samples0018Chunk01_first : w150D4Samples0018Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0018Chunk01_second : w150D4Samples0018Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0018Chunk01_third : w150D4Samples0018Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0018Chunk01_fourth : w150D4Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0018Chunk01_fifth : w150D4Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0018Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3336, 4008, 5448, 8808], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩,
  ⟨⟨![3360, 3984, 5424, 8832], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨12737820, 0⟩⟩⟩,
  ⟨⟨![1836, 2652, 3612, 6300], 4⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨3687178, 0⟩⟩⟩,
  ⟨⟨![3780, 3996, 5904, 7920], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D4Samples0018Chunk02_first : w150D4Samples0018Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0018Chunk02_second : w150D4Samples0018Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0018Chunk02_third : w150D4Samples0018Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0018Chunk02_fourth : w150D4Samples0018Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0018Chunk02_fifth : w150D4Samples0018Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0018 : List (SampleRow 4) :=
  w150D4Samples0018Chunk01 ++ w150D4Samples0018Chunk02

theorem w150D4Samples0018_first {row : SampleRow 4} (h : row ∈ w150D4Samples0018) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0018.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0018, List.all_append, Bool.and_self,
      w150D4Samples0018Chunk01_first, w150D4Samples0018Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0018_second {row : SampleRow 4} (h : row ∈ w150D4Samples0018) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0018.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0018, List.all_append, Bool.and_self,
      w150D4Samples0018Chunk01_second, w150D4Samples0018Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0018_third {row : SampleRow 4} (h : row ∈ w150D4Samples0018) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0018.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0018, List.all_append, Bool.and_self,
      w150D4Samples0018Chunk01_third, w150D4Samples0018Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0018_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0018) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0018.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0018, List.all_append, Bool.and_self,
      w150D4Samples0018Chunk01_fourth, w150D4Samples0018Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0018_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0018) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0018.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0018, List.all_append, Bool.and_self,
      w150D4Samples0018Chunk01_fifth, w150D4Samples0018Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0019Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3630, 4008, 5778, 8184], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩,
  ⟨⟨![4896, 5328, 7728, 10848], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4236, 5328, 7704, 11532], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩,
  ⟨⟨![3876, 3996, 6612, 7116], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![5952, 6660, 10668, 12720], 10⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D4Samples0019Chunk01_first : w150D4Samples0019Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0019Chunk01_second : w150D4Samples0019Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0019Chunk01_third : w150D4Samples0019Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0019Chunk01_fourth : w150D4Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0019Chunk01_fifth : w150D4Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0019Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3030, 4008, 6378, 8184], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩,
  ⟨⟨![4104, 5328, 8520, 10848], 8⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D4Samples0019Chunk02_first : w150D4Samples0019Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0019Chunk02_second : w150D4Samples0019Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0019Chunk02_third : w150D4Samples0019Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0019Chunk02_fourth : w150D4Samples0019Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0019Chunk02_fifth : w150D4Samples0019Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0019 : List (SampleRow 4) :=
  w150D4Samples0019Chunk01 ++ w150D4Samples0019Chunk02

theorem w150D4Samples0019_first {row : SampleRow 4} (h : row ∈ w150D4Samples0019) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0019.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0019, List.all_append, Bool.and_self,
      w150D4Samples0019Chunk01_first, w150D4Samples0019Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0019_second {row : SampleRow 4} (h : row ∈ w150D4Samples0019) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0019.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0019, List.all_append, Bool.and_self,
      w150D4Samples0019Chunk01_second, w150D4Samples0019Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0019_third {row : SampleRow 4} (h : row ∈ w150D4Samples0019) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0019.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0019, List.all_append, Bool.and_self,
      w150D4Samples0019Chunk01_third, w150D4Samples0019Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0019_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0019) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0019.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0019, List.all_append, Bool.and_self,
      w150D4Samples0019Chunk01_fourth, w150D4Samples0019Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0019_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0019) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0019.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0019, List.all_append, Bool.and_self,
      w150D4Samples0019Chunk01_fifth, w150D4Samples0019Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0020Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2928, 3996, 6276, 8400], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4274998, 0⟩⟩⟩,
  ⟨⟨![5088, 5328, 8976, 9408], 8⟩, ⟨⟨11115380, 0⟩, ⟨16000000, 0⟩, ⟨11115376, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![5214, 6666, 11226, 12894], 10⟩, ⟨⟨11115380, 0⟩, ⟨16000000, 0⟩, ⟨11115376, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3678, 5322, 8970, 10830], 8⟩, ⟨⟨1576918, 0⟩, ⟨0, 0⟩, ⟨1576918, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4248, 4668, 8070, 8214], 7⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0020Chunk01_first : w150D4Samples0020Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0020Chunk01_second : w150D4Samples0020Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0020Chunk01_third : w150D4Samples0020Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0020Chunk01_fourth : w150D4Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0020Chunk01_fifth : w150D4Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0020Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3792, 3984, 6792, 7032], 6⟩, ⟨⟨13538458, 0⟩, ⟨16000000, 0⟩, ⟨13538454, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![4092, 5328, 9336, 10044], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0020Chunk02_first : w150D4Samples0020Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0020Chunk02_second : w150D4Samples0020Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0020Chunk02_third : w150D4Samples0020Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0020Chunk02_fourth : w150D4Samples0020Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0020Chunk02_fifth : w150D4Samples0020Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0020 : List (SampleRow 4) :=
  w150D4Samples0020Chunk01 ++ w150D4Samples0020Chunk02

theorem w150D4Samples0020_first {row : SampleRow 4} (h : row ∈ w150D4Samples0020) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0020.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0020, List.all_append, Bool.and_self,
      w150D4Samples0020Chunk01_first, w150D4Samples0020Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0020_second {row : SampleRow 4} (h : row ∈ w150D4Samples0020) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0020.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0020, List.all_append, Bool.and_self,
      w150D4Samples0020Chunk01_second, w150D4Samples0020Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0020_third {row : SampleRow 4} (h : row ∈ w150D4Samples0020) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0020.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0020, List.all_append, Bool.and_self,
      w150D4Samples0020Chunk01_third, w150D4Samples0020Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0020_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0020) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0020.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0020, List.all_append, Bool.and_self,
      w150D4Samples0020Chunk01_fourth, w150D4Samples0020Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0020_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0020) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0020.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0020, List.all_append, Bool.and_self,
      w150D4Samples0020Chunk01_fifth, w150D4Samples0020Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0021Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4098, 5310, 9054, 10338], 8⟩, ⟨⟨13538458, 0⟩, ⟨16000000, 0⟩, ⟨13538454, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1830, 2646, 4518, 5406], 4⟩, ⟨⟨3999996, 0⟩, ⟨0, 0⟩, ⟨3999996, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2892, 3996, 7278, 7434], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3849, 4040, 4048, 9663], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨14666674, 0⟩, ⟨6297852, 0⟩⟩⟩,
  ⟨⟨![3567, 4040, 4048, 9945], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨14666674, 0⟩, ⟨6297852, 0⟩⟩⟩]

theorem w150D4Samples0021Chunk01_first : w150D4Samples0021Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0021Chunk01_second : w150D4Samples0021Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0021Chunk01_third : w150D4Samples0021Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0021Chunk01_fourth : w150D4Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0021Chunk01_fifth : w150D4Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0021Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3225, 4040, 4048, 10287], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨14666674, 0⟩, ⟨6297852, 0⟩⟩⟩,
  ⟨⟨![2955, 4040, 4048, 10557], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨14666674, 0⟩, ⟨6297852, 0⟩⟩⟩,
  ⟨⟨![2796, 4040, 4048, 10716], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨2307682, 0⟩, ⟨14666674, 0⟩, ⟨6297852, 0⟩⟩⟩,
  ⟨⟨![3776, 4044, 4532, 9248], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨2666676, 0⟩, ⟨17005978, 0⟩⟩⟩]

theorem w150D4Samples0021Chunk02_first : w150D4Samples0021Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0021Chunk02_second : w150D4Samples0021Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0021Chunk02_third : w150D4Samples0021Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0021Chunk02_fourth : w150D4Samples0021Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0021Chunk02_fifth : w150D4Samples0021Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0021 : List (SampleRow 4) :=
  w150D4Samples0021Chunk01 ++ w150D4Samples0021Chunk02

theorem w150D4Samples0021_first {row : SampleRow 4} (h : row ∈ w150D4Samples0021) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0021.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0021, List.all_append, Bool.and_self,
      w150D4Samples0021Chunk01_first, w150D4Samples0021Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0021_second {row : SampleRow 4} (h : row ∈ w150D4Samples0021) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0021.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0021, List.all_append, Bool.and_self,
      w150D4Samples0021Chunk01_second, w150D4Samples0021Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0021_third {row : SampleRow 4} (h : row ∈ w150D4Samples0021) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0021.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0021, List.all_append, Bool.and_self,
      w150D4Samples0021Chunk01_third, w150D4Samples0021Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0021_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0021) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0021.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0021, List.all_append, Bool.and_self,
      w150D4Samples0021Chunk01_fourth, w150D4Samples0021Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0021_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0021) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0021.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0021, List.all_append, Bool.and_self,
      w150D4Samples0021Chunk01_fifth, w150D4Samples0021Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
