import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0009Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10797, 10916, 11120, 11222, 11426, 11834, 11885], 22⟩, ⟨⟨0, 478308018⟩, ⟨0, 768000000⟩, ⟨0, 328256672⟩, ⟨856666986, 0⟩, ⟨386216436, 0⟩⟩⟩]

theorem w150D7Samples0009Chunk01_first : w150D7Samples0009Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0009Chunk01_second : w150D7Samples0009Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0009Chunk01_third : w150D7Samples0009Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0009Chunk01_fourth : w150D7Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0009Chunk01_fifth : w150D7Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0009Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10273, 10392, 10596, 10732, 10936, 11293, 11378], 21⟩, ⟨⟨0, 453461864⟩, ⟨0, 720000000⟩, ⟨0, 301282312⟩, ⟨843333652, 0⟩, ⟨363422848, 0⟩⟩⟩]

theorem w150D7Samples0009Chunk02_first : w150D7Samples0009Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0009Chunk02_second : w150D7Samples0009Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0009Chunk02_third : w150D7Samples0009Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0009Chunk02_fourth : w150D7Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0009Chunk02_fifth : w150D7Samples0009Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0009 : List (SampleRow 7) :=
  w150D7Samples0009Chunk01 ++ w150D7Samples0009Chunk02

theorem w150D7Samples0009_first {row : SampleRow 7} (h : row ∈ w150D7Samples0009) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0009.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0009, List.all_append, Bool.and_self,
      w150D7Samples0009Chunk01_first, w150D7Samples0009Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0009_second {row : SampleRow 7} (h : row ∈ w150D7Samples0009) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0009.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0009, List.all_append, Bool.and_self,
      w150D7Samples0009Chunk01_second, w150D7Samples0009Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0009_third {row : SampleRow 7} (h : row ∈ w150D7Samples0009) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0009.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0009, List.all_append, Bool.and_self,
      w150D7Samples0009Chunk01_third, w150D7Samples0009Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0009_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0009) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0009.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0009, List.all_append, Bool.and_self,
      w150D7Samples0009Chunk01_fourth, w150D7Samples0009Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0009_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0009) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0009.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0009, List.all_append, Bool.and_self,
      w150D7Samples0009Chunk01_fifth, w150D7Samples0009Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0010Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10222, 10341, 10545, 10783, 10987, 11344, 11378], 21⟩, ⟨⟨0, 428615710⟩, ⟨0, 672000000⟩, ⟨0, 274307952⟩, ⟨830000318, 0⟩, ⟨340629260, 0⟩⟩⟩]

theorem w150D7Samples0010Chunk01_first : w150D7Samples0010Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0010Chunk01_second : w150D7Samples0010Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0010Chunk01_third : w150D7Samples0010Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0010Chunk01_fourth : w150D7Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0010Chunk01_fifth : w150D7Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0010Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8752, 8871, 9126, 9160, 9415, 9670, 9806], 18⟩, ⟨⟨0, 428615710⟩, ⟨0, 672000000⟩, ⟨0, 274307952⟩, ⟨830000318, 0⟩, ⟨340629260, 0⟩⟩⟩]

theorem w150D7Samples0010Chunk02_first : w150D7Samples0010Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0010Chunk02_second : w150D7Samples0010Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0010Chunk02_third : w150D7Samples0010Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0010Chunk02_fourth : w150D7Samples0010Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0010Chunk02_fifth : w150D7Samples0010Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0010 : List (SampleRow 7) :=
  w150D7Samples0010Chunk01 ++ w150D7Samples0010Chunk02

theorem w150D7Samples0010_first {row : SampleRow 7} (h : row ∈ w150D7Samples0010) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0010.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0010, List.all_append, Bool.and_self,
      w150D7Samples0010Chunk01_first, w150D7Samples0010Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0010_second {row : SampleRow 7} (h : row ∈ w150D7Samples0010) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0010.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0010, List.all_append, Bool.and_self,
      w150D7Samples0010Chunk01_second, w150D7Samples0010Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0010_third {row : SampleRow 7} (h : row ∈ w150D7Samples0010) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0010.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0010, List.all_append, Bool.and_self,
      w150D7Samples0010Chunk01_third, w150D7Samples0010Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0010_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0010) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0010.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0010, List.all_append, Bool.and_self,
      w150D7Samples0010Chunk01_fourth, w150D7Samples0010Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0010_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0010) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0010.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0010, List.all_append, Bool.and_self,
      w150D7Samples0010Chunk01_fifth, w150D7Samples0010Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
