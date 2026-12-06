import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0187Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2855, 2991, 3093, 3297, 3773, 5591], 6⟩, ⟨⟨0, 99846252⟩, ⟨0, 192000000⟩, ⟨0, 38923170⟩, ⟨162000112, 0⟩, ⟨93674288, 0⟩⟩⟩]

theorem w150D6Samples0187Chunk01_first : w150D6Samples0187Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk01_second : w150D6Samples0187Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk01_third : w150D6Samples0187Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk01_fourth : w150D6Samples0187Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk01_fifth : w150D6Samples0187Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0187Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4645, 4866, 5019, 5325, 6396, 9749], 10⟩, ⟨⟨0, 80077022⟩, ⟨0, 144000000⟩, ⟨0, 12564194⟩, ⟨158000112, 0⟩, ⟨70853776, 0⟩⟩⟩]

theorem w150D6Samples0187Chunk02_first : w150D6Samples0187Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk02_second : w150D6Samples0187Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk02_third : w150D6Samples0187Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk02_fourth : w150D6Samples0187Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk02_fifth : w150D6Samples0187Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0187Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2906, 2974, 3076, 3280, 3841, 5523], 6⟩, ⟨⟨0, 107692404⟩, ⟨0, 192000000⟩, ⟨0, 45846246⟩, ⟨148000114, 0⟩, ⟨98481980, 0⟩⟩⟩]

theorem w150D6Samples0187Chunk03_first : w150D6Samples0187Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk03_second : w150D6Samples0187Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk03_third : w150D6Samples0187Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk03_fourth : w150D6Samples0187Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0187Chunk03_fifth : w150D6Samples0187Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0187 : List (SampleRow 6) :=
  w150D6Samples0187Chunk01 ++ w150D6Samples0187Chunk02 ++ w150D6Samples0187Chunk03

theorem w150D6Samples0187_first {row : SampleRow 6} (h : row ∈ w150D6Samples0187) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0187.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0187, List.all_append, Bool.and_self,
      w150D6Samples0187Chunk01_first, w150D6Samples0187Chunk02_first, w150D6Samples0187Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0187_second {row : SampleRow 6} (h : row ∈ w150D6Samples0187) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0187.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0187, List.all_append, Bool.and_self,
      w150D6Samples0187Chunk01_second, w150D6Samples0187Chunk02_second, w150D6Samples0187Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0187_third {row : SampleRow 6} (h : row ∈ w150D6Samples0187) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0187.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0187, List.all_append, Bool.and_self,
      w150D6Samples0187Chunk01_third, w150D6Samples0187Chunk02_third, w150D6Samples0187Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0187_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0187) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0187.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0187, List.all_append, Bool.and_self,
      w150D6Samples0187Chunk01_fourth, w150D6Samples0187Chunk02_fourth, w150D6Samples0187Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0187_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0187) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0187.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0187, List.all_append, Bool.and_self,
      w150D6Samples0187Chunk01_fifth, w150D6Samples0187Chunk02_fifth, w150D6Samples0187Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0188Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5203, 5305, 5458, 5764, 7175, 10695], 11⟩, ⟨⟨0, 87923174⟩, ⟨0, 144000000⟩, ⟨0, 19487270⟩, ⟨144000114, 0⟩, ⟨75661468, 0⟩⟩⟩]

theorem w150D6Samples0188Chunk01_first : w150D6Samples0188Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk01_second : w150D6Samples0188Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk01_third : w150D6Samples0188Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk01_fourth : w150D6Samples0188Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk01_fifth : w150D6Samples0188Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0188Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3226, 3600, 3702, 3753, 3787, 7132], 7⟩, ⟨⟨0, 77230876⟩, ⟨0, 192000000⟩, ⟨0, 38461634⟩, ⟨222666774, 0⟩, ⟨98299928, 0⟩⟩⟩]

theorem w150D6Samples0188Chunk02_first : w150D6Samples0188Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk02_second : w150D6Samples0188Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk02_third : w150D6Samples0188Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk02_fourth : w150D6Samples0188Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk02_fifth : w150D6Samples0188Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0188Chunk03 : List (SampleRow 6) := [
  ⟨⟨![2821, 3042, 3144, 3195, 3280, 6118], 6⟩, ⟨⟨0, 77692416⟩, ⟨0, 192000000⟩, ⟨0, 48615480⟩, ⟨232000108, 0⟩, ⟨107824286, 0⟩⟩⟩]

theorem w150D6Samples0188Chunk03_first : w150D6Samples0188Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk03_second : w150D6Samples0188Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk03_third : w150D6Samples0188Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk03_fourth : w150D6Samples0188Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0188Chunk03_fifth : w150D6Samples0188Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0188 : List (SampleRow 6) :=
  w150D6Samples0188Chunk01 ++ w150D6Samples0188Chunk02 ++ w150D6Samples0188Chunk03

theorem w150D6Samples0188_first {row : SampleRow 6} (h : row ∈ w150D6Samples0188) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0188.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0188, List.all_append, Bool.and_self,
      w150D6Samples0188Chunk01_first, w150D6Samples0188Chunk02_first, w150D6Samples0188Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0188_second {row : SampleRow 6} (h : row ∈ w150D6Samples0188) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0188.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0188, List.all_append, Bool.and_self,
      w150D6Samples0188Chunk01_second, w150D6Samples0188Chunk02_second, w150D6Samples0188Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0188_third {row : SampleRow 6} (h : row ∈ w150D6Samples0188) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0188.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0188, List.all_append, Bool.and_self,
      w150D6Samples0188Chunk01_third, w150D6Samples0188Chunk02_third, w150D6Samples0188Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0188_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0188) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0188.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0188, List.all_append, Bool.and_self,
      w150D6Samples0188Chunk01_fourth, w150D6Samples0188Chunk02_fourth, w150D6Samples0188Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0188_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0188) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0188.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0188, List.all_append, Bool.and_self,
      w150D6Samples0188Chunk01_fifth, w150D6Samples0188Chunk02_fifth, w150D6Samples0188Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
