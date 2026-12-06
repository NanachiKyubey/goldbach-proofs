import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0128Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10006, 11650, 12004, 12121, 12641, 17178], 21⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 61538566⟩, ⟨82666782, 0⟩, ⟨69999932, 0⟩⟩⟩]

theorem w150D6Samples0128Chunk01_first : w150D6Samples0128Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0128Chunk01_second : w150D6Samples0128Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0128Chunk01_third : w150D6Samples0128Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0128Chunk01_fourth : w150D6Samples0128Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0128Chunk01_fifth : w150D6Samples0128Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0128 : List (SampleRow 6) :=
  w150D6Samples0128Chunk01

theorem w150D6Samples0128_first {row : SampleRow 6} (h : row ∈ w150D6Samples0128) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0128.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0128, List.all_append, Bool.and_self,
      w150D6Samples0128Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0128_second {row : SampleRow 6} (h : row ∈ w150D6Samples0128) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0128.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0128, List.all_append, Bool.and_self,
      w150D6Samples0128Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0128_third {row : SampleRow 6} (h : row ∈ w150D6Samples0128) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0128.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0128, List.all_append, Bool.and_self,
      w150D6Samples0128Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0128_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0128) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0128.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0128, List.all_append, Bool.and_self,
      w150D6Samples0128Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0128_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0128) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0128.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0128, List.all_append, Bool.and_self,
      w150D6Samples0128Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0129Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4792, 5058, 5232, 5580, 6484, 8854], 10⟩, ⟨⟨0, 149692418⟩, ⟨0, 240000000⟩, ⟨0, 78153952⟩, ⟨162666780, 0⟩, ⟨88957622, 0⟩⟩⟩]

theorem w150D6Samples0129Chunk01_first : w150D6Samples0129Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0129Chunk01_second : w150D6Samples0129Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0129Chunk01_third : w150D6Samples0129Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0129Chunk01_fourth : w150D6Samples0129Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0129Chunk01_fifth : w150D6Samples0129Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0129Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2962, 3018, 3102, 3270, 3904, 5344], 6⟩, ⟨⟨0, 150153958⟩, ⟨0, 240000000⟩, ⟨0, 88307798⟩, ⟨180000114, 0⟩, ⟨98481980, 0⟩⟩⟩]

theorem w150D6Samples0129Chunk02_first : w150D6Samples0129Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0129Chunk02_second : w150D6Samples0129Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0129Chunk02_third : w150D6Samples0129Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0129Chunk02_fourth : w150D6Samples0129Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0129Chunk02_fifth : w150D6Samples0129Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0129 : List (SampleRow 6) :=
  w150D6Samples0129Chunk01 ++ w150D6Samples0129Chunk02

theorem w150D6Samples0129_first {row : SampleRow 6} (h : row ∈ w150D6Samples0129) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0129.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0129, List.all_append, Bool.and_self,
      w150D6Samples0129Chunk01_first, w150D6Samples0129Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0129_second {row : SampleRow 6} (h : row ∈ w150D6Samples0129) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0129.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0129, List.all_append, Bool.and_self,
      w150D6Samples0129Chunk01_second, w150D6Samples0129Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0129_third {row : SampleRow 6} (h : row ∈ w150D6Samples0129) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0129.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0129, List.all_append, Bool.and_self,
      w150D6Samples0129Chunk01_third, w150D6Samples0129Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0129_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0129) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0129.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0129, List.all_append, Bool.and_self,
      w150D6Samples0129Chunk01_fourth, w150D6Samples0129Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0129_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0129) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0129.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0129, List.all_append, Bool.and_self,
      w150D6Samples0129Chunk01_fifth, w150D6Samples0129Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0130Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7262, 7400, 7892, 8576, 9645, 13225], 15⟩, ⟨⟨0, 149230878⟩, ⟨0, 240000000⟩, ⟨0, 68000106⟩, ⟨145333446, 0⟩, ⟨79433264, 0⟩⟩⟩]

theorem w150D6Samples0130Chunk01_first : w150D6Samples0130Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0130Chunk01_second : w150D6Samples0130Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0130Chunk01_third : w150D6Samples0130Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0130Chunk01_fourth : w150D6Samples0130Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0130Chunk01_fifth : w150D6Samples0130Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0130 : List (SampleRow 6) :=
  w150D6Samples0130Chunk01

theorem w150D6Samples0130_first {row : SampleRow 6} (h : row ∈ w150D6Samples0130) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0130.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0130, List.all_append, Bool.and_self,
      w150D6Samples0130Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0130_second {row : SampleRow 6} (h : row ∈ w150D6Samples0130) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0130.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0130, List.all_append, Bool.and_self,
      w150D6Samples0130Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0130_third {row : SampleRow 6} (h : row ∈ w150D6Samples0130) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0130.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0130, List.all_append, Bool.and_self,
      w150D6Samples0130Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0130_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0130) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0130.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0130, List.all_append, Bool.and_self,
      w150D6Samples0130Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0130_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0130) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0130.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0130, List.all_append, Bool.and_self,
      w150D6Samples0130Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0131Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9976, 10132, 10279, 11715, 12799, 17099], 20⟩, ⟨⟨0, 148769338⟩, ⟨0, 240000000⟩, ⟨0, 57846260⟩, ⟨128000112, 0⟩, ⟨69908906, 0⟩⟩⟩]

theorem w150D6Samples0131Chunk01_first : w150D6Samples0131Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0131Chunk01_second : w150D6Samples0131Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0131Chunk01_third : w150D6Samples0131Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0131Chunk01_fourth : w150D6Samples0131Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0131Chunk01_fifth : w150D6Samples0131Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0131 : List (SampleRow 6) :=
  w150D6Samples0131Chunk01

theorem w150D6Samples0131_first {row : SampleRow 6} (h : row ∈ w150D6Samples0131) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0131.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0131, List.all_append, Bool.and_self,
      w150D6Samples0131Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0131_second {row : SampleRow 6} (h : row ∈ w150D6Samples0131) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0131.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0131, List.all_append, Bool.and_self,
      w150D6Samples0131Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0131_third {row : SampleRow 6} (h : row ∈ w150D6Samples0131) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0131.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0131, List.all_append, Bool.and_self,
      w150D6Samples0131Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0131_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0131) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0131.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0131, List.all_append, Bool.and_self,
      w150D6Samples0131Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0131_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0131) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0131.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0131, List.all_append, Bool.and_self,
      w150D6Samples0131Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0132Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10393, 10615, 10783, 11085, 12571, 16553], 20⟩, ⟨⟨0, 148307798⟩, ⟨0, 240000000⟩, ⟨0, 47692414⟩, ⟨110666778, 0⟩, ⟨60384548, 0⟩⟩⟩]

theorem w150D6Samples0132Chunk01_first : w150D6Samples0132Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0132Chunk01_second : w150D6Samples0132Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0132Chunk01_third : w150D6Samples0132Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0132Chunk01_fourth : w150D6Samples0132Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0132Chunk01_fifth : w150D6Samples0132Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0132 : List (SampleRow 6) :=
  w150D6Samples0132Chunk01

theorem w150D6Samples0132_first {row : SampleRow 6} (h : row ∈ w150D6Samples0132) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0132.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0132, List.all_append, Bool.and_self,
      w150D6Samples0132Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0132_second {row : SampleRow 6} (h : row ∈ w150D6Samples0132) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0132.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0132, List.all_append, Bool.and_self,
      w150D6Samples0132Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0132_third {row : SampleRow 6} (h : row ∈ w150D6Samples0132) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0132.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0132, List.all_append, Bool.and_self,
      w150D6Samples0132Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0132_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0132) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0132.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0132, List.all_append, Bool.and_self,
      w150D6Samples0132Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0132_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0132) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0132.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0132, List.all_append, Bool.and_self,
      w150D6Samples0132Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
