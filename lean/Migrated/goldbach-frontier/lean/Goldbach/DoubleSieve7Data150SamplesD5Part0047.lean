import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0237Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3664, 5296, 5424, 6712, 7704], 8⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 141230794⟩, ⟨149333344, 0⟩, ⟨173953844, 0⟩⟩⟩,
  ⟨⟨![2288, 3308, 3388, 3938, 5078], 5⟩, ⟨⟨6307668, 0⟩, ⟨0, 0⟩, ⟨0, 138923102⟩, ⟨149333344, 0⟩, ⟨173953844, 0⟩⟩⟩,
  ⟨⟨![2288, 3308, 3388, 4504, 4512], 5⟩, ⟨⟨6307676, 0⟩, ⟨0, 0⟩, ⟨0, 138923098⟩, ⟨144000010, 0⟩, ⟨178482690, 0⟩⟩⟩]

theorem w150D5Samples0237Chunk01_first : w150D5Samples0237Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0237Chunk01_second : w150D5Samples0237Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0237Chunk01_third : w150D5Samples0237Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0237Chunk01_fourth : w150D5Samples0237Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0237Chunk01_fifth : w150D5Samples0237Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0237Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4812, 6648, 7946, 8078, 8516], 10⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨48000000, 0⟩, ⟨0, 6⟩⟩⟩,
  ⟨⟨![2292, 3312, 3936, 3948, 4512], 5⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨32000000, 0⟩, ⟨3687174, 0⟩⟩⟩]

theorem w150D5Samples0237Chunk02_first : w150D5Samples0237Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0237Chunk02_second : w150D5Samples0237Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0237Chunk02_third : w150D5Samples0237Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0237Chunk02_fourth : w150D5Samples0237Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0237Chunk02_fifth : w150D5Samples0237Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0237 : List (SampleRow 5) :=
  w150D5Samples0237Chunk01 ++ w150D5Samples0237Chunk02

theorem w150D5Samples0237_first {row : SampleRow 5} (h : row ∈ w150D5Samples0237) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0237.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0237, List.all_append, Bool.and_self,
      w150D5Samples0237Chunk01_first, w150D5Samples0237Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0237_second {row : SampleRow 5} (h : row ∈ w150D5Samples0237) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0237.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0237, List.all_append, Bool.and_self,
      w150D5Samples0237Chunk01_second, w150D5Samples0237Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0237_third {row : SampleRow 5} (h : row ∈ w150D5Samples0237) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0237.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0237, List.all_append, Bool.and_self,
      w150D5Samples0237Chunk01_third, w150D5Samples0237Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0237_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0237) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0237.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0237, List.all_append, Bool.and_self,
      w150D5Samples0237Chunk01_fourth, w150D5Samples0237Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0237_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0237) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0237.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0237, List.all_append, Bool.and_self,
      w150D5Samples0237Chunk01_fifth, w150D5Samples0237Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0238Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4896, 5384, 5392, 5400, 7728], 8⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615354, 0⟩, ⟨0, 91999982⟩, ⟨19585860, 0⟩⟩⟩,
  ⟨⟨![4104, 5384, 5392, 5400, 8520], 8⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615354, 0⟩, ⟨0, 91999982⟩, ⟨19585860, 0⟩⟩⟩,
  ⟨⟨![3216, 4708, 4716, 4724, 7836], 7⟩, ⟨⟨133615358, 0⟩, ⟨124000000, 0⟩, ⟨138384584, 0⟩, ⟨0, 91999982⟩, ⟨19585866, 0⟩⟩⟩]

theorem w150D5Samples0238Chunk01_first : w150D5Samples0238Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0238Chunk01_second : w150D5Samples0238Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0238Chunk01_third : w150D5Samples0238Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0238Chunk01_fourth : w150D5Samples0238Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0238Chunk01_fifth : w150D5Samples0238Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0238Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5666, 6060, 6072, 6800, 7802], 9⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076956⟩, ⟨46666692, 0⟩, ⟨52002116, 0⟩⟩⟩]

theorem w150D5Samples0238Chunk02_first : w150D5Samples0238Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0238Chunk02_second : w150D5Samples0238Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0238Chunk02_third : w150D5Samples0238Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0238Chunk02_fourth : w150D5Samples0238Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0238Chunk02_fifth : w150D5Samples0238Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0238 : List (SampleRow 5) :=
  w150D5Samples0238Chunk01 ++ w150D5Samples0238Chunk02

theorem w150D5Samples0238_first {row : SampleRow 5} (h : row ∈ w150D5Samples0238) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0238.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0238, List.all_append, Bool.and_self,
      w150D5Samples0238Chunk01_first, w150D5Samples0238Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0238_second {row : SampleRow 5} (h : row ∈ w150D5Samples0238) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0238.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0238, List.all_append, Bool.and_self,
      w150D5Samples0238Chunk01_second, w150D5Samples0238Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0238_third {row : SampleRow 5} (h : row ∈ w150D5Samples0238) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0238.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0238, List.all_append, Bool.and_self,
      w150D5Samples0238Chunk01_third, w150D5Samples0238Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0238_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0238) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0238.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0238, List.all_append, Bool.and_self,
      w150D5Samples0238Chunk01_fourth, w150D5Samples0238Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0238_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0238) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0238.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0238, List.all_append, Bool.and_self,
      w150D5Samples0238Chunk01_fifth, w150D5Samples0238Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0239Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4912, 5384, 5400, 5920, 7184], 8⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨44000026, 0⟩, ⟨40482884, 0⟩⟩⟩,
  ⟨⟨![4904, 5392, 5400, 5912, 7192], 8⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨41333360, 0⟩, ⟨28963652, 0⟩⟩⟩,
  ⟨⟨![7320, 8080, 8096, 8832, 10872], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨17333360, 0⟩, ⟨28963652, 0⟩⟩⟩]

theorem w150D5Samples0239Chunk01_first : w150D5Samples0239Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0239Chunk01_second : w150D5Samples0239Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0239Chunk01_third : w150D5Samples0239Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0239Chunk01_fourth : w150D5Samples0239Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0239Chunk01_fifth : w150D5Samples0239Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0239 : List (SampleRow 5) :=
  w150D5Samples0239Chunk01

theorem w150D5Samples0239_first {row : SampleRow 5} (h : row ∈ w150D5Samples0239) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0239.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0239, List.all_append, Bool.and_self,
      w150D5Samples0239Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0239_second {row : SampleRow 5} (h : row ∈ w150D5Samples0239) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0239.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0239, List.all_append, Bool.and_self,
      w150D5Samples0239Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0239_third {row : SampleRow 5} (h : row ∈ w150D5Samples0239) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0239.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0239, List.all_append, Bool.and_self,
      w150D5Samples0239Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0239_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0239) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0239.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0239, List.all_append, Bool.and_self,
      w150D5Samples0239Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0239_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0239) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0239.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0239, List.all_append, Bool.and_self,
      w150D5Samples0239Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0240Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7596, 9428, 9448, 10356, 13572], 14⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨17333360, 0⟩, ⟨28963652, 0⟩⟩⟩,
  ⟨⟨![6102, 6728, 6744, 6784, 9642], 10⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615360, 0⟩, ⟨0, 118666640⟩, ⟨20117498, 0⟩⟩⟩]

theorem w150D5Samples0240Chunk01_first : w150D5Samples0240Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0240Chunk01_second : w150D5Samples0240Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0240Chunk01_third : w150D5Samples0240Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0240Chunk01_fourth : w150D5Samples0240Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0240Chunk01_fifth : w150D5Samples0240Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0240 : List (SampleRow 5) :=
  w150D5Samples0240Chunk01

theorem w150D5Samples0240_first {row : SampleRow 5} (h : row ∈ w150D5Samples0240) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0240.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0240, List.all_append, Bool.and_self,
      w150D5Samples0240Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0240_second {row : SampleRow 5} (h : row ∈ w150D5Samples0240) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0240.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0240, List.all_append, Bool.and_self,
      w150D5Samples0240Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0240_third {row : SampleRow 5} (h : row ∈ w150D5Samples0240) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0240.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0240, List.all_append, Bool.and_self,
      w150D5Samples0240Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0240_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0240) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0240.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0240, List.all_append, Bool.and_self,
      w150D5Samples0240Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0240_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0240) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0240.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0240, List.all_append, Bool.and_self,
      w150D5Samples0240Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
