import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0103Chunk01 : List (SampleRow 6) := [
  ⟨⟨![3135, 3225, 3270, 3300, 3360, 5310], 6⟩, ⟨⟨0, 116923190⟩, ⟨0, 240000000⟩, ⟨0, 20000110⟩, ⟨166666770, 0⟩, ⟨41153780, 0⟩⟩⟩]

theorem w150D6Samples0103Chunk01_first : w150D6Samples0103Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk01_second : w150D6Samples0103Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk01_third : w150D6Samples0103Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk01_fourth : w150D6Samples0103Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk01_fifth : w150D6Samples0103Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0103Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3018, 3102, 3144, 3468, 3524, 5344], 6⟩, ⟨⟨0, 125230882⟩, ⟨0, 240000000⟩, ⟨0, 37077032⟩, ⟨170000106, 0⟩, ⟨55485830, 0⟩⟩⟩]

theorem w150D6Samples0103Chunk02_first : w150D6Samples0103Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk02_second : w150D6Samples0103Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk02_third : w150D6Samples0103Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk02_fourth : w150D6Samples0103Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk02_fifth : w150D6Samples0103Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0103Chunk03 : List (SampleRow 6) := [
  ⟨⟨![5145, 5319, 5406, 5580, 5696, 8854], 10⟩, ⟨⟨0, 124769342⟩, ⟨0, 240000000⟩, ⟨0, 26923186⟩, ⟨152666772, 0⟩, ⟨45961472, 0⟩⟩⟩]

theorem w150D6Samples0103Chunk03_first : w150D6Samples0103Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk03_second : w150D6Samples0103Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk03_third : w150D6Samples0103Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk03_fourth : w150D6Samples0103Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0103Chunk03_fifth : w150D6Samples0103Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0103 : List (SampleRow 6) :=
  w150D6Samples0103Chunk01 ++ w150D6Samples0103Chunk02 ++ w150D6Samples0103Chunk03

theorem w150D6Samples0103_first {row : SampleRow 6} (h : row ∈ w150D6Samples0103) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0103.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0103, List.all_append, Bool.and_self,
      w150D6Samples0103Chunk01_first, w150D6Samples0103Chunk02_first, w150D6Samples0103Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0103_second {row : SampleRow 6} (h : row ∈ w150D6Samples0103) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0103.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0103, List.all_append, Bool.and_self,
      w150D6Samples0103Chunk01_second, w150D6Samples0103Chunk02_second, w150D6Samples0103Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0103_third {row : SampleRow 6} (h : row ∈ w150D6Samples0103) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0103.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0103, List.all_append, Bool.and_self,
      w150D6Samples0103Chunk01_third, w150D6Samples0103Chunk02_third, w150D6Samples0103Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0103_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0103) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0103.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0103, List.all_append, Bool.and_self,
      w150D6Samples0103Chunk01_fourth, w150D6Samples0103Chunk02_fourth, w150D6Samples0103Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0103_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0103) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0103.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0103, List.all_append, Bool.and_self,
      w150D6Samples0103Chunk01_fifth, w150D6Samples0103Chunk02_fifth, w150D6Samples0103Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0104Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2938, 3016, 3244, 3400, 3641, 5361], 6⟩, ⟨⟨0, 133538574⟩, ⟨0, 240000000⟩, ⟨0, 54153954⟩, ⟨173333442, 0⟩, ⟨69817880, 0⟩⟩⟩]

theorem w150D6Samples0104Chunk01_first : w150D6Samples0104Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0104Chunk01_second : w150D6Samples0104Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0104Chunk01_third : w150D6Samples0104Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0104Chunk01_fourth : w150D6Samples0104Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0104Chunk01_fifth : w150D6Samples0104Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0104Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4964, 5126, 5306, 5746, 5953, 8905], 10⟩, ⟨⟨0, 133077034⟩, ⟨0, 240000000⟩, ⟨0, 44000108⟩, ⟨156000108, 0⟩, ⟨60293522, 0⟩⟩⟩]

theorem w150D6Samples0104Chunk02_first : w150D6Samples0104Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0104Chunk02_second : w150D6Samples0104Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0104Chunk02_third : w150D6Samples0104Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0104Chunk02_fourth : w150D6Samples0104Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0104Chunk02_fifth : w150D6Samples0104Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0104 : List (SampleRow 6) :=
  w150D6Samples0104Chunk01 ++ w150D6Samples0104Chunk02

theorem w150D6Samples0104_first {row : SampleRow 6} (h : row ∈ w150D6Samples0104) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0104.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0104, List.all_append, Bool.and_self,
      w150D6Samples0104Chunk01_first, w150D6Samples0104Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0104_second {row : SampleRow 6} (h : row ∈ w150D6Samples0104) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0104.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0104, List.all_append, Bool.and_self,
      w150D6Samples0104Chunk01_second, w150D6Samples0104Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0104_third {row : SampleRow 6} (h : row ∈ w150D6Samples0104) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0104.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0104, List.all_append, Bool.and_self,
      w150D6Samples0104Chunk01_third, w150D6Samples0104Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0104_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0104) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0104.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0104, List.all_append, Bool.and_self,
      w150D6Samples0104Chunk01_fourth, w150D6Samples0104Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0104_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0104) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0104.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0104, List.all_append, Bool.and_self,
      w150D6Samples0104Chunk01_fifth, w150D6Samples0104Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0105Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6095, 6347, 6560, 6664, 6919, 10615], 12⟩, ⟨⟨0, 132615494⟩, ⟨0, 240000000⟩, ⟨0, 33846262⟩, ⟨138666774, 0⟩, ⟨50769164, 0⟩⟩⟩]

theorem w150D6Samples0105Chunk01_first : w150D6Samples0105Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0105Chunk01_second : w150D6Samples0105Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0105Chunk01_third : w150D6Samples0105Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0105Chunk01_fourth : w150D6Samples0105Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0105Chunk01_fifth : w150D6Samples0105Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0105 : List (SampleRow 6) :=
  w150D6Samples0105Chunk01

theorem w150D6Samples0105_first {row : SampleRow 6} (h : row ∈ w150D6Samples0105) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0105.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0105, List.all_append, Bool.and_self,
      w150D6Samples0105Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0105_second {row : SampleRow 6} (h : row ∈ w150D6Samples0105) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0105.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0105, List.all_append, Bool.and_self,
      w150D6Samples0105Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0105_third {row : SampleRow 6} (h : row ∈ w150D6Samples0105) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0105.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0105, List.all_append, Bool.and_self,
      w150D6Samples0105Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0105_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0105) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0105.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0105, List.all_append, Bool.and_self,
      w150D6Samples0105Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0105_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0105) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0105.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0105, List.all_append, Bool.and_self,
      w150D6Samples0105Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
