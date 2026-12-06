import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0035Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4910, 5700, 6000, 6150, 6500, 6740], 10⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 92461638⟩, ⟨82666788, 0⟩, ⟨98147352, 0⟩⟩⟩]

theorem w150D6Samples0035Chunk01_first : w150D6Samples0035Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0035Chunk01_second : w150D6Samples0035Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0035Chunk01_third : w150D6Samples0035Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0035Chunk01_fourth : w150D6Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0035Chunk01_fifth : w150D6Samples0035Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0035Chunk02 : List (SampleRow 6) := [
  ⟨⟨![6332, 6468, 6740, 7716, 7852, 8092], 12⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 92461638⟩, ⟨82666788, 0⟩, ⟨98147352, 0⟩⟩⟩]

theorem w150D6Samples0035Chunk02_first : w150D6Samples0035Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0035Chunk02_second : w150D6Samples0035Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0035Chunk02_third : w150D6Samples0035Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0035Chunk02_fourth : w150D6Samples0035Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0035Chunk02_fifth : w150D6Samples0035Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0035 : List (SampleRow 6) :=
  w150D6Samples0035Chunk01 ++ w150D6Samples0035Chunk02

theorem w150D6Samples0035_first {row : SampleRow 6} (h : row ∈ w150D6Samples0035) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0035.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0035, List.all_append, Bool.and_self,
      w150D6Samples0035Chunk01_first, w150D6Samples0035Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0035_second {row : SampleRow 6} (h : row ∈ w150D6Samples0035) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0035.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0035, List.all_append, Bool.and_self,
      w150D6Samples0035Chunk01_second, w150D6Samples0035Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0035_third {row : SampleRow 6} (h : row ∈ w150D6Samples0035) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0035.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0035, List.all_append, Bool.and_self,
      w150D6Samples0035Chunk01_third, w150D6Samples0035Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0035_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0035) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0035.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0035, List.all_append, Bool.and_self,
      w150D6Samples0035Chunk01_fourth, w150D6Samples0035Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0035_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0035) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0035.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0035, List.all_append, Bool.and_self,
      w150D6Samples0035Chunk01_fifth, w150D6Samples0035Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0036Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10712, 12400, 13360, 13916, 13976, 14836], 22⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 100307790⟩, ⟨58666790, 0⟩, ⟨104406754, 0⟩⟩⟩]

theorem w150D6Samples0036Chunk01_first : w150D6Samples0036Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0036Chunk01_second : w150D6Samples0036Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0036Chunk01_third : w150D6Samples0036Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0036Chunk01_fourth : w150D6Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0036Chunk01_fifth : w150D6Samples0036Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0036 : List (SampleRow 6) :=
  w150D6Samples0036Chunk01

theorem w150D6Samples0036_first {row : SampleRow 6} (h : row ∈ w150D6Samples0036) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0036.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0036, List.all_append, Bool.and_self,
      w150D6Samples0036Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0036_second {row : SampleRow 6} (h : row ∈ w150D6Samples0036) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0036.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0036, List.all_append, Bool.and_self,
      w150D6Samples0036Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0036_third {row : SampleRow 6} (h : row ∈ w150D6Samples0036) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0036.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0036, List.all_append, Bool.and_self,
      w150D6Samples0036Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0036_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0036) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0036.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0036, List.all_append, Bool.and_self,
      w150D6Samples0036Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0036_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0036) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0036.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0036, List.all_append, Bool.and_self,
      w150D6Samples0036Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0037Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9010, 10148, 10768, 11174, 11564, 12136], 18⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99692406⟩, ⟨61333456, 0⟩, ⟨103637096, 0⟩⟩⟩]

theorem w150D6Samples0037Chunk01_first : w150D6Samples0037Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0037Chunk01_second : w150D6Samples0037Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0037Chunk01_third : w150D6Samples0037Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0037Chunk01_fourth : w150D6Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0037Chunk01_fifth : w150D6Samples0037Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0037 : List (SampleRow 6) :=
  w150D6Samples0037Chunk01

theorem w150D6Samples0037_first {row : SampleRow 6} (h : row ∈ w150D6Samples0037) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0037.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0037, List.all_append, Bool.and_self,
      w150D6Samples0037Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0037_second {row : SampleRow 6} (h : row ∈ w150D6Samples0037) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0037.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0037, List.all_append, Bool.and_self,
      w150D6Samples0037Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0037_third {row : SampleRow 6} (h : row ∈ w150D6Samples0037) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0037.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0037, List.all_append, Bool.and_self,
      w150D6Samples0037Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0037_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0037) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0037.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0037, List.all_append, Bool.and_self,
      w150D6Samples0037Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0037_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0037) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0037.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0037, List.all_append, Bool.and_self,
      w150D6Samples0037Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0038Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9164, 10006, 10618, 11285, 11591, 12136], 18⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99077022⟩, ⟨64000122, 0⟩, ⟨102867438, 0⟩⟩⟩]

theorem w150D6Samples0038Chunk01_first : w150D6Samples0038Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0038Chunk01_second : w150D6Samples0038Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0038Chunk01_third : w150D6Samples0038Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0038Chunk01_fourth : w150D6Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0038Chunk01_fifth : w150D6Samples0038Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0038 : List (SampleRow 6) :=
  w150D6Samples0038Chunk01

theorem w150D6Samples0038_first {row : SampleRow 6} (h : row ∈ w150D6Samples0038) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0038.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0038, List.all_append, Bool.and_self,
      w150D6Samples0038Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0038_second {row : SampleRow 6} (h : row ∈ w150D6Samples0038) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0038.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0038, List.all_append, Bool.and_self,
      w150D6Samples0038Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0038_third {row : SampleRow 6} (h : row ∈ w150D6Samples0038) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0038.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0038, List.all_append, Bool.and_self,
      w150D6Samples0038Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0038_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0038) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0038.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0038, List.all_append, Bool.and_self,
      w150D6Samples0038Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0038_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0038) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0038.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0038, List.all_append, Bool.and_self,
      w150D6Samples0038Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0039Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8324, 8686, 9250, 10137, 10419, 10784], 16⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99692406⟩, ⟨61333456, 0⟩, ⟨103637096, 0⟩⟩⟩]

theorem w150D6Samples0039Chunk01_first : w150D6Samples0039Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0039Chunk01_second : w150D6Samples0039Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0039Chunk01_third : w150D6Samples0039Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0039Chunk01_fourth : w150D6Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0039Chunk01_fifth : w150D6Samples0039Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0039 : List (SampleRow 6) :=
  w150D6Samples0039Chunk01

theorem w150D6Samples0039_first {row : SampleRow 6} (h : row ∈ w150D6Samples0039) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0039.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0039, List.all_append, Bool.and_self,
      w150D6Samples0039Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0039_second {row : SampleRow 6} (h : row ∈ w150D6Samples0039) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0039.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0039, List.all_append, Bool.and_self,
      w150D6Samples0039Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0039_third {row : SampleRow 6} (h : row ∈ w150D6Samples0039) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0039.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0039, List.all_append, Bool.and_self,
      w150D6Samples0039Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0039_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0039) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0039.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0039, List.all_append, Bool.and_self,
      w150D6Samples0039Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0039_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0039) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0039.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0039, List.all_append, Bool.and_self,
      w150D6Samples0039Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
