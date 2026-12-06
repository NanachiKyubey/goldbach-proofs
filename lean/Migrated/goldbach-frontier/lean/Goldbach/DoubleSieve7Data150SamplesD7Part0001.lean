import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0001Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8078, 8146, 8180, 8248, 8265, 8316, 8367], 16⟩, ⟨⟨0, 577692634⟩, ⟨0, 960000000⟩, ⟨0, 436154112⟩, ⟨910000322, 0⟩, ⟨477390788, 0⟩⟩⟩]

theorem w150D7Samples0001Chunk01_first : w150D7Samples0001Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0001Chunk01_second : w150D7Samples0001Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0001Chunk01_third : w150D7Samples0001Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0001Chunk01_fourth : w150D7Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0001Chunk01_fifth : w150D7Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0001Chunk02 : List (SampleRow 7) := [
  ⟨⟨![6962, 7030, 7064, 7132, 7353, 7404, 7455], 14⟩, ⟨⟨0, 552846480⟩, ⟨0, 912000000⟩, ⟨0, 409179752⟩, ⟨896666988, 0⟩, ⟨454597200, 0⟩⟩⟩]

theorem w150D7Samples0001Chunk02_first : w150D7Samples0001Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0001Chunk02_second : w150D7Samples0001Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0001Chunk02_third : w150D7Samples0001Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0001Chunk02_fourth : w150D7Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0001Chunk02_fifth : w150D7Samples0001Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0001 : List (SampleRow 7) :=
  w150D7Samples0001Chunk01 ++ w150D7Samples0001Chunk02

theorem w150D7Samples0001_first {row : SampleRow 7} (h : row ∈ w150D7Samples0001) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0001.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0001, List.all_append, Bool.and_self,
      w150D7Samples0001Chunk01_first, w150D7Samples0001Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0001_second {row : SampleRow 7} (h : row ∈ w150D7Samples0001) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0001.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0001, List.all_append, Bool.and_self,
      w150D7Samples0001Chunk01_second, w150D7Samples0001Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0001_third {row : SampleRow 7} (h : row ∈ w150D7Samples0001) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0001.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0001, List.all_append, Bool.and_self,
      w150D7Samples0001Chunk01_third, w150D7Samples0001Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0001_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0001) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0001.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0001, List.all_append, Bool.and_self,
      w150D7Samples0001Chunk01_fourth, w150D7Samples0001Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0001_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0001) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0001.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0001, List.all_append, Bool.and_self,
      w150D7Samples0001Chunk01_fifth, w150D7Samples0001Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0002Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8939, 9007, 9041, 9211, 9415, 9568, 9619], 18⟩, ⟨⟨0, 528000326⟩, ⟨0, 864000000⟩, ⟨0, 382205392⟩, ⟨883333654, 0⟩, ⟨431803612, 0⟩⟩⟩]

theorem w150D7Samples0002Chunk01_first : w150D7Samples0002Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0002Chunk01_second : w150D7Samples0002Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0002Chunk01_third : w150D7Samples0002Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0002Chunk01_fourth : w150D7Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0002Chunk01_fifth : w150D7Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0002Chunk02 : List (SampleRow 7) := [
  ⟨⟨![8415, 8483, 8517, 8721, 8925, 9027, 9112], 17⟩, ⟨⟨0, 503154172⟩, ⟨0, 816000000⟩, ⟨0, 355231032⟩, ⟨870000320, 0⟩, ⟨409010024, 0⟩⟩⟩]

theorem w150D7Samples0002Chunk02_first : w150D7Samples0002Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0002Chunk02_second : w150D7Samples0002Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0002Chunk02_third : w150D7Samples0002Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0002Chunk02_fourth : w150D7Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0002Chunk02_fifth : w150D7Samples0002Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0002 : List (SampleRow 7) :=
  w150D7Samples0002Chunk01 ++ w150D7Samples0002Chunk02

theorem w150D7Samples0002_first {row : SampleRow 7} (h : row ∈ w150D7Samples0002) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0002.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0002, List.all_append, Bool.and_self,
      w150D7Samples0002Chunk01_first, w150D7Samples0002Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0002_second {row : SampleRow 7} (h : row ∈ w150D7Samples0002) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0002.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0002, List.all_append, Bool.and_self,
      w150D7Samples0002Chunk01_second, w150D7Samples0002Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0002_third {row : SampleRow 7} (h : row ∈ w150D7Samples0002) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0002.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0002, List.all_append, Bool.and_self,
      w150D7Samples0002Chunk01_third, w150D7Samples0002Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0002_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0002) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0002.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0002, List.all_append, Bool.and_self,
      w150D7Samples0002Chunk01_fourth, w150D7Samples0002Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0002_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0002) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0002.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0002, List.all_append, Bool.and_self,
      w150D7Samples0002Chunk01_fifth, w150D7Samples0002Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
