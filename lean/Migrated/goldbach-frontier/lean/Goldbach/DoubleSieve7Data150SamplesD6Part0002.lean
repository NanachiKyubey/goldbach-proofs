import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0004Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7220, 8044, 8284, 8752, 9010, 9090], 14⟩, ⟨⟨0, 174461648⟩, ⟨0, 240000000⟩, ⟨0, 93846254⟩, ⟨64000138, 0⟩, ⟨99487098, 0⟩⟩⟩]

theorem w150D6Samples0004Chunk01_first : w150D6Samples0004Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0004Chunk01_second : w150D6Samples0004Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0004Chunk01_third : w150D6Samples0004Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0004Chunk01_fourth : w150D6Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0004Chunk01_fifth : w150D6Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0004Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5240, 5722, 5854, 6325, 6391, 6468], 10⟩, ⟨⟨0, 174461648⟩, ⟨0, 240000000⟩, ⟨0, 93846254⟩, ⟨64000138, 0⟩, ⟨99487098, 0⟩⟩⟩]

theorem w150D6Samples0004Chunk02_first : w150D6Samples0004Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0004Chunk02_second : w150D6Samples0004Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0004Chunk02_third : w150D6Samples0004Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0004Chunk02_fourth : w150D6Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0004Chunk02_fifth : w150D6Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0004 : List (SampleRow 6) :=
  w150D6Samples0004Chunk01 ++ w150D6Samples0004Chunk02

theorem w150D6Samples0004_first {row : SampleRow 6} (h : row ∈ w150D6Samples0004) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0004.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0004, List.all_append, Bool.and_self,
      w150D6Samples0004Chunk01_first, w150D6Samples0004Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0004_second {row : SampleRow 6} (h : row ∈ w150D6Samples0004) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0004.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0004, List.all_append, Bool.and_self,
      w150D6Samples0004Chunk01_second, w150D6Samples0004Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0004_third {row : SampleRow 6} (h : row ∈ w150D6Samples0004) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0004.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0004, List.all_append, Bool.and_self,
      w150D6Samples0004Chunk01_third, w150D6Samples0004Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0004_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0004) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0004.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0004, List.all_append, Bool.and_self,
      w150D6Samples0004Chunk01_fourth, w150D6Samples0004Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0004_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0004) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0004.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0004, List.all_append, Bool.and_self,
      w150D6Samples0004Chunk01_fifth, w150D6Samples0004Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0005Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7398, 7866, 8106, 8910, 9030, 9090], 14⟩, ⟨⟨0, 174461648⟩, ⟨0, 240000000⟩, ⟨0, 93846254⟩, ⟨64000138, 0⟩, ⟨99487098, 0⟩⟩⟩]

theorem w150D6Samples0005Chunk01_first : w150D6Samples0005Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0005Chunk01_second : w150D6Samples0005Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0005Chunk01_third : w150D6Samples0005Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0005Chunk01_fourth : w150D6Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0005Chunk01_fifth : w150D6Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0005 : List (SampleRow 6) :=
  w150D6Samples0005Chunk01

theorem w150D6Samples0005_first {row : SampleRow 6} (h : row ∈ w150D6Samples0005) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0005.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0005, List.all_append, Bool.and_self,
      w150D6Samples0005Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0005_second {row : SampleRow 6} (h : row ∈ w150D6Samples0005) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0005.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0005, List.all_append, Bool.and_self,
      w150D6Samples0005Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0005_third {row : SampleRow 6} (h : row ∈ w150D6Samples0005) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0005.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0005, List.all_append, Bool.and_self,
      w150D6Samples0005Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0005_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0005) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0005.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0005, List.all_append, Bool.and_self,
      w150D6Samples0005Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0005_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0005) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0005.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0005, List.all_append, Bool.and_self,
      w150D6Samples0005Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0006Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8209, 9095, 9758, 10058, 10148, 10332], 16⟩, ⟨⟨0, 184923184⟩, ⟨0, 240000000⟩, ⟨0, 103077022⟩, ⟨45333474, 0⟩, ⟨105897354, 0⟩⟩⟩]

theorem w150D6Samples0006Chunk01_first : w150D6Samples0006Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0006Chunk01_second : w150D6Samples0006Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0006Chunk01_third : w150D6Samples0006Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0006Chunk01_fourth : w150D6Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0006Chunk01_fifth : w150D6Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0006 : List (SampleRow 6) :=
  w150D6Samples0006Chunk01

theorem w150D6Samples0006_first {row : SampleRow 6} (h : row ∈ w150D6Samples0006) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0006.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0006, List.all_append, Bool.and_self,
      w150D6Samples0006Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0006_second {row : SampleRow 6} (h : row ∈ w150D6Samples0006) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0006.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0006, List.all_append, Bool.and_self,
      w150D6Samples0006Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0006_third {row : SampleRow 6} (h : row ∈ w150D6Samples0006) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0006.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0006, List.all_append, Bool.and_self,
      w150D6Samples0006Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0006_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0006) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0006.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0006, List.all_append, Bool.and_self,
      w150D6Samples0006Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0006_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0006) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0006.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0006, List.all_append, Bool.and_self,
      w150D6Samples0006Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0007Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8388, 9072, 9603, 9927, 10239, 10371], 16⟩, ⟨⟨0, 184923184⟩, ⟨0, 240000000⟩, ⟨0, 103077022⟩, ⟨45333474, 0⟩, ⟨105897354, 0⟩⟩⟩]

theorem w150D6Samples0007Chunk01_first : w150D6Samples0007Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0007Chunk01_second : w150D6Samples0007Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0007Chunk01_third : w150D6Samples0007Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0007Chunk01_fourth : w150D6Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0007Chunk01_fifth : w150D6Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0007 : List (SampleRow 6) :=
  w150D6Samples0007Chunk01

theorem w150D6Samples0007_first {row : SampleRow 6} (h : row ∈ w150D6Samples0007) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0007.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0007, List.all_append, Bool.and_self,
      w150D6Samples0007Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0007_second {row : SampleRow 6} (h : row ∈ w150D6Samples0007) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0007.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0007, List.all_append, Bool.and_self,
      w150D6Samples0007Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0007_third {row : SampleRow 6} (h : row ∈ w150D6Samples0007) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0007.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0007, List.all_append, Bool.and_self,
      w150D6Samples0007Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0007_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0007) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0007.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0007, List.all_append, Bool.and_self,
      w150D6Samples0007Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0007_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0007) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0007.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0007, List.all_append, Bool.and_self,
      w150D6Samples0007Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0008Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7446, 7890, 8337, 8757, 8901, 9069], 14⟩, ⟨⟨0, 184923184⟩, ⟨0, 240000000⟩, ⟨0, 103077022⟩, ⟨45333474, 0⟩, ⟨105897354, 0⟩⟩⟩]

theorem w150D6Samples0008Chunk01_first : w150D6Samples0008Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0008Chunk01_second : w150D6Samples0008Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0008Chunk01_third : w150D6Samples0008Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0008Chunk01_fourth : w150D6Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0008Chunk01_fifth : w150D6Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0008 : List (SampleRow 6) :=
  w150D6Samples0008Chunk01

theorem w150D6Samples0008_first {row : SampleRow 6} (h : row ∈ w150D6Samples0008) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0008.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0008, List.all_append, Bool.and_self,
      w150D6Samples0008Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0008_second {row : SampleRow 6} (h : row ∈ w150D6Samples0008) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0008.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0008, List.all_append, Bool.and_self,
      w150D6Samples0008Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0008_third {row : SampleRow 6} (h : row ∈ w150D6Samples0008) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0008.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0008, List.all_append, Bool.and_self,
      w150D6Samples0008Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0008_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0008) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0008.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0008, List.all_append, Bool.and_self,
      w150D6Samples0008Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0008_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0008) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0008.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0008, List.all_append, Bool.and_self,
      w150D6Samples0008Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
