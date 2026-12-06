import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0541Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10884, 11286, 12090, 15496, 15952, 17092], 23⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 102153926⟩, ⟨92000120, 0⟩, ⟨117188836, 0⟩⟩⟩]

theorem w150D6Samples0541Chunk01_first : w150D6Samples0541Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0541Chunk01_second : w150D6Samples0541Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0541Chunk01_third : w150D6Samples0541Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0541Chunk01_fourth : w150D6Samples0541Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0541Chunk01_fifth : w150D6Samples0541Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0541 : List (SampleRow 6) :=
  w150D6Samples0541Chunk01

theorem w150D6Samples0541_first {row : SampleRow 6} (h : row ∈ w150D6Samples0541) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0541.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0541, List.all_append, Bool.and_self,
      w150D6Samples0541Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0541_second {row : SampleRow 6} (h : row ∈ w150D6Samples0541) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0541.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0541, List.all_append, Bool.and_self,
      w150D6Samples0541Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0541_third {row : SampleRow 6} (h : row ∈ w150D6Samples0541) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0541.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0541, List.all_append, Bool.and_self,
      w150D6Samples0541Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0541_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0541) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0541.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0541, List.all_append, Bool.and_self,
      w150D6Samples0541Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0541_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0541) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0541.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0541, List.all_append, Bool.and_self,
      w150D6Samples0541Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0542Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6804, 7208, 8016, 9420, 9470, 9482], 14⟩, ⟨⟨0, 57077006⟩, ⟨0, 116000000⟩, ⟨29076844, 0⟩, ⟨0, 53333214⟩, ⟨108715760, 0⟩⟩⟩]

theorem w150D6Samples0542Chunk01_first : w150D6Samples0542Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0542Chunk01_second : w150D6Samples0542Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0542Chunk01_third : w150D6Samples0542Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0542Chunk01_fourth : w150D6Samples0542Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0542Chunk01_fifth : w150D6Samples0542Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0542 : List (SampleRow 6) :=
  w150D6Samples0542Chunk01

theorem w150D6Samples0542_first {row : SampleRow 6} (h : row ∈ w150D6Samples0542) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0542.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0542, List.all_append, Bool.and_self,
      w150D6Samples0542Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0542_second {row : SampleRow 6} (h : row ∈ w150D6Samples0542) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0542.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0542, List.all_append, Bool.and_self,
      w150D6Samples0542Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0542_third {row : SampleRow 6} (h : row ∈ w150D6Samples0542) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0542.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0542, List.all_append, Bool.and_self,
      w150D6Samples0542Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0542_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0542) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0542.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0542, List.all_append, Bool.and_self,
      w150D6Samples0542Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0542_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0542) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0542.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0542, List.all_append, Bool.and_self,
      w150D6Samples0542Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0543Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4568, 5080, 6088, 6728, 6764, 6772], 10⟩, ⟨⟨0, 59692390⟩, ⟨0, 116000000⟩, ⟨31076844, 0⟩, ⟨0, 65333214⟩, ⟨109226872, 0⟩⟩⟩]

theorem w150D6Samples0543Chunk01_first : w150D6Samples0543Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0543Chunk01_second : w150D6Samples0543Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0543Chunk01_third : w150D6Samples0543Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0543Chunk01_fourth : w150D6Samples0543Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0543Chunk01_fifth : w150D6Samples0543Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0543Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2742, 2746, 3956, 4036, 4058, 4062], 6⟩, ⟨⟨0, 62307774⟩, ⟨0, 116000000⟩, ⟨33076844, 0⟩, ⟨0, 77333214⟩, ⟨109737984, 0⟩⟩⟩]

theorem w150D6Samples0543Chunk02_first : w150D6Samples0543Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0543Chunk02_second : w150D6Samples0543Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0543Chunk02_third : w150D6Samples0543Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0543Chunk02_fourth : w150D6Samples0543Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0543Chunk02_fifth : w150D6Samples0543Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0543 : List (SampleRow 6) :=
  w150D6Samples0543Chunk01 ++ w150D6Samples0543Chunk02

theorem w150D6Samples0543_first {row : SampleRow 6} (h : row ∈ w150D6Samples0543) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0543.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0543, List.all_append, Bool.and_self,
      w150D6Samples0543Chunk01_first, w150D6Samples0543Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0543_second {row : SampleRow 6} (h : row ∈ w150D6Samples0543) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0543.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0543, List.all_append, Bool.and_self,
      w150D6Samples0543Chunk01_second, w150D6Samples0543Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0543_third {row : SampleRow 6} (h : row ∈ w150D6Samples0543) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0543.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0543, List.all_append, Bool.and_self,
      w150D6Samples0543Chunk01_third, w150D6Samples0543Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0543_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0543) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0543.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0543, List.all_append, Bool.and_self,
      w150D6Samples0543Chunk01_fourth, w150D6Samples0543Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0543_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0543) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0543.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0543, List.all_append, Bool.and_self,
      w150D6Samples0543Chunk01_fifth, w150D6Samples0543Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0544Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6576, 6672, 6864, 9436, 9656, 11196], 14⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 105615472⟩, ⟨78000106, 0⟩, ⟨112304644, 0⟩⟩⟩]

theorem w150D6Samples0544Chunk01_first : w150D6Samples0544Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0544Chunk01_second : w150D6Samples0544Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0544Chunk01_third : w150D6Samples0544Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0544Chunk01_fourth : w150D6Samples0544Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0544Chunk01_fifth : w150D6Samples0544Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0544Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5634, 5783, 6081, 8227, 8423, 9052], 12⟩, ⟨⟨0, 188000084⟩, ⟨0, 240000000⟩, ⟨0, 105615458⟩, ⟨92000124, 0⟩, ⟨105615358, 0⟩⟩⟩]

theorem w150D6Samples0544Chunk02_first : w150D6Samples0544Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0544Chunk02_second : w150D6Samples0544Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0544Chunk02_third : w150D6Samples0544Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0544Chunk02_fourth : w150D6Samples0544Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0544Chunk02_fifth : w150D6Samples0544Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0544 : List (SampleRow 6) :=
  w150D6Samples0544Chunk01 ++ w150D6Samples0544Chunk02

theorem w150D6Samples0544_first {row : SampleRow 6} (h : row ∈ w150D6Samples0544) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0544.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0544, List.all_append, Bool.and_self,
      w150D6Samples0544Chunk01_first, w150D6Samples0544Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0544_second {row : SampleRow 6} (h : row ∈ w150D6Samples0544) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0544.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0544, List.all_append, Bool.and_self,
      w150D6Samples0544Chunk01_second, w150D6Samples0544Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0544_third {row : SampleRow 6} (h : row ∈ w150D6Samples0544) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0544.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0544, List.all_append, Bool.and_self,
      w150D6Samples0544Chunk01_third, w150D6Samples0544Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0544_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0544) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0544.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0544, List.all_append, Bool.and_self,
      w150D6Samples0544Chunk01_fourth, w150D6Samples0544Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0544_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0544) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0544.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0544, List.all_append, Bool.and_self,
      w150D6Samples0544Chunk01_fifth, w150D6Samples0544Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
