import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0063Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5357, 5489, 6341, 6695, 7168, 8550], 11⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 77769324⟩, ⟨112444578, 0⟩, ⟨84702496, 0⟩⟩⟩]

theorem w150D6Samples0063Chunk01_first : w150D6Samples0063Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0063Chunk01_second : w150D6Samples0063Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0063Chunk01_third : w150D6Samples0063Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0063Chunk01_fourth : w150D6Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0063Chunk01_fifth : w150D6Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0063 : List (SampleRow 6) :=
  w150D6Samples0063Chunk01

theorem w150D6Samples0063_first {row : SampleRow 6} (h : row ∈ w150D6Samples0063) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0063.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0063, List.all_append, Bool.and_self,
      w150D6Samples0063Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0063_second {row : SampleRow 6} (h : row ∈ w150D6Samples0063) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0063.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0063, List.all_append, Bool.and_self,
      w150D6Samples0063Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0063_third {row : SampleRow 6} (h : row ∈ w150D6Samples0063) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0063.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0063, List.all_append, Bool.and_self,
      w150D6Samples0063Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0063_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0063) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0063.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0063, List.all_append, Bool.and_self,
      w150D6Samples0063Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0063_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0063) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0063.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0063, List.all_append, Bool.and_self,
      w150D6Samples0063Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0064Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5107, 5191, 5380, 5927, 6563, 7832], 10⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 76307786⟩, ⟨108666800, 0⟩, ⟨81637538, 0⟩⟩⟩]

theorem w150D6Samples0064Chunk01_first : w150D6Samples0064Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0064Chunk01_second : w150D6Samples0064Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0064Chunk01_third : w150D6Samples0064Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0064Chunk01_fourth : w150D6Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0064Chunk01_fifth : w150D6Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0064 : List (SampleRow 6) :=
  w150D6Samples0064Chunk01

theorem w150D6Samples0064_first {row : SampleRow 6} (h : row ∈ w150D6Samples0064) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0064.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0064, List.all_append, Bool.and_self,
      w150D6Samples0064Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0064_second {row : SampleRow 6} (h : row ∈ w150D6Samples0064) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0064.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0064, List.all_append, Bool.and_self,
      w150D6Samples0064Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0064_third {row : SampleRow 6} (h : row ∈ w150D6Samples0064) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0064.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0064, List.all_append, Bool.and_self,
      w150D6Samples0064Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0064_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0064) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0064.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0064, List.all_append, Bool.and_self,
      w150D6Samples0064Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0064_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0064) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0064.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0064, List.all_append, Bool.and_self,
      w150D6Samples0064Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0065Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8432, 8696, 9893, 10118, 10891, 13170], 17⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 67615478⟩, ⟨100444578, 0⟩, ⟨72690958, 0⟩⟩⟩]

theorem w150D6Samples0065Chunk01_first : w150D6Samples0065Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0065Chunk01_second : w150D6Samples0065Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0065Chunk01_third : w150D6Samples0065Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0065Chunk01_fourth : w150D6Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0065Chunk01_fifth : w150D6Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0065 : List (SampleRow 6) :=
  w150D6Samples0065Chunk01

theorem w150D6Samples0065_first {row : SampleRow 6} (h : row ∈ w150D6Samples0065) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0065.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0065, List.all_append, Bool.and_self,
      w150D6Samples0065Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0065_second {row : SampleRow 6} (h : row ∈ w150D6Samples0065) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0065.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0065, List.all_append, Bool.and_self,
      w150D6Samples0065Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0065_third {row : SampleRow 6} (h : row ∈ w150D6Samples0065) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0065.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0065, List.all_append, Bool.and_self,
      w150D6Samples0065Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0065_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0065) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0065.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0065, List.all_append, Bool.and_self,
      w150D6Samples0065Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0065_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0065) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0065.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0065, List.all_append, Bool.and_self,
      w150D6Samples0065Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0066Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10768, 11062, 11809, 12227, 13430, 16304], 21⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 66153940⟩, ⟨96666800, 0⟩, ⟨69626000, 0⟩⟩⟩]

theorem w150D6Samples0066Chunk01_first : w150D6Samples0066Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0066Chunk01_second : w150D6Samples0066Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0066Chunk01_third : w150D6Samples0066Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0066Chunk01_fourth : w150D6Samples0066Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0066Chunk01_fifth : w150D6Samples0066Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0066 : List (SampleRow 6) :=
  w150D6Samples0066Chunk01

theorem w150D6Samples0066_first {row : SampleRow 6} (h : row ∈ w150D6Samples0066) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0066.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0066, List.all_append, Bool.and_self,
      w150D6Samples0066Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0066_second {row : SampleRow 6} (h : row ∈ w150D6Samples0066) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0066.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0066, List.all_append, Bool.and_self,
      w150D6Samples0066Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0066_third {row : SampleRow 6} (h : row ∈ w150D6Samples0066) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0066.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0066, List.all_append, Bool.and_self,
      w150D6Samples0066Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0066_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0066) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0066.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0066, List.all_append, Bool.and_self,
      w150D6Samples0066Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0066_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0066) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0066.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0066, List.all_append, Bool.and_self,
      w150D6Samples0066Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0067Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6201, 6890, 7124, 8229, 8398, 9958], 13⟩, ⟨⟨0, 164461642⟩, ⟨0, 240000000⟩, ⟨0, 83846246⟩, ⟨102222358, 0⟩, ⟨91688394, 0⟩⟩⟩]

theorem w150D6Samples0067Chunk01_first : w150D6Samples0067Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0067Chunk01_second : w150D6Samples0067Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0067Chunk01_third : w150D6Samples0067Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0067Chunk01_fourth : w150D6Samples0067Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0067Chunk01_fifth : w150D6Samples0067Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0067 : List (SampleRow 6) :=
  w150D6Samples0067Chunk01

theorem w150D6Samples0067_first {row : SampleRow 6} (h : row ∈ w150D6Samples0067) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0067.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0067, List.all_append, Bool.and_self,
      w150D6Samples0067Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0067_second {row : SampleRow 6} (h : row ∈ w150D6Samples0067) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0067.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0067, List.all_append, Bool.and_self,
      w150D6Samples0067Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0067_third {row : SampleRow 6} (h : row ∈ w150D6Samples0067) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0067.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0067, List.all_append, Bool.and_self,
      w150D6Samples0067Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0067_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0067) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0067.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0067, List.all_append, Bool.and_self,
      w150D6Samples0067Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0067_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0067) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0067.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0067, List.all_append, Bool.and_self,
      w150D6Samples0067Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0068Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9657, 10337, 11198, 12453, 12913, 15442], 20⟩, ⟨⟨0, 164461642⟩, ⟨0, 240000000⟩, ⟨0, 82384708⟩, ⟨98444580, 0⟩, ⟨88623436, 0⟩⟩⟩]

theorem w150D6Samples0068Chunk01_first : w150D6Samples0068Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0068Chunk01_second : w150D6Samples0068Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0068Chunk01_third : w150D6Samples0068Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0068Chunk01_fourth : w150D6Samples0068Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0068Chunk01_fifth : w150D6Samples0068Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0068 : List (SampleRow 6) :=
  w150D6Samples0068Chunk01

theorem w150D6Samples0068_first {row : SampleRow 6} (h : row ∈ w150D6Samples0068) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0068.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0068, List.all_append, Bool.and_self,
      w150D6Samples0068Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0068_second {row : SampleRow 6} (h : row ∈ w150D6Samples0068) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0068.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0068, List.all_append, Bool.and_self,
      w150D6Samples0068Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0068_third {row : SampleRow 6} (h : row ∈ w150D6Samples0068) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0068.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0068, List.all_append, Bool.and_self,
      w150D6Samples0068Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0068_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0068) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0068.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0068, List.all_append, Bool.and_self,
      w150D6Samples0068Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0068_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0068) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0068.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0068, List.all_append, Bool.and_self,
      w150D6Samples0068Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
