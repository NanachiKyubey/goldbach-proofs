import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0269Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8880, 9008, 9040, 9168, 10656, 10848], 16⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 94615472⟩, ⟨23555652, 0⟩, ⟨101630720, 0⟩⟩⟩]

theorem w150D6Samples0269Chunk01_first : w150D6Samples0269Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0269Chunk01_second : w150D6Samples0269Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0269Chunk01_third : w150D6Samples0269Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0269Chunk01_fourth : w150D6Samples0269Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0269Chunk01_fifth : w150D6Samples0269Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0269 : List (SampleRow 6) :=
  w150D6Samples0269Chunk01

theorem w150D6Samples0269_first {row : SampleRow 6} (h : row ∈ w150D6Samples0269) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0269.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0269, List.all_append, Bool.and_self,
      w150D6Samples0269Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0269_second {row : SampleRow 6} (h : row ∈ w150D6Samples0269) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0269.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0269, List.all_append, Bool.and_self,
      w150D6Samples0269Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0269_third {row : SampleRow 6} (h : row ∈ w150D6Samples0269) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0269.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0269, List.all_append, Bool.and_self,
      w150D6Samples0269Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0269_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0269) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0269.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0269, List.all_append, Bool.and_self,
      w150D6Samples0269Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0269_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0269) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0269.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0269, List.all_append, Bool.and_self,
      w150D6Samples0269Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0270Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5580, 5596, 5612, 5776, 6660, 6776], 10⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 95461626⟩, ⟨30000096, 0⟩, ⟨105112130, 0⟩⟩⟩]

theorem w150D6Samples0270Chunk01_first : w150D6Samples0270Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0270Chunk01_second : w150D6Samples0270Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0270Chunk01_third : w150D6Samples0270Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0270Chunk01_fourth : w150D6Samples0270Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0270Chunk01_fifth : w150D6Samples0270Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0270 : List (SampleRow 6) :=
  w150D6Samples0270Chunk01

theorem w150D6Samples0270_first {row : SampleRow 6} (h : row ∈ w150D6Samples0270) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0270.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0270, List.all_append, Bool.and_self,
      w150D6Samples0270Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0270_second {row : SampleRow 6} (h : row ∈ w150D6Samples0270) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0270.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0270, List.all_append, Bool.and_self,
      w150D6Samples0270Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0270_third {row : SampleRow 6} (h : row ∈ w150D6Samples0270) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0270.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0270, List.all_append, Bool.and_self,
      w150D6Samples0270Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0270_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0270) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0270.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0270, List.all_append, Bool.and_self,
      w150D6Samples0270Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0270_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0270) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0270.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0270, List.all_append, Bool.and_self,
      w150D6Samples0270Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0271Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10030, 10106, 10192, 10268, 11988, 12216], 18⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 93769318⟩, ⟨17111208, 0⟩, ⟨98149310, 0⟩⟩⟩]

theorem w150D6Samples0271Chunk01_first : w150D6Samples0271Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0271Chunk01_second : w150D6Samples0271Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0271Chunk01_third : w150D6Samples0271Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0271Chunk01_fourth : w150D6Samples0271Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0271Chunk01_fifth : w150D6Samples0271Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0271 : List (SampleRow 6) :=
  w150D6Samples0271Chunk01

theorem w150D6Samples0271_first {row : SampleRow 6} (h : row ∈ w150D6Samples0271) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0271.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0271, List.all_append, Bool.and_self,
      w150D6Samples0271Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0271_second {row : SampleRow 6} (h : row ∈ w150D6Samples0271) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0271.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0271, List.all_append, Bool.and_self,
      w150D6Samples0271Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0271_third {row : SampleRow 6} (h : row ∈ w150D6Samples0271) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0271.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0271, List.all_append, Bool.and_self,
      w150D6Samples0271Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0271_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0271) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0271.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0271, List.all_append, Bool.and_self,
      w150D6Samples0271Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0271_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0271) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0271.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0271, List.all_append, Bool.and_self,
      w150D6Samples0271Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0272Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8937, 8993, 9021, 9077, 10656, 10916], 16⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 92923164⟩, ⟨10666764, 0⟩, ⟨94667900, 0⟩⟩⟩]

theorem w150D6Samples0272Chunk01_first : w150D6Samples0272Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0272Chunk01_second : w150D6Samples0272Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0272Chunk01_third : w150D6Samples0272Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0272Chunk01_fourth : w150D6Samples0272Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0272Chunk01_fifth : w150D6Samples0272Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0272 : List (SampleRow 6) :=
  w150D6Samples0272Chunk01

theorem w150D6Samples0272_first {row : SampleRow 6} (h : row ∈ w150D6Samples0272) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0272.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0272, List.all_append, Bool.and_self,
      w150D6Samples0272Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0272_second {row : SampleRow 6} (h : row ∈ w150D6Samples0272) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0272.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0272, List.all_append, Bool.and_self,
      w150D6Samples0272Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0272_third {row : SampleRow 6} (h : row ∈ w150D6Samples0272) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0272.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0272, List.all_append, Bool.and_self,
      w150D6Samples0272Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0272_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0272) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0272.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0272, List.all_append, Bool.and_self,
      w150D6Samples0272Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0272_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0272) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0272.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0272, List.all_append, Bool.and_self,
      w150D6Samples0272Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0273Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6100, 6524, 6800, 7352, 8640, 11384], 13⟩, ⟨⟨0, 165384714⟩, ⟨0, 240000000⟩, ⟨0, 93846256⟩, ⟨162666740, 0⟩, ⟨94976230, 0⟩⟩⟩]

theorem w150D6Samples0273Chunk01_first : w150D6Samples0273Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0273Chunk01_second : w150D6Samples0273Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0273Chunk01_third : w150D6Samples0273Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0273Chunk01_fourth : w150D6Samples0273Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0273Chunk01_fifth : w150D6Samples0273Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0273 : List (SampleRow 6) :=
  w150D6Samples0273Chunk01

theorem w150D6Samples0273_first {row : SampleRow 6} (h : row ∈ w150D6Samples0273) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0273.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0273, List.all_append, Bool.and_self,
      w150D6Samples0273Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0273_second {row : SampleRow 6} (h : row ∈ w150D6Samples0273) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0273.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0273, List.all_append, Bool.and_self,
      w150D6Samples0273Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0273_third {row : SampleRow 6} (h : row ∈ w150D6Samples0273) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0273.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0273, List.all_append, Bool.and_self,
      w150D6Samples0273Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0273_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0273) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0273.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0273, List.all_append, Bool.and_self,
      w150D6Samples0273Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0273_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0273) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0273.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0273, List.all_append, Bool.and_self,
      w150D6Samples0273Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0274Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4837, 4961, 5147, 5519, 6660, 8876], 10⟩, ⟨⟨0, 165846254⟩, ⟨0, 240000000⟩, ⟨0, 104000102⟩, ⟨180000074, 0⟩, ⟨103999948, 0⟩⟩⟩]

theorem w150D6Samples0274Chunk01_first : w150D6Samples0274Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0274Chunk01_second : w150D6Samples0274Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0274Chunk01_third : w150D6Samples0274Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0274Chunk01_fourth : w150D6Samples0274Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0274Chunk01_fifth : w150D6Samples0274Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0274 : List (SampleRow 6) :=
  w150D6Samples0274Chunk01

theorem w150D6Samples0274_first {row : SampleRow 6} (h : row ∈ w150D6Samples0274) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0274.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0274, List.all_append, Bool.and_self,
      w150D6Samples0274Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0274_second {row : SampleRow 6} (h : row ∈ w150D6Samples0274) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0274.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0274, List.all_append, Bool.and_self,
      w150D6Samples0274Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0274_third {row : SampleRow 6} (h : row ∈ w150D6Samples0274) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0274.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0274, List.all_append, Bool.and_self,
      w150D6Samples0274Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0274_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0274) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0274.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0274, List.all_append, Bool.and_self,
      w150D6Samples0274Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0274_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0274) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0274.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0274, List.all_append, Bool.and_self,
      w150D6Samples0274Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
