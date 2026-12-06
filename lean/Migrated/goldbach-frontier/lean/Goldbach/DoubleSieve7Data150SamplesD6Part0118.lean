import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0508Chunk01 : List (SampleRow 6) := [
  ⟨⟨![18640, 19664, 21712, 25288, 25616, 25880], 38⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨0, 88538550⟩, ⟨80000080, 0⟩, ⟨103181572, 0⟩⟩⟩]

theorem w150D6Samples0508Chunk01_first : w150D6Samples0508Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0508Chunk01_second : w150D6Samples0508Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0508Chunk01_third : w150D6Samples0508Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0508Chunk01_fourth : w150D6Samples0508Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0508Chunk01_fifth : w150D6Samples0508Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0508 : List (SampleRow 6) :=
  w150D6Samples0508Chunk01

theorem w150D6Samples0508_first {row : SampleRow 6} (h : row ∈ w150D6Samples0508) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0508.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0508, List.all_append, Bool.and_self,
      w150D6Samples0508Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0508_second {row : SampleRow 6} (h : row ∈ w150D6Samples0508) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0508.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0508, List.all_append, Bool.and_self,
      w150D6Samples0508Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0508_third {row : SampleRow 6} (h : row ∈ w150D6Samples0508) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0508.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0508, List.all_append, Bool.and_self,
      w150D6Samples0508Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0508_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0508) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0508.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0508, List.all_append, Bool.and_self,
      w150D6Samples0508Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0508_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0508) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0508.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0508, List.all_append, Bool.and_self,
      w150D6Samples0508Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0509Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4600, 4620, 6520, 6620, 6740, 6900], 10⟩, ⟨⟨0, 187538544⟩, ⟨0, 240000000⟩, ⟨0, 96077014⟩, ⟨339111192, 0⟩, ⟨416163196, 0⟩⟩⟩]

theorem w150D6Samples0509Chunk01_first : w150D6Samples0509Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0509Chunk01_second : w150D6Samples0509Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0509Chunk01_third : w150D6Samples0509Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0509Chunk01_fourth : w150D6Samples0509Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0509Chunk01_fifth : w150D6Samples0509Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0509 : List (SampleRow 6) :=
  w150D6Samples0509Chunk01

theorem w150D6Samples0509_first {row : SampleRow 6} (h : row ∈ w150D6Samples0509) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0509.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0509, List.all_append, Bool.and_self,
      w150D6Samples0509Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0509_second {row : SampleRow 6} (h : row ∈ w150D6Samples0509) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0509.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0509, List.all_append, Bool.and_self,
      w150D6Samples0509Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0509_third {row : SampleRow 6} (h : row ∈ w150D6Samples0509) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0509.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0509, List.all_append, Bool.and_self,
      w150D6Samples0509Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0509_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0509) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0509.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0509, List.all_append, Bool.and_self,
      w150D6Samples0509Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0509_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0509) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0509.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0509, List.all_append, Bool.and_self,
      w150D6Samples0509Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0510Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7328, 8272, 9776, 10592, 10784, 10848], 16⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 236307782⟩, ⟨328888968, 0⟩, ⟨419405718, 0⟩⟩⟩]

theorem w150D6Samples0510Chunk01_first : w150D6Samples0510Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0510Chunk01_second : w150D6Samples0510Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0510Chunk01_third : w150D6Samples0510Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0510Chunk01_fourth : w150D6Samples0510Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0510Chunk01_fifth : w150D6Samples0510Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0510 : List (SampleRow 6) :=
  w150D6Samples0510Chunk01

theorem w150D6Samples0510_first {row : SampleRow 6} (h : row ∈ w150D6Samples0510) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0510.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0510, List.all_append, Bool.and_self,
      w150D6Samples0510Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0510_second {row : SampleRow 6} (h : row ∈ w150D6Samples0510) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0510.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0510, List.all_append, Bool.and_self,
      w150D6Samples0510Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0510_third {row : SampleRow 6} (h : row ∈ w150D6Samples0510) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0510.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0510, List.all_append, Bool.and_self,
      w150D6Samples0510Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0510_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0510) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0510.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0510, List.all_append, Bool.and_self,
      w150D6Samples0510Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0510_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0510) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0510.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0510, List.all_append, Bool.and_self,
      w150D6Samples0510Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0511Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12864, 14378, 17022, 18576, 18864, 19096], 28⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 92923166⟩, ⟨190222302, 0⟩, ⟨261658068, 0⟩⟩⟩]

theorem w150D6Samples0511Chunk01_first : w150D6Samples0511Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0511Chunk01_second : w150D6Samples0511Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0511Chunk01_third : w150D6Samples0511Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0511Chunk01_fourth : w150D6Samples0511Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0511Chunk01_fifth : w150D6Samples0511Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0511 : List (SampleRow 6) :=
  w150D6Samples0511Chunk01

theorem w150D6Samples0511_first {row : SampleRow 6} (h : row ∈ w150D6Samples0511) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0511.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0511, List.all_append, Bool.and_self,
      w150D6Samples0511Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0511_second {row : SampleRow 6} (h : row ∈ w150D6Samples0511) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0511.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0511, List.all_append, Bool.and_self,
      w150D6Samples0511Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0511_third {row : SampleRow 6} (h : row ∈ w150D6Samples0511) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0511.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0511, List.all_append, Bool.and_self,
      w150D6Samples0511Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0511_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0511) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0511.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0511, List.all_append, Bool.and_self,
      w150D6Samples0511Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0511_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0511) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0511.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0511, List.all_append, Bool.and_self,
      w150D6Samples0511Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0512Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12944, 14338, 16982, 18656, 18880, 19000], 28⟩, ⟨⟨0, 190153928⟩, ⟨0, 240000000⟩, ⟨0, 89153934⟩, ⟨60666746, 0⟩, ⟨105167256, 0⟩⟩⟩]

theorem w150D6Samples0512Chunk01_first : w150D6Samples0512Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0512Chunk01_second : w150D6Samples0512Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0512Chunk01_third : w150D6Samples0512Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0512Chunk01_fourth : w150D6Samples0512Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0512Chunk01_fifth : w150D6Samples0512Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0512 : List (SampleRow 6) :=
  w150D6Samples0512Chunk01

theorem w150D6Samples0512_first {row : SampleRow 6} (h : row ∈ w150D6Samples0512) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0512.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0512, List.all_append, Bool.and_self,
      w150D6Samples0512Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0512_second {row : SampleRow 6} (h : row ∈ w150D6Samples0512) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0512.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0512, List.all_append, Bool.and_self,
      w150D6Samples0512Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0512_third {row : SampleRow 6} (h : row ∈ w150D6Samples0512) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0512.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0512, List.all_append, Bool.and_self,
      w150D6Samples0512Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0512_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0512) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0512.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0512, List.all_append, Bool.and_self,
      w150D6Samples0512Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0512_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0512) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0512.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0512, List.all_append, Bool.and_self,
      w150D6Samples0512Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
