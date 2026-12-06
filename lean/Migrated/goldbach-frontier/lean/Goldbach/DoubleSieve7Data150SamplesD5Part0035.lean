import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0179Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6705, 7515, 8552, 9872, 10556], 12⟩, ⟨⟨4615350, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨45333368, 0⟩, ⟨16641018, 0⟩⟩⟩,
  ⟨⟨![8373, 9831, 11712, 13622, 14062], 16⟩, ⟨⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 34⟩, ⟨37333368, 0⟩, ⟨4974352, 0⟩⟩⟩]

theorem w150D5Samples0179Chunk01_first : w150D5Samples0179Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0179Chunk01_second : w150D5Samples0179Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0179Chunk01_third : w150D5Samples0179Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0179Chunk01_fourth : w150D5Samples0179Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0179Chunk01_fifth : w150D5Samples0179Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0179 : List (SampleRow 5) :=
  w150D5Samples0179Chunk01

theorem w150D5Samples0179_first {row : SampleRow 5} (h : row ∈ w150D5Samples0179) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0179.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0179, List.all_append, Bool.and_self,
      w150D5Samples0179Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0179_second {row : SampleRow 5} (h : row ∈ w150D5Samples0179) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0179.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0179, List.all_append, Bool.and_self,
      w150D5Samples0179Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0179_third {row : SampleRow 5} (h : row ∈ w150D5Samples0179) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0179.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0179, List.all_append, Bool.and_self,
      w150D5Samples0179Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0179_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0179) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0179.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0179, List.all_append, Bool.and_self,
      w150D5Samples0179Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0179_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0179) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0179.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0179, List.all_append, Bool.and_self,
      w150D5Samples0179Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0180Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5982, 7002, 9024, 10320, 10872], 12⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307720⟩, ⟨21333368, 0⟩, ⟨5861104, 0⟩⟩⟩,
  ⟨⟨![7951, 9261, 11508, 14344, 14536], 16⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 1000026⟩, ⟨27777812, 0⟩, ⟨15541446, 0⟩⟩⟩]

theorem w150D5Samples0180Chunk01_first : w150D5Samples0180Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0180Chunk01_second : w150D5Samples0180Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0180Chunk01_third : w150D5Samples0180Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0180Chunk01_fourth : w150D5Samples0180Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0180Chunk01_fifth : w150D5Samples0180Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0180 : List (SampleRow 5) :=
  w150D5Samples0180Chunk01

theorem w150D5Samples0180_first {row : SampleRow 5} (h : row ∈ w150D5Samples0180) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0180.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0180, List.all_append, Bool.and_self,
      w150D5Samples0180Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0180_second {row : SampleRow 5} (h : row ∈ w150D5Samples0180) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0180.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0180, List.all_append, Bool.and_self,
      w150D5Samples0180Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0180_third {row : SampleRow 5} (h : row ∈ w150D5Samples0180) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0180.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0180, List.all_append, Bool.and_self,
      w150D5Samples0180Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0180_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0180) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0180.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0180, List.all_append, Bool.and_self,
      w150D5Samples0180Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0180_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0180) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0180.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0180, List.all_append, Bool.and_self,
      w150D5Samples0180Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0181Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8520, 9880, 11272, 13424, 14504], 16⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 9538488⟩, ⟨21333368, 0⟩, ⟨16641018, 0⟩⟩⟩,
  ⟨⟨![4080, 4880, 5424, 7136, 7280], 8⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 8230794⟩, ⟨27777812, 0⟩, ⟨26321360, 0⟩⟩⟩]

theorem w150D5Samples0181Chunk01_first : w150D5Samples0181Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0181Chunk01_second : w150D5Samples0181Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0181Chunk01_third : w150D5Samples0181Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0181Chunk01_fourth : w150D5Samples0181Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0181Chunk01_fifth : w150D5Samples0181Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0181 : List (SampleRow 5) :=
  w150D5Samples0181Chunk01

theorem w150D5Samples0181_first {row : SampleRow 5} (h : row ∈ w150D5Samples0181) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0181.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0181, List.all_append, Bool.and_self,
      w150D5Samples0181Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0181_second {row : SampleRow 5} (h : row ∈ w150D5Samples0181) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0181.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0181, List.all_append, Bool.and_self,
      w150D5Samples0181Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0181_third {row : SampleRow 5} (h : row ∈ w150D5Samples0181) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0181.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0181, List.all_append, Bool.and_self,
      w150D5Samples0181Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0181_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0181) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0181.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0181, List.all_append, Bool.and_self,
      w150D5Samples0181Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0181_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0181) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0181.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0181, List.all_append, Bool.and_self,
      w150D5Samples0181Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0182Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8172, 9764, 11508, 13700, 14456], 16⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨21333368, 0⟩, ⟨4974352, 0⟩⟩⟩]

theorem w150D5Samples0182Chunk01_first : w150D5Samples0182Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0182Chunk01_second : w150D5Samples0182Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0182Chunk01_third : w150D5Samples0182Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0182Chunk01_fourth : w150D5Samples0182Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0182Chunk01_fifth : w150D5Samples0182Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0182 : List (SampleRow 5) :=
  w150D5Samples0182Chunk01

theorem w150D5Samples0182_first {row : SampleRow 5} (h : row ∈ w150D5Samples0182) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0182.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0182, List.all_append, Bool.and_self,
      w150D5Samples0182Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0182_second {row : SampleRow 5} (h : row ∈ w150D5Samples0182) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0182.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0182, List.all_append, Bool.and_self,
      w150D5Samples0182Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0182_third {row : SampleRow 5} (h : row ∈ w150D5Samples0182) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0182.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0182, List.all_append, Bool.and_self,
      w150D5Samples0182Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0182_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0182) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0182.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0182, List.all_append, Bool.and_self,
      w150D5Samples0182Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0182_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0182) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0182.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0182, List.all_append, Bool.and_self,
      w150D5Samples0182Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0183Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6108, 7316, 8144, 10760, 10872], 12⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨1307666, 0⟩, ⟨27777812, 0⟩, ⟨14654694, 0⟩⟩⟩,
  ⟨⟨![3549, 4059, 5196, 5706, 6690], 7⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 11846180⟩, ⟨21333368, 0⟩, ⟨17527770, 0⟩⟩⟩,
  ⟨⟨![5070, 5682, 7004, 8512, 9732], 10⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 10538486⟩, ⟨27777812, 0⟩, ⟨27208112, 0⟩⟩⟩]

theorem w150D5Samples0183Chunk01_first : w150D5Samples0183Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0183Chunk01_second : w150D5Samples0183Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0183Chunk01_third : w150D5Samples0183Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0183Chunk01_fourth : w150D5Samples0183Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0183Chunk01_fifth : w150D5Samples0183Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0183 : List (SampleRow 5) :=
  w150D5Samples0183Chunk01

theorem w150D5Samples0183_first {row : SampleRow 5} (h : row ∈ w150D5Samples0183) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0183.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0183, List.all_append, Bool.and_self,
      w150D5Samples0183Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0183_second {row : SampleRow 5} (h : row ∈ w150D5Samples0183) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0183.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0183, List.all_append, Bool.and_self,
      w150D5Samples0183Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0183_third {row : SampleRow 5} (h : row ∈ w150D5Samples0183) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0183.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0183, List.all_append, Bool.and_self,
      w150D5Samples0183Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0183_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0183) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0183.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0183, List.all_append, Bool.and_self,
      w150D5Samples0183Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0183_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0183) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0183.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0183, List.all_append, Bool.and_self,
      w150D5Samples0183Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0184Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3954, 4566, 6084, 6696, 7500], 8⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307720⟩, ⟨21333368, 0⟩, ⟨5861104, 0⟩⟩⟩,
  ⟨⟨![9215, 10317, 13838, 16796, 18234], 19⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 1000026⟩, ⟨27777812, 0⟩, ⟨15541446, 0⟩⟩⟩]

theorem w150D5Samples0184Chunk01_first : w150D5Samples0184Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0184Chunk01_second : w150D5Samples0184Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0184Chunk01_third : w150D5Samples0184Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0184Chunk01_fourth : w150D5Samples0184Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0184Chunk01_fifth : w150D5Samples0184Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0184 : List (SampleRow 5) :=
  w150D5Samples0184Chunk01

theorem w150D5Samples0184_first {row : SampleRow 5} (h : row ∈ w150D5Samples0184) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0184.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0184, List.all_append, Bool.and_self,
      w150D5Samples0184Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0184_second {row : SampleRow 5} (h : row ∈ w150D5Samples0184) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0184.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0184, List.all_append, Bool.and_self,
      w150D5Samples0184Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0184_third {row : SampleRow 5} (h : row ∈ w150D5Samples0184) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0184.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0184, List.all_append, Bool.and_self,
      w150D5Samples0184Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0184_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0184) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0184.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0184, List.all_append, Bool.and_self,
      w150D5Samples0184Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0184_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0184) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0184.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0184, List.all_append, Bool.and_self,
      w150D5Samples0184Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
