import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0229Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8928, 8968, 9008, 9256, 10656, 10784], 16⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨10666744, 0⟩, ⟨112072364, 0⟩⟩⟩]

theorem w150D6Samples0229Chunk01_first : w150D6Samples0229Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0229Chunk01_second : w150D6Samples0229Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0229Chunk01_third : w150D6Samples0229Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0229Chunk01_fourth : w150D6Samples0229Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0229Chunk01_fifth : w150D6Samples0229Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0229 : List (SampleRow 6) :=
  w150D6Samples0229Chunk01

theorem w150D6Samples0229_first {row : SampleRow 6} (h : row ∈ w150D6Samples0229) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0229.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0229, List.all_append, Bool.and_self,
      w150D6Samples0229Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0229_second {row : SampleRow 6} (h : row ∈ w150D6Samples0229) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0229.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0229, List.all_append, Bool.and_self,
      w150D6Samples0229Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0229_third {row : SampleRow 6} (h : row ∈ w150D6Samples0229) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0229.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0229, List.all_append, Bool.and_self,
      w150D6Samples0229Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0229_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0229) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0229.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0229, List.all_append, Bool.and_self,
      w150D6Samples0229Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0229_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0229) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0229.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0229, List.all_append, Bool.and_self,
      w150D6Samples0229Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0230Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11176, 11240, 11368, 11432, 13296, 13488], 20⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨10666744, 0⟩, ⟨109700144, 0⟩⟩⟩]

theorem w150D6Samples0230Chunk01_first : w150D6Samples0230Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0230Chunk01_second : w150D6Samples0230Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0230Chunk01_third : w150D6Samples0230Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0230Chunk01_fourth : w150D6Samples0230Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0230Chunk01_fifth : w150D6Samples0230Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0230 : List (SampleRow 6) :=
  w150D6Samples0230Chunk01

theorem w150D6Samples0230_first {row : SampleRow 6} (h : row ∈ w150D6Samples0230) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0230.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0230, List.all_append, Bool.and_self,
      w150D6Samples0230Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0230_second {row : SampleRow 6} (h : row ∈ w150D6Samples0230) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0230.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0230, List.all_append, Bool.and_self,
      w150D6Samples0230Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0230_third {row : SampleRow 6} (h : row ∈ w150D6Samples0230) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0230.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0230, List.all_append, Bool.and_self,
      w150D6Samples0230Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0230_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0230) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0230.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0230, List.all_append, Bool.and_self,
      w150D6Samples0230Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0230_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0230) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0230.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0230, List.all_append, Bool.and_self,
      w150D6Samples0230Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0231Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7308, 7340, 7356, 7388, 8640, 8768], 13⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨10666744, 0⟩, ⟨108514034, 0⟩⟩⟩]

theorem w150D6Samples0231Chunk01_first : w150D6Samples0231Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0231Chunk01_second : w150D6Samples0231Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0231Chunk01_third : w150D6Samples0231Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0231Chunk01_fourth : w150D6Samples0231Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0231Chunk01_fifth : w150D6Samples0231Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0231 : List (SampleRow 6) :=
  w150D6Samples0231Chunk01

theorem w150D6Samples0231_first {row : SampleRow 6} (h : row ∈ w150D6Samples0231) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0231.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0231, List.all_append, Bool.and_self,
      w150D6Samples0231Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0231_second {row : SampleRow 6} (h : row ∈ w150D6Samples0231) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0231.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0231, List.all_append, Bool.and_self,
      w150D6Samples0231Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0231_third {row : SampleRow 6} (h : row ∈ w150D6Samples0231) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0231.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0231, List.all_append, Bool.and_self,
      w150D6Samples0231Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0231_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0231) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0231.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0231, List.all_append, Bool.and_self,
      w150D6Samples0231Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0231_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0231) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0231.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0231, List.all_append, Bool.and_self,
      w150D6Samples0231Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0232Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5144, 5240, 5288, 5840, 6660, 7828], 10⟩, ⟨⟨0, 164461634⟩, ⟨0, 240000000⟩, ⟨0, 87384706⟩, ⟨122666760, 0⟩, ⟨87740338, 0⟩⟩⟩]

theorem w150D6Samples0232Chunk01_first : w150D6Samples0232Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0232Chunk01_second : w150D6Samples0232Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0232Chunk01_third : w150D6Samples0232Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0232Chunk01_fourth : w150D6Samples0232Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0232Chunk01_fifth : w150D6Samples0232Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0232 : List (SampleRow 6) :=
  w150D6Samples0232Chunk01

theorem w150D6Samples0232_first {row : SampleRow 6} (h : row ∈ w150D6Samples0232) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0232.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0232, List.all_append, Bool.and_self,
      w150D6Samples0232Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0232_second {row : SampleRow 6} (h : row ∈ w150D6Samples0232) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0232.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0232, List.all_append, Bool.and_self,
      w150D6Samples0232Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0232_third {row : SampleRow 6} (h : row ∈ w150D6Samples0232) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0232.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0232, List.all_append, Bool.and_self,
      w150D6Samples0232Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0232_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0232) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0232.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0232, List.all_append, Bool.and_self,
      w150D6Samples0232Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0232_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0232) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0232.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0232, List.all_append, Bool.and_self,
      w150D6Samples0232Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0233Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9356, 9620, 9752, 10136, 11988, 13948], 18⟩, ⟨⟨0, 164000094⟩, ⟨0, 240000000⟩, ⟨0, 77230860⟩, ⟨110666760, 0⟩, ⟨77230724, 0⟩⟩⟩]

theorem w150D6Samples0233Chunk01_first : w150D6Samples0233Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0233Chunk01_second : w150D6Samples0233Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0233Chunk01_third : w150D6Samples0233Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0233Chunk01_fourth : w150D6Samples0233Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0233Chunk01_fifth : w150D6Samples0233Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0233 : List (SampleRow 6) :=
  w150D6Samples0233Chunk01

theorem w150D6Samples0233_first {row : SampleRow 6} (h : row ∈ w150D6Samples0233) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0233.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0233, List.all_append, Bool.and_self,
      w150D6Samples0233Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0233_second {row : SampleRow 6} (h : row ∈ w150D6Samples0233) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0233.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0233, List.all_append, Bool.and_self,
      w150D6Samples0233Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0233_third {row : SampleRow 6} (h : row ∈ w150D6Samples0233) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0233.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0233, List.all_append, Bool.and_self,
      w150D6Samples0233Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0233_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0233) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0233.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0233, List.all_append, Bool.and_self,
      w150D6Samples0233Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0233_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0233) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0233.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0233, List.all_append, Bool.and_self,
      w150D6Samples0233Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0234Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4644, 4812, 6012, 6180, 6660, 7692], 10⟩, ⟨⟨0, 170153942⟩, ⟨0, 240000000⟩, ⟨0, 101000090⟩, ⟨124444538, 0⟩, ⟨104637558, 0⟩⟩⟩]

theorem w150D6Samples0234Chunk01_first : w150D6Samples0234Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0234Chunk01_second : w150D6Samples0234Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0234Chunk01_third : w150D6Samples0234Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0234Chunk01_fourth : w150D6Samples0234Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0234Chunk01_fifth : w150D6Samples0234Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0234 : List (SampleRow 6) :=
  w150D6Samples0234Chunk01

theorem w150D6Samples0234_first {row : SampleRow 6} (h : row ∈ w150D6Samples0234) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0234.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0234, List.all_append, Bool.and_self,
      w150D6Samples0234Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0234_second {row : SampleRow 6} (h : row ∈ w150D6Samples0234) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0234.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0234, List.all_append, Bool.and_self,
      w150D6Samples0234Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0234_third {row : SampleRow 6} (h : row ∈ w150D6Samples0234) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0234.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0234, List.all_append, Bool.and_self,
      w150D6Samples0234Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0234_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0234) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0234.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0234, List.all_append, Bool.and_self,
      w150D6Samples0234Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0234_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0234) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0234.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0234, List.all_append, Bool.and_self,
      w150D6Samples0234Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
