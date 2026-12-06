import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0223Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12616, 13072, 15364, 15444, 16652, 16852], 25⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨34666744, 0⟩, ⟨107597364, 0⟩⟩⟩]

theorem w150D6Samples0223Chunk01_first : w150D6Samples0223Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0223Chunk01_second : w150D6Samples0223Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0223Chunk01_third : w150D6Samples0223Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0223Chunk01_fourth : w150D6Samples0223Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0223Chunk01_fifth : w150D6Samples0223Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0223 : List (SampleRow 6) :=
  w150D6Samples0223Chunk01

theorem w150D6Samples0223_first {row : SampleRow 6} (h : row ∈ w150D6Samples0223) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0223.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0223, List.all_append, Bool.and_self,
      w150D6Samples0223Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0223_second {row : SampleRow 6} (h : row ∈ w150D6Samples0223) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0223.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0223, List.all_append, Bool.and_self,
      w150D6Samples0223Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0223_third {row : SampleRow 6} (h : row ∈ w150D6Samples0223) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0223.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0223, List.all_append, Bool.and_self,
      w150D6Samples0223Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0223_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0223) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0223.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0223, List.all_append, Bool.and_self,
      w150D6Samples0223Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0223_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0223) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0223.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0223, List.all_append, Bool.and_self,
      w150D6Samples0223Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0224Chunk01 : List (SampleRow 6) := [
  ⟨⟨![14330, 14594, 17054, 17318, 18624, 18880], 28⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨34666744, 0⟩, ⟨106411254, 0⟩⟩⟩]

theorem w150D6Samples0224Chunk01_first : w150D6Samples0224Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0224Chunk01_second : w150D6Samples0224Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0224Chunk01_third : w150D6Samples0224Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0224Chunk01_fourth : w150D6Samples0224Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0224Chunk01_fifth : w150D6Samples0224Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0224 : List (SampleRow 6) :=
  w150D6Samples0224Chunk01

theorem w150D6Samples0224_first {row : SampleRow 6} (h : row ∈ w150D6Samples0224) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0224.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0224, List.all_append, Bool.and_self,
      w150D6Samples0224Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0224_second {row : SampleRow 6} (h : row ∈ w150D6Samples0224) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0224.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0224, List.all_append, Bool.and_self,
      w150D6Samples0224Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0224_third {row : SampleRow 6} (h : row ∈ w150D6Samples0224) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0224.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0224, List.all_append, Bool.and_self,
      w150D6Samples0224Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0224_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0224) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0224.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0224, List.all_append, Bool.and_self,
      w150D6Samples0224Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0224_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0224) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0224.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0224, List.all_append, Bool.and_self,
      w150D6Samples0224Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0225Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12404, 12484, 14460, 14892, 15984, 16176], 24⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨34666744, 0⟩, ⟨107597364, 0⟩⟩⟩]

theorem w150D6Samples0225Chunk01_first : w150D6Samples0225Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0225Chunk01_second : w150D6Samples0225Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0225Chunk01_third : w150D6Samples0225Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0225Chunk01_fourth : w150D6Samples0225Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0225Chunk01_fifth : w150D6Samples0225Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0225 : List (SampleRow 6) :=
  w150D6Samples0225Chunk01

theorem w150D6Samples0225_first {row : SampleRow 6} (h : row ∈ w150D6Samples0225) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0225.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0225, List.all_append, Bool.and_self,
      w150D6Samples0225Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0225_second {row : SampleRow 6} (h : row ∈ w150D6Samples0225) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0225.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0225, List.all_append, Bool.and_self,
      w150D6Samples0225Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0225_third {row : SampleRow 6} (h : row ∈ w150D6Samples0225) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0225.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0225, List.all_append, Bool.and_self,
      w150D6Samples0225Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0225_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0225) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0225.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0225, List.all_append, Bool.and_self,
      w150D6Samples0225Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0225_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0225) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0225.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0225, List.all_append, Bool.and_self,
      w150D6Samples0225Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0226Chunk01 : List (SampleRow 6) := [
  ⟨⟨![10268, 10332, 12276, 12340, 13296, 13488], 20⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨34666744, 0⟩, ⟨105225144, 0⟩⟩⟩]

theorem w150D6Samples0226Chunk01_first : w150D6Samples0226Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0226Chunk01_second : w150D6Samples0226Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0226Chunk01_third : w150D6Samples0226Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0226Chunk01_fourth : w150D6Samples0226Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0226Chunk01_fifth : w150D6Samples0226Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0226 : List (SampleRow 6) :=
  w150D6Samples0226Chunk01

theorem w150D6Samples0226_first {row : SampleRow 6} (h : row ∈ w150D6Samples0226) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0226.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0226, List.all_append, Bool.and_self,
      w150D6Samples0226Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0226_second {row : SampleRow 6} (h : row ∈ w150D6Samples0226) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0226.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0226, List.all_append, Bool.and_self,
      w150D6Samples0226Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0226_third {row : SampleRow 6} (h : row ∈ w150D6Samples0226) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0226.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0226, List.all_append, Bool.and_self,
      w150D6Samples0226Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0226_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0226) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0226.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0226, List.all_append, Bool.and_self,
      w150D6Samples0226Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0226_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0226) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0226.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0226, List.all_append, Bool.and_self,
      w150D6Samples0226Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0227Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8824, 9072, 9112, 9152, 10656, 10784], 16⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨10666744, 0⟩, ⟨112072364, 0⟩⟩⟩]

theorem w150D6Samples0227Chunk01_first : w150D6Samples0227Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0227Chunk01_second : w150D6Samples0227Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0227Chunk01_third : w150D6Samples0227Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0227Chunk01_fourth : w150D6Samples0227Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0227Chunk01_fifth : w150D6Samples0227Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0227 : List (SampleRow 6) :=
  w150D6Samples0227Chunk01

theorem w150D6Samples0227_first {row : SampleRow 6} (h : row ∈ w150D6Samples0227) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0227.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0227, List.all_append, Bool.and_self,
      w150D6Samples0227Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0227_second {row : SampleRow 6} (h : row ∈ w150D6Samples0227) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0227.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0227, List.all_append, Bool.and_self,
      w150D6Samples0227Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0227_third {row : SampleRow 6} (h : row ∈ w150D6Samples0227) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0227.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0227, List.all_append, Bool.and_self,
      w150D6Samples0227Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0227_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0227) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0227.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0227, List.all_append, Bool.and_self,
      w150D6Samples0227Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0227_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0227) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0227.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0227, List.all_append, Bool.and_self,
      w150D6Samples0227Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0228Chunk01 : List (SampleRow 6) := [
  ⟨⟨![11670, 11834, 11902, 12066, 13968, 14160], 21⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨10666744, 0⟩, ⟨110886254, 0⟩⟩⟩]

theorem w150D6Samples0228Chunk01_first : w150D6Samples0228Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0228Chunk01_second : w150D6Samples0228Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0228Chunk01_third : w150D6Samples0228Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0228Chunk01_fourth : w150D6Samples0228Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0228Chunk01_fifth : w150D6Samples0228Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0228 : List (SampleRow 6) :=
  w150D6Samples0228Chunk01

theorem w150D6Samples0228_first {row : SampleRow 6} (h : row ∈ w150D6Samples0228) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0228.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0228, List.all_append, Bool.and_self,
      w150D6Samples0228Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0228_second {row : SampleRow 6} (h : row ∈ w150D6Samples0228) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0228.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0228, List.all_append, Bool.and_self,
      w150D6Samples0228Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0228_third {row : SampleRow 6} (h : row ∈ w150D6Samples0228) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0228.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0228, List.all_append, Bool.and_self,
      w150D6Samples0228Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0228_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0228) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0228.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0228, List.all_append, Bool.and_self,
      w150D6Samples0228Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0228_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0228) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0228.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0228, List.all_append, Bool.and_self,
      w150D6Samples0228Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
