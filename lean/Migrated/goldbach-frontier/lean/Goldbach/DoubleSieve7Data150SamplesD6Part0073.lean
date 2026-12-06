import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0308Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9134, 9326, 11010, 11066, 12120, 12144], 18⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨49333440, 0⟩, ⟨111255464, 0⟩⟩⟩]

theorem w150D6Samples0308Chunk01_first : w150D6Samples0308Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0308Chunk01_second : w150D6Samples0308Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0308Chunk01_third : w150D6Samples0308Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0308Chunk01_fourth : w150D6Samples0308Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0308Chunk01_fifth : w150D6Samples0308Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0308 : List (SampleRow 6) :=
  w150D6Samples0308Chunk01

theorem w150D6Samples0308_first {row : SampleRow 6} (h : row ∈ w150D6Samples0308) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0308.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0308, List.all_append, Bool.and_self,
      w150D6Samples0308Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0308_second {row : SampleRow 6} (h : row ∈ w150D6Samples0308) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0308.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0308, List.all_append, Bool.and_self,
      w150D6Samples0308Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0308_third {row : SampleRow 6} (h : row ∈ w150D6Samples0308) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0308.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0308, List.all_append, Bool.and_self,
      w150D6Samples0308Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0308_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0308) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0308.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0308, List.all_append, Bool.and_self,
      w150D6Samples0308Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0308_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0308) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0308.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0308, List.all_append, Bool.and_self,
      w150D6Samples0308Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0309Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8170, 8258, 9758, 9846, 10768, 10800], 16⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨49333440, 0⟩, ⟨111255464, 0⟩⟩⟩]

theorem w150D6Samples0309Chunk01_first : w150D6Samples0309Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0309Chunk01_second : w150D6Samples0309Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0309Chunk01_third : w150D6Samples0309Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0309Chunk01_fourth : w150D6Samples0309Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0309Chunk01_fifth : w150D6Samples0309Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0309 : List (SampleRow 6) :=
  w150D6Samples0309Chunk01

theorem w150D6Samples0309_first {row : SampleRow 6} (h : row ∈ w150D6Samples0309) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0309.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0309, List.all_append, Bool.and_self,
      w150D6Samples0309Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0309_second {row : SampleRow 6} (h : row ∈ w150D6Samples0309) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0309.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0309, List.all_append, Bool.and_self,
      w150D6Samples0309Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0309_third {row : SampleRow 6} (h : row ∈ w150D6Samples0309) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0309.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0309, List.all_append, Bool.and_self,
      w150D6Samples0309Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0309_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0309) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0309.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0309, List.all_append, Bool.and_self,
      w150D6Samples0309Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0309_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0309) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0309.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0309, List.all_append, Bool.and_self,
      w150D6Samples0309Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0310Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9236, 9292, 10908, 11100, 12120, 12144], 18⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨49333440, 0⟩, ⟨111255464, 0⟩⟩⟩]

theorem w150D6Samples0310Chunk01_first : w150D6Samples0310Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0310Chunk01_second : w150D6Samples0310Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0310Chunk01_third : w150D6Samples0310Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0310Chunk01_fourth : w150D6Samples0310Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0310Chunk01_fifth : w150D6Samples0310Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0310 : List (SampleRow 6) :=
  w150D6Samples0310Chunk01

theorem w150D6Samples0310_first {row : SampleRow 6} (h : row ∈ w150D6Samples0310) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0310.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0310, List.all_append, Bool.and_self,
      w150D6Samples0310Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0310_second {row : SampleRow 6} (h : row ∈ w150D6Samples0310) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0310.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0310, List.all_append, Bool.and_self,
      w150D6Samples0310Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0310_third {row : SampleRow 6} (h : row ∈ w150D6Samples0310) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0310.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0310, List.all_append, Bool.and_self,
      w150D6Samples0310Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0310_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0310) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0310.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0310, List.all_append, Bool.and_self,
      w150D6Samples0310Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0310_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0310) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0310.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0310, List.all_append, Bool.and_self,
      w150D6Samples0310Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0311Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5118, 5126, 6134, 6142, 6728, 6752], 10⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 101538558⟩, ⟨49333440, 0⟩, ⟨111255464, 0⟩⟩⟩]

theorem w150D6Samples0311Chunk01_first : w150D6Samples0311Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0311Chunk01_second : w150D6Samples0311Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0311Chunk01_third : w150D6Samples0311Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0311Chunk01_fourth : w150D6Samples0311Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0311Chunk01_fifth : w150D6Samples0311Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0311 : List (SampleRow 6) :=
  w150D6Samples0311Chunk01

theorem w150D6Samples0311_first {row : SampleRow 6} (h : row ∈ w150D6Samples0311) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0311.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0311, List.all_append, Bool.and_self,
      w150D6Samples0311Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0311_second {row : SampleRow 6} (h : row ∈ w150D6Samples0311) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0311.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0311, List.all_append, Bool.and_self,
      w150D6Samples0311Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0311_third {row : SampleRow 6} (h : row ∈ w150D6Samples0311) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0311.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0311, List.all_append, Bool.and_self,
      w150D6Samples0311Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0311_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0311) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0311.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0311, List.all_append, Bool.and_self,
      w150D6Samples0311Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0311_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0311) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0311.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0311, List.all_append, Bool.and_self,
      w150D6Samples0311Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0312Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6660, 6760, 6788, 6816, 8080, 8096], 12⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨25333440, 0⟩, ⟨115824696, 0⟩⟩⟩]

theorem w150D6Samples0312Chunk01_first : w150D6Samples0312Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0312Chunk01_second : w150D6Samples0312Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0312Chunk01_third : w150D6Samples0312Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0312Chunk01_fourth : w150D6Samples0312Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0312Chunk01_fifth : w150D6Samples0312Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0312 : List (SampleRow 6) :=
  w150D6Samples0312Chunk01

theorem w150D6Samples0312_first {row : SampleRow 6} (h : row ∈ w150D6Samples0312) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0312.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0312, List.all_append, Bool.and_self,
      w150D6Samples0312Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0312_second {row : SampleRow 6} (h : row ∈ w150D6Samples0312) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0312.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0312, List.all_append, Bool.and_self,
      w150D6Samples0312Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0312_third {row : SampleRow 6} (h : row ∈ w150D6Samples0312) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0312.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0312, List.all_append, Bool.and_self,
      w150D6Samples0312Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0312_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0312) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0312.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0312, List.all_append, Bool.and_self,
      w150D6Samples0312Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0312_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0312) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0312.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0312, List.all_append, Bool.and_self,
      w150D6Samples0312Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0313Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6690, 6738, 6774, 6822, 8076, 8100], 12⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 106769326⟩, ⟨25333440, 0⟩, ⟨115824696, 0⟩⟩⟩]

theorem w150D6Samples0313Chunk01_first : w150D6Samples0313Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0313Chunk01_second : w150D6Samples0313Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0313Chunk01_third : w150D6Samples0313Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0313Chunk01_fourth : w150D6Samples0313Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0313Chunk01_fifth : w150D6Samples0313Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0313 : List (SampleRow 6) :=
  w150D6Samples0313Chunk01

theorem w150D6Samples0313_first {row : SampleRow 6} (h : row ∈ w150D6Samples0313) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0313.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0313, List.all_append, Bool.and_self,
      w150D6Samples0313Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0313_second {row : SampleRow 6} (h : row ∈ w150D6Samples0313) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0313.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0313, List.all_append, Bool.and_self,
      w150D6Samples0313Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0313_third {row : SampleRow 6} (h : row ∈ w150D6Samples0313) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0313.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0313, List.all_append, Bool.and_self,
      w150D6Samples0313Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0313_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0313) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0313.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0313, List.all_append, Bool.and_self,
      w150D6Samples0313Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0313_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0313) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0313.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0313, List.all_append, Bool.and_self,
      w150D6Samples0313Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
