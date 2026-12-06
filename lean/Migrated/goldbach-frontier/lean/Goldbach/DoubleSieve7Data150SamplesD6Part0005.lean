import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0018Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8712, 10080, 10944, 11484, 11592, 11988], 18⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 100307790⟩, ⟨58666760, 0⟩, ⟨106402068, 0⟩⟩⟩]

theorem w150D6Samples0018Chunk01_first : w150D6Samples0018Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0018Chunk01_second : w150D6Samples0018Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0018Chunk01_third : w150D6Samples0018Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0018Chunk01_fourth : w150D6Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0018Chunk01_fifth : w150D6Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0018 : List (SampleRow 6) :=
  w150D6Samples0018Chunk01

theorem w150D6Samples0018_first {row : SampleRow 6} (h : row ∈ w150D6Samples0018) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0018.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0018, List.all_append, Bool.and_self,
      w150D6Samples0018Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0018_second {row : SampleRow 6} (h : row ∈ w150D6Samples0018) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0018.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0018, List.all_append, Bool.and_self,
      w150D6Samples0018Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0018_third {row : SampleRow 6} (h : row ∈ w150D6Samples0018) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0018.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0018, List.all_append, Bool.and_self,
      w150D6Samples0018Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0018_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0018) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0018.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0018, List.all_append, Bool.and_self,
      w150D6Samples0018Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0018_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0018) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0018.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0018, List.all_append, Bool.and_self,
      w150D6Samples0018Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0019Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8034, 9012, 9552, 9966, 10380, 10656], 16⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99692406⟩, ⟨61333426, 0⟩, ⟨106818520, 0⟩⟩⟩]

theorem w150D6Samples0019Chunk01_first : w150D6Samples0019Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0019Chunk01_second : w150D6Samples0019Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0019Chunk01_third : w150D6Samples0019Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0019Chunk01_fourth : w150D6Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0019Chunk01_fifth : w150D6Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0019 : List (SampleRow 6) :=
  w150D6Samples0019Chunk01

theorem w150D6Samples0019_first {row : SampleRow 6} (h : row ∈ w150D6Samples0019) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0019.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0019, List.all_append, Bool.and_self,
      w150D6Samples0019Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0019_second {row : SampleRow 6} (h : row ∈ w150D6Samples0019) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0019.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0019, List.all_append, Bool.and_self,
      w150D6Samples0019Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0019_third {row : SampleRow 6} (h : row ∈ w150D6Samples0019) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0019.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0019, List.all_append, Bool.and_self,
      w150D6Samples0019Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0019_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0019) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0019.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0019, List.all_append, Bool.and_self,
      w150D6Samples0019Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0019_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0019) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0019.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0019, List.all_append, Bool.and_self,
      w150D6Samples0019Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0020Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6642, 7218, 7650, 8199, 8415, 8676], 13⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99077022⟩, ⟨64000092, 0⟩, ⟨107234972, 0⟩⟩⟩]

theorem w150D6Samples0020Chunk01_first : w150D6Samples0020Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0020Chunk01_second : w150D6Samples0020Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0020Chunk01_third : w150D6Samples0020Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0020Chunk01_fourth : w150D6Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0020Chunk01_fifth : w150D6Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0020 : List (SampleRow 6) :=
  w150D6Samples0020Chunk01

theorem w150D6Samples0020_first {row : SampleRow 6} (h : row ∈ w150D6Samples0020) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0020.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0020, List.all_append, Bool.and_self,
      w150D6Samples0020Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0020_second {row : SampleRow 6} (h : row ∈ w150D6Samples0020) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0020.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0020, List.all_append, Bool.and_self,
      w150D6Samples0020Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0020_third {row : SampleRow 6} (h : row ∈ w150D6Samples0020) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0020.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0020, List.all_append, Bool.and_self,
      w150D6Samples0020Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0020_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0020) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0020.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0020, List.all_append, Bool.and_self,
      w150D6Samples0020Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0020_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0020) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0020.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0020, List.all_append, Bool.and_self,
      w150D6Samples0020Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0021Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8340, 8742, 9258, 10173, 10431, 10656], 16⟩, ⟨⟨0, 179692406⟩, ⟨0, 240000000⟩, ⟨0, 99692406⟩, ⟨61333426, 0⟩, ⟨106818520, 0⟩⟩⟩]

theorem w150D6Samples0021Chunk01_first : w150D6Samples0021Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0021Chunk01_second : w150D6Samples0021Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0021Chunk01_third : w150D6Samples0021Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0021Chunk01_fourth : w150D6Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0021Chunk01_fifth : w150D6Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0021 : List (SampleRow 6) :=
  w150D6Samples0021Chunk01

theorem w150D6Samples0021_first {row : SampleRow 6} (h : row ∈ w150D6Samples0021) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0021.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0021, List.all_append, Bool.and_self,
      w150D6Samples0021Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0021_second {row : SampleRow 6} (h : row ∈ w150D6Samples0021) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0021.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0021, List.all_append, Bool.and_self,
      w150D6Samples0021Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0021_third {row : SampleRow 6} (h : row ∈ w150D6Samples0021) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0021.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0021, List.all_append, Bool.and_self,
      w150D6Samples0021Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0021_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0021) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0021.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0021, List.all_append, Bool.and_self,
      w150D6Samples0021Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0021_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0021) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0021.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0021, List.all_append, Bool.and_self,
      w150D6Samples0021Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0022Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7908, 8760, 10020, 10092, 10164, 10656], 16⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 107538558⟩, ⟨37333428, 0⟩, ⟨111797580, 0⟩⟩⟩]

theorem w150D6Samples0022Chunk01_first : w150D6Samples0022Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0022Chunk01_second : w150D6Samples0022Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0022Chunk01_third : w150D6Samples0022Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0022Chunk01_fourth : w150D6Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0022Chunk01_fifth : w150D6Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0022 : List (SampleRow 6) :=
  w150D6Samples0022Chunk01

theorem w150D6Samples0022_first {row : SampleRow 6} (h : row ∈ w150D6Samples0022) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0022.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0022, List.all_append, Bool.and_self,
      w150D6Samples0022Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0022_second {row : SampleRow 6} (h : row ∈ w150D6Samples0022) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0022.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0022, List.all_append, Bool.and_self,
      w150D6Samples0022Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0022_third {row : SampleRow 6} (h : row ∈ w150D6Samples0022) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0022.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0022, List.all_append, Bool.and_self,
      w150D6Samples0022Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0022_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0022) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0022.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0022, List.all_append, Bool.and_self,
      w150D6Samples0022Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0022_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0022) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0022.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0022, List.all_append, Bool.and_self,
      w150D6Samples0022Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0023Chunk01 : List (SampleRow 6) := [
  ⟨⟨![9252, 9972, 10944, 11052, 11592, 11988], 18⟩, ⟨⟨0, 187538558⟩, ⟨0, 240000000⟩, ⟨0, 106923174⟩, ⟨40000094, 0⟩, ⟨112214032, 0⟩⟩⟩]

theorem w150D6Samples0023Chunk01_first : w150D6Samples0023Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0023Chunk01_second : w150D6Samples0023Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0023Chunk01_third : w150D6Samples0023Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0023Chunk01_fourth : w150D6Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0023Chunk01_fifth : w150D6Samples0023Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0023 : List (SampleRow 6) :=
  w150D6Samples0023Chunk01

theorem w150D6Samples0023_first {row : SampleRow 6} (h : row ∈ w150D6Samples0023) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0023.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0023, List.all_append, Bool.and_self,
      w150D6Samples0023Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0023_second {row : SampleRow 6} (h : row ∈ w150D6Samples0023) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0023.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0023, List.all_append, Bool.and_self,
      w150D6Samples0023Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0023_third {row : SampleRow 6} (h : row ∈ w150D6Samples0023) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0023.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0023, List.all_append, Bool.and_self,
      w150D6Samples0023Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0023_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0023) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0023.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0023, List.all_append, Bool.and_self,
      w150D6Samples0023Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0023_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0023) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0023.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0023, List.all_append, Bool.and_self,
      w150D6Samples0023Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
