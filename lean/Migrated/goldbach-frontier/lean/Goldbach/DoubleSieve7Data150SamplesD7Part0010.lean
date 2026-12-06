import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0019Chunk01 : List (SampleRow 7) := [
  ⟨⟨![17252, 17303, 17558, 17677, 17915, 19020, 19275], 35⟩, ⟨⟨0, 453461864⟩, ⟨0, 720000000⟩, ⟨0, 301282312⟩, ⟨843333652, 0⟩, ⟨363422848, 0⟩⟩⟩]

theorem w150D7Samples0019Chunk01_first : w150D7Samples0019Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0019Chunk01_second : w150D7Samples0019Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0019Chunk01_third : w150D7Samples0019Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0019Chunk01_fourth : w150D7Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0019Chunk01_fifth : w150D7Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0019 : List (SampleRow 7) :=
  w150D7Samples0019Chunk01

theorem w150D7Samples0019_first {row : SampleRow 7} (h : row ∈ w150D7Samples0019) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0019.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0019, List.all_append, Bool.and_self,
      w150D7Samples0019Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0019_second {row : SampleRow 7} (h : row ∈ w150D7Samples0019) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0019.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0019, List.all_append, Bool.and_self,
      w150D7Samples0019Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0019_third {row : SampleRow 7} (h : row ∈ w150D7Samples0019) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0019.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0019, List.all_append, Bool.and_self,
      w150D7Samples0019Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0019_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0019) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0019.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0019, List.all_append, Bool.and_self,
      w150D7Samples0019Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0019_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0019) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0019.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0019, List.all_append, Bool.and_self,
      w150D7Samples0019Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0020Chunk01 : List (SampleRow 7) := [
  ⟨⟨![17640, 17691, 17946, 18303, 18541, 19493, 19986], 36⟩, ⟨⟨0, 428615710⟩, ⟨0, 672000000⟩, ⟨0, 274307952⟩, ⟨830000318, 0⟩, ⟨340629260, 0⟩⟩⟩]

theorem w150D7Samples0020Chunk01_first : w150D7Samples0020Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0020Chunk01_second : w150D7Samples0020Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0020Chunk01_third : w150D7Samples0020Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0020Chunk01_fourth : w150D7Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0020Chunk01_fifth : w150D7Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0020 : List (SampleRow 7) :=
  w150D7Samples0020Chunk01

theorem w150D7Samples0020_first {row : SampleRow 7} (h : row ∈ w150D7Samples0020) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0020.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0020, List.all_append, Bool.and_self,
      w150D7Samples0020Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0020_second {row : SampleRow 7} (h : row ∈ w150D7Samples0020) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0020.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0020, List.all_append, Bool.and_self,
      w150D7Samples0020Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0020_third {row : SampleRow 7} (h : row ∈ w150D7Samples0020) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0020.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0020, List.all_append, Bool.and_self,
      w150D7Samples0020Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0020_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0020) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0020.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0020, List.all_append, Bool.and_self,
      w150D7Samples0020Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0020_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0020) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0020.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0020, List.all_append, Bool.and_self,
      w150D7Samples0020Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0021Chunk01 : List (SampleRow 7) := [
  ⟨⟨![15105, 15156, 15411, 15870, 16108, 16856, 17094], 31⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

theorem w150D7Samples0021Chunk01_first : w150D7Samples0021Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0021Chunk01_second : w150D7Samples0021Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0021Chunk01_third : w150D7Samples0021Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0021Chunk01_fourth : w150D7Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0021Chunk01_fifth : w150D7Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0021 : List (SampleRow 7) :=
  w150D7Samples0021Chunk01

theorem w150D7Samples0021_first {row : SampleRow 7} (h : row ∈ w150D7Samples0021) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0021.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0021, List.all_append, Bool.and_self,
      w150D7Samples0021Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0021_second {row : SampleRow 7} (h : row ∈ w150D7Samples0021) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0021.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0021, List.all_append, Bool.and_self,
      w150D7Samples0021Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0021_third {row : SampleRow 7} (h : row ∈ w150D7Samples0021) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0021.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0021, List.all_append, Bool.and_self,
      w150D7Samples0021Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0021_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0021) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0021.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0021, List.all_append, Bool.and_self,
      w150D7Samples0021Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0021_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0021) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0021.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0021, List.all_append, Bool.and_self,
      w150D7Samples0021Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0022Chunk01 : List (SampleRow 7) := [
  ⟨⟨![17065, 17116, 17490, 17728, 18085, 18952, 19564], 35⟩, ⟨⟨0, 403769556⟩, ⟨0, 624000000⟩, ⟨0, 247333592⟩, ⟨816666984, 0⟩, ⟨317835672, 0⟩⟩⟩]

theorem w150D7Samples0022Chunk01_first : w150D7Samples0022Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0022Chunk01_second : w150D7Samples0022Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0022Chunk01_third : w150D7Samples0022Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0022Chunk01_fourth : w150D7Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0022Chunk01_fifth : w150D7Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0022 : List (SampleRow 7) :=
  w150D7Samples0022Chunk01

theorem w150D7Samples0022_first {row : SampleRow 7} (h : row ∈ w150D7Samples0022) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0022.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0022, List.all_append, Bool.and_self,
      w150D7Samples0022Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0022_second {row : SampleRow 7} (h : row ∈ w150D7Samples0022) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0022.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0022, List.all_append, Bool.and_self,
      w150D7Samples0022Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0022_third {row : SampleRow 7} (h : row ∈ w150D7Samples0022) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0022.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0022, List.all_append, Bool.and_self,
      w150D7Samples0022Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0022_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0022) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0022.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0022, List.all_append, Bool.and_self,
      w150D7Samples0022Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0022_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0022) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0022.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0022, List.all_append, Bool.and_self,
      w150D7Samples0022Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
