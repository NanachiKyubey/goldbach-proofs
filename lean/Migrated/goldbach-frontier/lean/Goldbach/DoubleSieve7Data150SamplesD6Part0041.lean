import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0177Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5305, 5475, 5577, 5866, 6359, 11018], 11⟩, ⟨⟨0, 57461646⟩, ⟨0, 144000000⟩, ⟨0, 12102658⟩, ⟨218666774, 0⟩, ⟨75479416, 0⟩⟩⟩]

theorem w150D6Samples0177Chunk01_first : w150D6Samples0177Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk01_second : w150D6Samples0177Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk01_third : w150D6Samples0177Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk01_fourth : w150D6Samples0177Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk01_fifth : w150D6Samples0177Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0177Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4883, 4934, 5036, 5393, 5716, 10038], 10⟩, ⟨⟨0, 57923186⟩, ⟨0, 144000000⟩, ⟨0, 22256504⟩, ⟨228000108, 0⟩, ⟨85003774, 0⟩⟩⟩]

theorem w150D6Samples0177Chunk02_first : w150D6Samples0177Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk02_second : w150D6Samples0177Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk02_third : w150D6Samples0177Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk02_fourth : w150D6Samples0177Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk02_fifth : w150D6Samples0177Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0177Chunk03 : List (SampleRow 6) := [
  ⟨⟨![6302, 6421, 6608, 6846, 7611, 13012], 13⟩, ⟨⟨0, 57000106⟩, ⟨0, 144000000⟩, ⟨0, 1948812⟩, ⟨209333440, 0⟩, ⟨65955058, 0⟩⟩⟩]

theorem w150D6Samples0177Chunk03_first : w150D6Samples0177Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk03_second : w150D6Samples0177Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk03_third : w150D6Samples0177Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk03_fourth : w150D6Samples0177Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0177Chunk03_fifth : w150D6Samples0177Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0177 : List (SampleRow 6) :=
  w150D6Samples0177Chunk01 ++ w150D6Samples0177Chunk02 ++ w150D6Samples0177Chunk03

theorem w150D6Samples0177_first {row : SampleRow 6} (h : row ∈ w150D6Samples0177) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0177.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0177, List.all_append, Bool.and_self,
      w150D6Samples0177Chunk01_first, w150D6Samples0177Chunk02_first, w150D6Samples0177Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0177_second {row : SampleRow 6} (h : row ∈ w150D6Samples0177) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0177.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0177, List.all_append, Bool.and_self,
      w150D6Samples0177Chunk01_second, w150D6Samples0177Chunk02_second, w150D6Samples0177Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0177_third {row : SampleRow 6} (h : row ∈ w150D6Samples0177) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0177.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0177, List.all_append, Bool.and_self,
      w150D6Samples0177Chunk01_third, w150D6Samples0177Chunk02_third, w150D6Samples0177Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0177_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0177) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0177.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0177, List.all_append, Bool.and_self,
      w150D6Samples0177Chunk01_fourth, w150D6Samples0177Chunk02_fourth, w150D6Samples0177Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0177_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0177) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0177.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0177, List.all_append, Bool.and_self,
      w150D6Samples0177Chunk01_fifth, w150D6Samples0177Chunk02_fifth, w150D6Samples0177Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0178Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6843, 6962, 7047, 7285, 8288, 13975], 14⟩, ⟨⟨0, 56538566⟩, ⟨0, 144000000⟩, ⟨8205034, 0⟩, ⟨200000106, 0⟩, ⟨56430700, 0⟩⟩⟩]

theorem w150D6Samples0178Chunk01_first : w150D6Samples0178Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk01_second : w150D6Samples0178Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk01_third : w150D6Samples0178Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk01_fourth : w150D6Samples0178Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk01_fifth : w150D6Samples0178Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0178Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2787, 3008, 3110, 3416, 3484, 5795], 6⟩, ⟨⟨0, 84615488⟩, ⟨0, 192000000⟩, ⟨0, 35230864⟩, ⟨199333442, 0⟩, ⟨93583262, 0⟩⟩⟩]

theorem w150D6Samples0178Chunk02_first : w150D6Samples0178Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk02_second : w150D6Samples0178Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk02_third : w150D6Samples0178Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk02_fourth : w150D6Samples0178Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk02_fifth : w150D6Samples0178Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0178Chunk03 : List (SampleRow 6) := [
  ⟨⟨![4815, 4934, 5036, 5546, 5818, 9851], 10⟩, ⟨⟨0, 85077028⟩, ⟨0, 192000000⟩, ⟨0, 45384710⟩, ⟨208666776, 0⟩, ⟨103107620, 0⟩⟩⟩]

theorem w150D6Samples0178Chunk03_first : w150D6Samples0178Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk03_second : w150D6Samples0178Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk03_third : w150D6Samples0178Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk03_fourth : w150D6Samples0178Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0178Chunk03_fifth : w150D6Samples0178Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0178 : List (SampleRow 6) :=
  w150D6Samples0178Chunk01 ++ w150D6Samples0178Chunk02 ++ w150D6Samples0178Chunk03

theorem w150D6Samples0178_first {row : SampleRow 6} (h : row ∈ w150D6Samples0178) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0178.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0178, List.all_append, Bool.and_self,
      w150D6Samples0178Chunk01_first, w150D6Samples0178Chunk02_first, w150D6Samples0178Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0178_second {row : SampleRow 6} (h : row ∈ w150D6Samples0178) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0178.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0178, List.all_append, Bool.and_self,
      w150D6Samples0178Chunk01_second, w150D6Samples0178Chunk02_second, w150D6Samples0178Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0178_third {row : SampleRow 6} (h : row ∈ w150D6Samples0178) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0178.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0178, List.all_append, Bool.and_self,
      w150D6Samples0178Chunk01_third, w150D6Samples0178Chunk02_third, w150D6Samples0178Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0178_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0178) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0178.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0178, List.all_append, Bool.and_self,
      w150D6Samples0178Chunk01_fourth, w150D6Samples0178Chunk02_fourth, w150D6Samples0178Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0178_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0178) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0178.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0178, List.all_append, Bool.and_self,
      w150D6Samples0178Chunk01_fifth, w150D6Samples0178Chunk02_fifth, w150D6Samples0178Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
