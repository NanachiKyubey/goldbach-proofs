import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0051Chunk01 : List (SampleRow 7) := [
  ⟨⟨![7653, 7704, 7823, 8129, 8231, 8894, 9166], 16⟩, ⟨⟨0, 392000322⟩, ⟨0, 576000000⟩, ⟨0, 231897692⟩, ⟨780000320, 0⟩, ⟨303054904, 0⟩⟩⟩]

theorem w150D7Samples0051Chunk01_first : w150D7Samples0051Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0051Chunk01_second : w150D7Samples0051Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0051Chunk01_third : w150D7Samples0051Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0051Chunk01_fourth : w150D7Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0051Chunk01_fifth : w150D7Samples0051Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0051Chunk02 : List (SampleRow 7) := [
  ⟨⟨![4713, 4764, 4934, 5036, 5189, 5648, 5716], 10⟩, ⟨⟨0, 367154168⟩, ⟨0, 528000000⟩, ⟨0, 204923332⟩, ⟨766666986, 0⟩, ⟨280261316, 0⟩⟩⟩]

theorem w150D7Samples0051Chunk02_first : w150D7Samples0051Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0051Chunk02_second : w150D7Samples0051Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0051Chunk02_third : w150D7Samples0051Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0051Chunk02_fourth : w150D7Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0051Chunk02_fifth : w150D7Samples0051Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0051 : List (SampleRow 7) :=
  w150D7Samples0051Chunk01 ++ w150D7Samples0051Chunk02

theorem w150D7Samples0051_first {row : SampleRow 7} (h : row ∈ w150D7Samples0051) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0051.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0051, List.all_append, Bool.and_self,
      w150D7Samples0051Chunk01_first, w150D7Samples0051Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0051_second {row : SampleRow 7} (h : row ∈ w150D7Samples0051) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0051.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0051, List.all_append, Bool.and_self,
      w150D7Samples0051Chunk01_second, w150D7Samples0051Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0051_third {row : SampleRow 7} (h : row ∈ w150D7Samples0051) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0051.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0051, List.all_append, Bool.and_self,
      w150D7Samples0051Chunk01_third, w150D7Samples0051Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0051_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0051) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0051.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0051, List.all_append, Bool.and_self,
      w150D7Samples0051Chunk01_fourth, w150D7Samples0051Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0051_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0051) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0051.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0051, List.all_append, Bool.and_self,
      w150D7Samples0051Chunk01_fifth, w150D7Samples0051Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0052Chunk01 : List (SampleRow 7) := [
  ⟨⟨![9647, 9698, 9885, 10089, 10157, 10990, 11534], 20⟩, ⟨⟨0, 392000322⟩, ⟨0, 576000000⟩, ⟨0, 231897692⟩, ⟨780000320, 0⟩, ⟨303054904, 0⟩⟩⟩]

theorem w150D7Samples0052Chunk01_first : w150D7Samples0052Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0052Chunk01_second : w150D7Samples0052Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0052Chunk01_third : w150D7Samples0052Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0052Chunk01_fourth : w150D7Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0052Chunk01_fifth : w150D7Samples0052Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0052Chunk02 : List (SampleRow 7) := [
  ⟨⟨![7619, 7670, 7857, 8163, 8231, 8860, 9200], 16⟩, ⟨⟨0, 367154168⟩, ⟨0, 528000000⟩, ⟨0, 204923332⟩, ⟨766666986, 0⟩, ⟨280261316, 0⟩⟩⟩]

theorem w150D7Samples0052Chunk02_first : w150D7Samples0052Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0052Chunk02_second : w150D7Samples0052Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0052Chunk02_third : w150D7Samples0052Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0052Chunk02_fourth : w150D7Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0052Chunk02_fifth : w150D7Samples0052Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0052 : List (SampleRow 7) :=
  w150D7Samples0052Chunk01 ++ w150D7Samples0052Chunk02

theorem w150D7Samples0052_first {row : SampleRow 7} (h : row ∈ w150D7Samples0052) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0052.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0052, List.all_append, Bool.and_self,
      w150D7Samples0052Chunk01_first, w150D7Samples0052Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0052_second {row : SampleRow 7} (h : row ∈ w150D7Samples0052) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0052.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0052, List.all_append, Bool.and_self,
      w150D7Samples0052Chunk01_second, w150D7Samples0052Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0052_third {row : SampleRow 7} (h : row ∈ w150D7Samples0052) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0052.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0052, List.all_append, Bool.and_self,
      w150D7Samples0052Chunk01_third, w150D7Samples0052Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0052_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0052) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0052.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0052, List.all_append, Bool.and_self,
      w150D7Samples0052Chunk01_fourth, w150D7Samples0052Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0052_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0052) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0052.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0052, List.all_append, Bool.and_self,
      w150D7Samples0052Chunk01_fifth, w150D7Samples0052Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
