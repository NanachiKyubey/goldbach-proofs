import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Samples0003Chunk01 : List (SampleRow 7) := [
  ⟨⟨![8364, 8432, 8466, 8772, 8976, 9078, 9112], 17⟩, ⟨⟨0, 478308018⟩, ⟨0, 768000000⟩, ⟨0, 328256672⟩, ⟨856666986, 0⟩, ⟨386216436, 0⟩⟩⟩]

theorem w150D7Samples0003Chunk01_first : w150D7Samples0003Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0003Chunk01_second : w150D7Samples0003Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0003Chunk01_third : w150D7Samples0003Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0003Chunk01_fourth : w150D7Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0003Chunk01_fifth : w150D7Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0003Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10831, 10899, 11137, 11239, 11443, 11800, 11851], 22⟩, ⟨⟨0, 503154172⟩, ⟨0, 816000000⟩, ⟨0, 355231032⟩, ⟨870000320, 0⟩, ⟨409010024, 0⟩⟩⟩]

theorem w150D7Samples0003Chunk02_first : w150D7Samples0003Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0003Chunk02_second : w150D7Samples0003Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0003Chunk02_third : w150D7Samples0003Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0003Chunk02_fourth : w150D7Samples0003Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0003Chunk02_fifth : w150D7Samples0003Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0003 : List (SampleRow 7) :=
  w150D7Samples0003Chunk01 ++ w150D7Samples0003Chunk02

theorem w150D7Samples0003_first {row : SampleRow 7} (h : row ∈ w150D7Samples0003) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0003.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0003, List.all_append, Bool.and_self,
      w150D7Samples0003Chunk01_first, w150D7Samples0003Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0003_second {row : SampleRow 7} (h : row ∈ w150D7Samples0003) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0003.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0003, List.all_append, Bool.and_self,
      w150D7Samples0003Chunk01_second, w150D7Samples0003Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0003_third {row : SampleRow 7} (h : row ∈ w150D7Samples0003) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0003.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0003, List.all_append, Bool.and_self,
      w150D7Samples0003Chunk01_third, w150D7Samples0003Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0003_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0003) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0003.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0003, List.all_append, Bool.and_self,
      w150D7Samples0003Chunk01_fourth, w150D7Samples0003Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0003_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0003) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0003.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0003, List.all_append, Bool.and_self,
      w150D7Samples0003Chunk01_fifth, w150D7Samples0003Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D7Samples0004Chunk01 : List (SampleRow 7) := [
  ⟨⟨![10307, 10375, 10613, 10749, 10953, 11259, 11344], 21⟩, ⟨⟨0, 478308018⟩, ⟨0, 768000000⟩, ⟨0, 328256672⟩, ⟨856666986, 0⟩, ⟨386216436, 0⟩⟩⟩]

theorem w150D7Samples0004Chunk01_first : w150D7Samples0004Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0004Chunk01_second : w150D7Samples0004Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0004Chunk01_third : w150D7Samples0004Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0004Chunk01_fourth : w150D7Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0004Chunk01_fifth : w150D7Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0004Chunk02 : List (SampleRow 7) := [
  ⟨⟨![10256, 10324, 10562, 10800, 11004, 11310, 11344], 21⟩, ⟨⟨0, 453461864⟩, ⟨0, 720000000⟩, ⟨0, 301282312⟩, ⟨843333652, 0⟩, ⟨363422848, 0⟩⟩⟩]

theorem w150D7Samples0004Chunk02_first : w150D7Samples0004Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D7Samples0004Chunk02_second : w150D7Samples0004Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D7Samples0004Chunk02_third : w150D7Samples0004Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D7Samples0004Chunk02_fourth : w150D7Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D7Samples0004Chunk02_fifth : w150D7Samples0004Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D7Samples0004 : List (SampleRow 7) :=
  w150D7Samples0004Chunk01 ++ w150D7Samples0004Chunk02

theorem w150D7Samples0004_first {row : SampleRow 7} (h : row ∈ w150D7Samples0004) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D7Samples0004.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D7Samples0004, List.all_append, Bool.and_self,
      w150D7Samples0004Chunk01_first, w150D7Samples0004Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0004_second {row : SampleRow 7} (h : row ∈ w150D7Samples0004) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D7Samples0004.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D7Samples0004, List.all_append, Bool.and_self,
      w150D7Samples0004Chunk01_second, w150D7Samples0004Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0004_third {row : SampleRow 7} (h : row ∈ w150D7Samples0004) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D7Samples0004.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D7Samples0004, List.all_append, Bool.and_self,
      w150D7Samples0004Chunk01_third, w150D7Samples0004Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0004_fourth {row : SampleRow 7} (h : row ∈ w150D7Samples0004) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D7Samples0004.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D7Samples0004, List.all_append, Bool.and_self,
      w150D7Samples0004Chunk01_fourth, w150D7Samples0004Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D7Samples0004_fifth {row : SampleRow 7} (h : row ∈ w150D7Samples0004) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D7Samples0004.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D7Samples0004, List.all_append, Bool.and_self,
      w150D7Samples0004Chunk01_fifth, w150D7Samples0004Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
