import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0208Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4518, 5976, 6012, 7380, 8514], 9⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨7999988, 0⟩, ⟨10206408, 0⟩⟩⟩,
  ⟨⟨![5556, 7950, 7998, 10230, 11466], 12⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 2461570⟩, ⟨7999988, 0⟩, ⟨21548288, 0⟩⟩⟩,
  ⟨⟨![3228, 4632, 4668, 5538, 7134], 7⟩, ⟨⟨6307668, 0⟩, ⟨0, 0⟩, ⟨0, 153878⟩, ⟨7999988, 0⟩, ⟨21548288, 0⟩⟩⟩]

theorem w150D5Samples0208Chunk01_first : w150D5Samples0208Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0208Chunk01_second : w150D5Samples0208Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0208Chunk01_third : w150D5Samples0208Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0208Chunk01_fourth : w150D5Samples0208Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0208Chunk01_fifth : w150D5Samples0208Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0208Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2328, 3312, 3324, 4512, 4524], 5⟩, ⟨⟨15538444, 0⟩, ⟨0, 0⟩, ⟨0, 19230796⟩, ⟨0, 12⟩, ⟨54398292, 0⟩⟩⟩]

theorem w150D5Samples0208Chunk02_first : w150D5Samples0208Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0208Chunk02_second : w150D5Samples0208Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0208Chunk02_third : w150D5Samples0208Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0208Chunk02_fourth : w150D5Samples0208Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0208Chunk02_fifth : w150D5Samples0208Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0208 : List (SampleRow 5) :=
  w150D5Samples0208Chunk01 ++ w150D5Samples0208Chunk02

theorem w150D5Samples0208_first {row : SampleRow 5} (h : row ∈ w150D5Samples0208) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0208.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0208, List.all_append, Bool.and_self,
      w150D5Samples0208Chunk01_first, w150D5Samples0208Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0208_second {row : SampleRow 5} (h : row ∈ w150D5Samples0208) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0208.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0208, List.all_append, Bool.and_self,
      w150D5Samples0208Chunk01_second, w150D5Samples0208Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0208_third {row : SampleRow 5} (h : row ∈ w150D5Samples0208) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0208.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0208, List.all_append, Bool.and_self,
      w150D5Samples0208Chunk01_third, w150D5Samples0208Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0208_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0208) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0208.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0208, List.all_append, Bool.and_self,
      w150D5Samples0208Chunk01_fourth, w150D5Samples0208Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0208_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0208) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0208.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0208, List.all_append, Bool.and_self,
      w150D5Samples0208Chunk01_fifth, w150D5Samples0208Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0209Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2304, 3312, 3336, 4512, 4536], 5⟩, ⟨⟨10923060, 0⟩, ⟨0, 0⟩, ⟨0, 9692334⟩, ⟨0, 12⟩, ⟨41660470, 0⟩⟩⟩,
  ⟨⟨![2292, 3312, 3348, 4518, 4530], 5⟩, ⟨⟨6307676, 0⟩, ⟨0, 0⟩, ⟨0, 153872⟩, ⟨0, 12⟩, ⟨28922648, 0⟩⟩⟩,
  ⟨⟨![2292, 3318, 3330, 4512, 4548], 5⟩, ⟨⟨6307676, 0⟩, ⟨0, 0⟩, ⟨0, 153872⟩, ⟨0, 12⟩, ⟨28922648, 0⟩⟩⟩]

theorem w150D5Samples0209Chunk01_first : w150D5Samples0209Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0209Chunk01_second : w150D5Samples0209Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0209Chunk01_third : w150D5Samples0209Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0209Chunk01_fourth : w150D5Samples0209Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0209Chunk01_fifth : w150D5Samples0209Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0209Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2292, 3306, 3318, 4512, 4572], 5⟩, ⟨⟨6307676, 0⟩, ⟨0, 0⟩, ⟨0, 153872⟩, ⟨0, 12⟩, ⟨28922648, 0⟩⟩⟩,
  ⟨⟨![7392, 7992, 8080, 8096, 11640], 12⟩, ⟨⟨0, 4615408⟩, ⟨124000000, 0⟩, ⟨130615354, 0⟩, ⟨0, 121333328⟩, ⟨9647838, 0⟩⟩⟩]

theorem w150D5Samples0209Chunk02_first : w150D5Samples0209Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0209Chunk02_second : w150D5Samples0209Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0209Chunk02_third : w150D5Samples0209Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0209Chunk02_fourth : w150D5Samples0209Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0209Chunk02_fifth : w150D5Samples0209Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0209 : List (SampleRow 5) :=
  w150D5Samples0209Chunk01 ++ w150D5Samples0209Chunk02

theorem w150D5Samples0209_first {row : SampleRow 5} (h : row ∈ w150D5Samples0209) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0209.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0209, List.all_append, Bool.and_self,
      w150D5Samples0209Chunk01_first, w150D5Samples0209Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0209_second {row : SampleRow 5} (h : row ∈ w150D5Samples0209) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0209.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0209, List.all_append, Bool.and_self,
      w150D5Samples0209Chunk01_second, w150D5Samples0209Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0209_third {row : SampleRow 5} (h : row ∈ w150D5Samples0209) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0209.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0209, List.all_append, Bool.and_self,
      w150D5Samples0209Chunk01_third, w150D5Samples0209Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0209_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0209) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0209.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0209, List.all_append, Bool.and_self,
      w150D5Samples0209Chunk01_fourth, w150D5Samples0209Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0209_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0209) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0209.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0209, List.all_append, Bool.and_self,
      w150D5Samples0209Chunk01_fifth, w150D5Samples0209Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0210Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6252, 7992, 8080, 8096, 12780], 12⟩, ⟨⟨0, 4615408⟩, ⟨124000000, 0⟩, ⟨130615354, 0⟩, ⟨0, 121333328⟩, ⟨9647838, 0⟩⟩⟩,
  ⟨⟨![6044, 8660, 8756, 8772, 14568], 13⟩, ⟨⟨1576898, 0⟩, ⟨124000000, 0⟩, ⟨136807660, 0⟩, ⟨0, 121333328⟩, ⟨9647842, 0⟩⟩⟩]

theorem w150D5Samples0210Chunk01_first : w150D5Samples0210Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0210Chunk01_second : w150D5Samples0210Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0210Chunk01_third : w150D5Samples0210Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0210Chunk01_fourth : w150D5Samples0210Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0210Chunk01_fifth : w150D5Samples0210Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0210 : List (SampleRow 5) :=
  w150D5Samples0210Chunk01

theorem w150D5Samples0210_first {row : SampleRow 5} (h : row ∈ w150D5Samples0210) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0210.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0210, List.all_append, Bool.and_self,
      w150D5Samples0210Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0210_second {row : SampleRow 5} (h : row ∈ w150D5Samples0210) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0210.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0210, List.all_append, Bool.and_self,
      w150D5Samples0210Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0210_third {row : SampleRow 5} (h : row ∈ w150D5Samples0210) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0210.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0210, List.all_append, Bool.and_self,
      w150D5Samples0210Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0210_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0210) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0210.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0210, List.all_append, Bool.and_self,
      w150D5Samples0210Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0210_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0210) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0210.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0210, List.all_append, Bool.and_self,
      w150D5Samples0210Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0211Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3688, 5320, 5384, 5400, 9008], 8⟩, ⟨⟨1576898, 0⟩, ⟨124000000, 0⟩, ⟨130346122, 0⟩, ⟨14666672, 0⟩, ⟨175818994, 0⟩⟩⟩,
  ⟨⟨![3680, 5312, 5392, 5400, 9016], 8⟩, ⟨⟨1576898, 0⟩, ⟨124000000, 0⟩, ⟨123884584, 0⟩, ⟨150666672, 0⟩, ⟨341990146, 0⟩⟩⟩,
  ⟨⟨![4128, 5964, 6060, 6072, 10176], 9⟩, ⟨⟨2769208, 0⟩, ⟨124000000, 0⟩, ⟨125076890, 0⟩, ⟨150666672, 0⟩, ⟨341990146, 0⟩⟩⟩]

theorem w150D5Samples0211Chunk01_first : w150D5Samples0211Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0211Chunk01_second : w150D5Samples0211Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0211Chunk01_third : w150D5Samples0211Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0211Chunk01_fourth : w150D5Samples0211Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0211Chunk01_fifth : w150D5Samples0211Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0211 : List (SampleRow 5) :=
  w150D5Samples0211Chunk01

theorem w150D5Samples0211_first {row : SampleRow 5} (h : row ∈ w150D5Samples0211) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0211.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0211, List.all_append, Bool.and_self,
      w150D5Samples0211Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0211_second {row : SampleRow 5} (h : row ∈ w150D5Samples0211) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0211.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0211, List.all_append, Bool.and_self,
      w150D5Samples0211Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0211_third {row : SampleRow 5} (h : row ∈ w150D5Samples0211) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0211.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0211, List.all_append, Bool.and_self,
      w150D5Samples0211Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0211_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0211) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0211.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0211, List.all_append, Bool.and_self,
      w150D5Samples0211Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0211_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0211) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0211.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0211, List.all_append, Bool.and_self,
      w150D5Samples0211Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
