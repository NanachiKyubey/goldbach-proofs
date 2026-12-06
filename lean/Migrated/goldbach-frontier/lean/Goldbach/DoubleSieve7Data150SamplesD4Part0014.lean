import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0048Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2676, 3630, 3642, 4452], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2652, 3618, 3630, 4500], 4⟩, ⟨⟨2423076, 0⟩, ⟨0, 0⟩, ⟨2423072, 0⟩, ⟨0, 6⟩, ⟨7374360, 0⟩⟩⟩,
  ⟨⟨![2664, 3612, 3636, 4488], 4⟩, ⟨⟨730768, 0⟩, ⟨0, 0⟩, ⟨730766, 0⟩, ⟨0, 6⟩, ⟨4533334, 0⟩⟩⟩,
  ⟨⟨![2676, 3618, 3630, 4476], 4⟩, ⟨⟨0, 961540⟩, ⟨0, 0⟩, ⟨0, 961540⟩, ⟨0, 6⟩, ⟨1692308, 0⟩⟩⟩,
  ⟨⟨![2652, 3606, 3618, 4524], 4⟩, ⟨⟨6307692, 0⟩, ⟨0, 0⟩, ⟨6307688, 0⟩, ⟨0, 6⟩, ⟨7374360, 0⟩⟩⟩]

theorem w150D4Samples0048Chunk01_first : w150D4Samples0048Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk01_second : w150D4Samples0048Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk01_third : w150D4Samples0048Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk01_fourth : w150D4Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk01_fifth : w150D4Samples0048Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0048Chunk02 : List (SampleRow 4) := [
  ⟨⟨![2676, 3636, 4038, 4050], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3984, 5424, 5790, 6402], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨3687180, 0⟩⟩⟩,
  ⟨⟨![4008, 5448, 5766, 6378], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2652, 3612, 3660, 4476], 4⟩, ⟨⟨730768, 0⟩, ⟨0, 0⟩, ⟨730766, 0⟩, ⟨0, 6⟩, ⟨4533334, 0⟩⟩⟩,
  ⟨⟨![2652, 3612, 4062, 4074], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨3687180, 0⟩⟩⟩]

theorem w150D4Samples0048Chunk02_first : w150D4Samples0048Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk02_second : w150D4Samples0048Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk02_third : w150D4Samples0048Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk02_fourth : w150D4Samples0048Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk02_fifth : w150D4Samples0048Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0048Chunk03 : List (SampleRow 4) := [
  ⟨⟨![4668, 6612, 6900, 7020], 7⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3996, 5568, 5760, 6276], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0048Chunk03_first : w150D4Samples0048Chunk03.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk03_second : w150D4Samples0048Chunk03.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk03_third : w150D4Samples0048Chunk03.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk03_fourth : w150D4Samples0048Chunk03.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0048Chunk03_fifth : w150D4Samples0048Chunk03.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0048 : List (SampleRow 4) :=
  w150D4Samples0048Chunk01 ++ w150D4Samples0048Chunk02 ++ w150D4Samples0048Chunk03

theorem w150D4Samples0048_first {row : SampleRow 4} (h : row ∈ w150D4Samples0048) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0048.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0048, List.all_append, Bool.and_self,
      w150D4Samples0048Chunk01_first, w150D4Samples0048Chunk02_first, w150D4Samples0048Chunk03_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0048_second {row : SampleRow 4} (h : row ∈ w150D4Samples0048) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0048.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0048, List.all_append, Bool.and_self,
      w150D4Samples0048Chunk01_second, w150D4Samples0048Chunk02_second, w150D4Samples0048Chunk03_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0048_third {row : SampleRow 4} (h : row ∈ w150D4Samples0048) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0048.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0048, List.all_append, Bool.and_self,
      w150D4Samples0048Chunk01_third, w150D4Samples0048Chunk02_third, w150D4Samples0048Chunk03_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0048_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0048) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0048.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0048, List.all_append, Bool.and_self,
      w150D4Samples0048Chunk01_fourth, w150D4Samples0048Chunk02_fourth, w150D4Samples0048Chunk03_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0048_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0048) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0048.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0048, List.all_append, Bool.and_self,
      w150D4Samples0048Chunk01_fifth, w150D4Samples0048Chunk02_fifth, w150D4Samples0048Chunk03_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0049Chunk01 : List (SampleRow 4) := [
  ⟨⟨![2692, 2696, 2700, 6312], 4⟩, ⟨⟨130461530, 0⟩, ⟨124000000, 0⟩, ⟨121076914, 0⟩, ⟨0, 91999996⟩, ⟨17753832, 0⟩⟩⟩,
  ⟨⟨![4040, 4048, 4398, 9114], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨17333340, 0⟩, ⟨27660676, 0⟩⟩⟩,
  ⟨⟨![3364, 3372, 3392, 7872], 5⟩, ⟨⟨130461530, 0⟩, ⟨124000000, 0⟩, ⟨121076918, 0⟩, ⟨0, 118666660⟩, ⟨18814522, 0⟩⟩⟩,
  ⟨⟨![2701, 2703, 3598, 5398], 4⟩, ⟨⟨9538454, 0⟩, ⟨16000000, 0⟩, ⟨9538452, 0⟩, ⟨22666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![2692, 2700, 3592, 5416], 4⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨22666668, 0⟩, ⟨10289734, 0⟩⟩⟩]

theorem w150D4Samples0049Chunk01_first : w150D4Samples0049Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0049Chunk01_second : w150D4Samples0049Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0049Chunk01_third : w150D4Samples0049Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0049Chunk01_fourth : w150D4Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0049Chunk01_fifth : w150D4Samples0049Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0049Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4040, 4048, 5344, 8168], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨22666668, 0⟩, ⟨14892300, 0⟩⟩⟩,
  ⟨⟨![4045, 4051, 5394, 8110], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨22666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![4040, 4048, 5010, 8502], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨22666668, 0⟩, ⟨14892300, 0⟩⟩⟩,
  ⟨⟨![5389, 5399, 7244, 10768], 8⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨14666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![4037, 4047, 5408, 8108], 6⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨14666668, 0⟩, ⟨5687168, 0⟩⟩⟩]

theorem w150D4Samples0049Chunk02_first : w150D4Samples0049Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0049Chunk02_second : w150D4Samples0049Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0049Chunk02_third : w150D4Samples0049Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0049Chunk02_fourth : w150D4Samples0049Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0049Chunk02_fifth : w150D4Samples0049Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0049 : List (SampleRow 4) :=
  w150D4Samples0049Chunk01 ++ w150D4Samples0049Chunk02

theorem w150D4Samples0049_first {row : SampleRow 4} (h : row ∈ w150D4Samples0049) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0049.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0049, List.all_append, Bool.and_self,
      w150D4Samples0049Chunk01_first, w150D4Samples0049Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0049_second {row : SampleRow 4} (h : row ∈ w150D4Samples0049) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0049.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0049, List.all_append, Bool.and_self,
      w150D4Samples0049Chunk01_second, w150D4Samples0049Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0049_third {row : SampleRow 4} (h : row ∈ w150D4Samples0049) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0049.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0049, List.all_append, Bool.and_self,
      w150D4Samples0049Chunk01_third, w150D4Samples0049Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0049_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0049) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0049.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0049, List.all_append, Bool.and_self,
      w150D4Samples0049Chunk01_fourth, w150D4Samples0049Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0049_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0049) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0049.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0049, List.all_append, Bool.and_self,
      w150D4Samples0049Chunk01_fifth, w150D4Samples0049Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0050Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4040, 4048, 5778, 7734], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨14666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![4040, 4048, 6504, 7008], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨14666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![4040, 4048, 6198, 7314], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538454, 0⟩, ⟨14666668, 0⟩, ⟨5687168, 0⟩⟩⟩,
  ⟨⟨![2692, 2700, 4502, 4506], 4⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨14666668, 0⟩, ⟨5687172, 0⟩⟩⟩,
  ⟨⟨![2696, 2700, 4496, 4508], 4⟩, ⟨⟨14153838, 0⟩, ⟨16000000, 0⟩, ⟨14153842, 0⟩, ⟨14666668, 0⟩, ⟨5687172, 0⟩⟩⟩]

theorem w150D4Samples0050Chunk01_first : w150D4Samples0050Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0050Chunk01_second : w150D4Samples0050Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0050Chunk01_third : w150D4Samples0050Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0050Chunk01_fourth : w150D4Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0050Chunk01_fifth : w150D4Samples0050Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0050Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4040, 4048, 6720, 6792], 6⟩, ⟨⟨15846148, 0⟩, ⟨16000000, 0⟩, ⟨15846146, 0⟩, ⟨14666668, 0⟩, ⟨5687172, 0⟩⟩⟩,
  ⟨⟨![4044, 4674, 4702, 8180], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨5333342, 0⟩, ⟨21627348, 0⟩⟩⟩,
  ⟨⟨![6064, 6484, 6736, 13116], 9⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨5333342, 0⟩, ⟨21627348, 0⟩⟩⟩,
  ⟨⟨![2692, 2706, 2710, 6292], 4⟩, ⟨⟨130461530, 0⟩, ⟨124000000, 0⟩, ⟨121076920, 0⟩, ⟨0, 130666658⟩, ⟨13127348, 0⟩⟩⟩,
  ⟨⟨![4044, 4500, 5172, 7884], 6⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨14666672, 0⟩, ⟨9781620, 0⟩⟩⟩]

theorem w150D4Samples0050Chunk02_first : w150D4Samples0050Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0050Chunk02_second : w150D4Samples0050Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0050Chunk02_third : w150D4Samples0050Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0050Chunk02_fourth : w150D4Samples0050Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0050Chunk02_fifth : w150D4Samples0050Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0050 : List (SampleRow 4) :=
  w150D4Samples0050Chunk01 ++ w150D4Samples0050Chunk02

theorem w150D4Samples0050_first {row : SampleRow 4} (h : row ∈ w150D4Samples0050) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0050.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0050, List.all_append, Bool.and_self,
      w150D4Samples0050Chunk01_first, w150D4Samples0050Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0050_second {row : SampleRow 4} (h : row ∈ w150D4Samples0050) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0050.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0050, List.all_append, Bool.and_self,
      w150D4Samples0050Chunk01_second, w150D4Samples0050Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0050_third {row : SampleRow 4} (h : row ∈ w150D4Samples0050) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0050.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0050, List.all_append, Bool.and_self,
      w150D4Samples0050Chunk01_third, w150D4Samples0050Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0050_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0050) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0050.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0050, List.all_append, Bool.and_self,
      w150D4Samples0050Chunk01_fourth, w150D4Samples0050Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0050_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0050) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0050.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0050, List.all_append, Bool.and_self,
      w150D4Samples0050Chunk01_fifth, w150D4Samples0050Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
