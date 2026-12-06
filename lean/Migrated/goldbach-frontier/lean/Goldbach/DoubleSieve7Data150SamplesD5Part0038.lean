import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0193Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5192, 5544, 7962, 10251, 10651], 11⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777812, 0⟩, ⟨15541446, 0⟩⟩⟩,
  ⟨⟨![2323, 2409, 3466, 4646, 5156], 5⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777812, 0⟩, ⟨15541446, 0⟩⟩⟩,
  ⟨⟨![6387, 7305, 10634, 11024, 11450], 13⟩, ⟨⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨48000026, 0⟩, ⟨0, 8⟩⟩⟩]

theorem w150D5Samples0193Chunk01_first : w150D5Samples0193Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0193Chunk01_second : w150D5Samples0193Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0193Chunk01_third : w150D5Samples0193Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0193Chunk01_fourth : w150D5Samples0193Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0193Chunk01_fifth : w150D5Samples0193Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0193 : List (SampleRow 5) :=
  w150D5Samples0193Chunk01

theorem w150D5Samples0193_first {row : SampleRow 5} (h : row ∈ w150D5Samples0193) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0193.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0193, List.all_append, Bool.and_self,
      w150D5Samples0193Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0193_second {row : SampleRow 5} (h : row ∈ w150D5Samples0193) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0193.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0193, List.all_append, Bool.and_self,
      w150D5Samples0193Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0193_third {row : SampleRow 5} (h : row ∈ w150D5Samples0193) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0193.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0193, List.all_append, Bool.and_self,
      w150D5Samples0193Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0193_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0193) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0193.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0193, List.all_append, Bool.and_self,
      w150D5Samples0193Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0193_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0193) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0193.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0193, List.all_append, Bool.and_self,
      w150D5Samples0193Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0194Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6291, 7377, 9528, 9678, 10326], 12⟩, ⟨⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨48000026, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![6336, 7152, 10542, 11010, 11760], 13⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨32000026, 0⟩, ⟨0, 8⟩⟩⟩]

theorem w150D5Samples0194Chunk01_first : w150D5Samples0194Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0194Chunk01_second : w150D5Samples0194Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0194Chunk01_third : w150D5Samples0194Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0194Chunk01_fourth : w150D5Samples0194Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0194Chunk01_fifth : w150D5Samples0194Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0194 : List (SampleRow 5) :=
  w150D5Samples0194Chunk01

theorem w150D5Samples0194_first {row : SampleRow 5} (h : row ∈ w150D5Samples0194) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0194.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0194, List.all_append, Bool.and_self,
      w150D5Samples0194Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0194_second {row : SampleRow 5} (h : row ∈ w150D5Samples0194) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0194.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0194, List.all_append, Bool.and_self,
      w150D5Samples0194Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0194_third {row : SampleRow 5} (h : row ∈ w150D5Samples0194) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0194.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0194, List.all_append, Bool.and_self,
      w150D5Samples0194Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0194_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0194) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0194.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0194, List.all_append, Bool.and_self,
      w150D5Samples0194Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0194_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0194) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0194.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0194, List.all_append, Bool.and_self,
      w150D5Samples0194Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0195Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4251, 4545, 7368, 8064, 8172], 9⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 2153876⟩, ⟨32000026, 0⟩, ⟨13141872, 0⟩⟩⟩,
  ⟨⟨![4074, 4878, 6300, 6324, 7224], 8⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨32000026, 0⟩, ⟨0, 8⟩⟩⟩,
  ⟨⟨![3396, 3804, 5604, 5808, 6588], 7⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨32000026, 0⟩, ⟨0, 8⟩⟩⟩]

theorem w150D5Samples0195Chunk01_first : w150D5Samples0195Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0195Chunk01_second : w150D5Samples0195Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0195Chunk01_third : w150D5Samples0195Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0195Chunk01_fourth : w150D5Samples0195Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0195Chunk01_fifth : w150D5Samples0195Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0195Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4707, 5001, 8052, 8724, 9516], 10⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 2153876⟩, ⟨32000026, 0⟩, ⟨13141872, 0⟩⟩⟩]

theorem w150D5Samples0195Chunk02_first : w150D5Samples0195Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0195Chunk02_second : w150D5Samples0195Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0195Chunk02_third : w150D5Samples0195Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0195Chunk02_fourth : w150D5Samples0195Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0195Chunk02_fifth : w150D5Samples0195Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0195 : List (SampleRow 5) :=
  w150D5Samples0195Chunk01 ++ w150D5Samples0195Chunk02

theorem w150D5Samples0195_first {row : SampleRow 5} (h : row ∈ w150D5Samples0195) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0195.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0195, List.all_append, Bool.and_self,
      w150D5Samples0195Chunk01_first, w150D5Samples0195Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0195_second {row : SampleRow 5} (h : row ∈ w150D5Samples0195) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0195.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0195, List.all_append, Bool.and_self,
      w150D5Samples0195Chunk01_second, w150D5Samples0195Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0195_third {row : SampleRow 5} (h : row ∈ w150D5Samples0195) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0195.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0195, List.all_append, Bool.and_self,
      w150D5Samples0195Chunk01_third, w150D5Samples0195Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0195_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0195) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0195.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0195, List.all_append, Bool.and_self,
      w150D5Samples0195Chunk01_fourth, w150D5Samples0195Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0195_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0195) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0195.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0195, List.all_append, Bool.and_self,
      w150D5Samples0195Chunk01_fifth, w150D5Samples0195Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0196Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2331, 2433, 4083, 4185, 4968], 5⟩, ⟨⟨7999974, 0⟩, ⟨0, 0⟩, ⟨0, 4307720⟩, ⟨32000026, 0⟩, ⟨26283752, 0⟩⟩⟩,
  ⟨⟨![2331, 2433, 3981, 4083, 5172], 5⟩, ⟨⟨12615358, 0⟩, ⟨0, 0⟩, ⟨307664, 0⟩, ⟨32000026, 0⟩, ⟨26283752, 0⟩⟩⟩,
  ⟨⟨![4239, 4509, 7344, 8136, 8172], 9⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨153822, 0⟩, ⟨16000026, 0⟩, ⟨13141872, 0⟩⟩⟩]

theorem w150D5Samples0196Chunk01_first : w150D5Samples0196Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0196Chunk01_second : w150D5Samples0196Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0196Chunk01_third : w150D5Samples0196Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0196Chunk01_fourth : w150D5Samples0196Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0196Chunk01_fifth : w150D5Samples0196Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0196Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3732, 3900, 6456, 7248, 7464], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨153822, 0⟩, ⟨16000026, 0⟩, ⟨13141872, 0⟩⟩⟩,
  ⟨⟨![2319, 2397, 4008, 4599, 4677], 5⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨153822, 0⟩, ⟨16000026, 0⟩, ⟨13141872, 0⟩⟩⟩]

theorem w150D5Samples0196Chunk02_first : w150D5Samples0196Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0196Chunk02_second : w150D5Samples0196Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0196Chunk02_third : w150D5Samples0196Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0196Chunk02_fourth : w150D5Samples0196Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0196Chunk02_fifth : w150D5Samples0196Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0196 : List (SampleRow 5) :=
  w150D5Samples0196Chunk01 ++ w150D5Samples0196Chunk02

theorem w150D5Samples0196_first {row : SampleRow 5} (h : row ∈ w150D5Samples0196) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0196.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0196, List.all_append, Bool.and_self,
      w150D5Samples0196Chunk01_first, w150D5Samples0196Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0196_second {row : SampleRow 5} (h : row ∈ w150D5Samples0196) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0196.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0196, List.all_append, Bool.and_self,
      w150D5Samples0196Chunk01_second, w150D5Samples0196Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0196_third {row : SampleRow 5} (h : row ∈ w150D5Samples0196) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0196.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0196, List.all_append, Bool.and_self,
      w150D5Samples0196Chunk01_third, w150D5Samples0196Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0196_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0196) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0196.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0196, List.all_append, Bool.and_self,
      w150D5Samples0196Chunk01_fourth, w150D5Samples0196Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0196_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0196) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0196.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0196, List.all_append, Bool.and_self,
      w150D5Samples0196Chunk01_fifth, w150D5Samples0196Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
