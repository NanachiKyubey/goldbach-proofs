import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0264Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8536, 8848, 10468, 10500, 11324, 11524], 17⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92846242⟩, ⟨46666762, 0⟩, ⟨102205934, 0⟩⟩⟩]

theorem w150D6Samples0264Chunk01_first : w150D6Samples0264Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0264Chunk01_second : w150D6Samples0264Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0264Chunk01_third : w150D6Samples0264Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0264Chunk01_fourth : w150D6Samples0264Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0264Chunk01_fifth : w150D6Samples0264Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0264 : List (SampleRow 6) :=
  w150D6Samples0264Chunk01

theorem w150D6Samples0264_first {row : SampleRow 6} (h : row ∈ w150D6Samples0264) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0264.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0264, List.all_append, Bool.and_self,
      w150D6Samples0264Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0264_second {row : SampleRow 6} (h : row ∈ w150D6Samples0264) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0264.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0264, List.all_append, Bool.and_self,
      w150D6Samples0264Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0264_third {row : SampleRow 6} (h : row ∈ w150D6Samples0264) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0264.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0264, List.all_append, Bool.and_self,
      w150D6Samples0264Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0264_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0264) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0264.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0264, List.all_append, Bool.and_self,
      w150D6Samples0264Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0264_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0264) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0264.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0264, List.all_append, Bool.and_self,
      w150D6Samples0264Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0265Chunk01 : List (SampleRow 6) := [
  ⟨⟨![12254, 12470, 14594, 14810, 15984, 16288], 24⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92000088⟩, ⟨40222318, 0⟩, ⟨98724524, 0⟩⟩⟩]

theorem w150D6Samples0265Chunk01_first : w150D6Samples0265Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0265Chunk01_second : w150D6Samples0265Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0265Chunk01_third : w150D6Samples0265Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0265Chunk01_fourth : w150D6Samples0265Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0265Chunk01_fifth : w150D6Samples0265Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0265 : List (SampleRow 6) :=
  w150D6Samples0265Chunk01

theorem w150D6Samples0265_first {row : SampleRow 6} (h : row ∈ w150D6Samples0265) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0265.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0265, List.all_append, Bool.and_self,
      w150D6Samples0265Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0265_second {row : SampleRow 6} (h : row ∈ w150D6Samples0265) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0265.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0265, List.all_append, Bool.and_self,
      w150D6Samples0265Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0265_third {row : SampleRow 6} (h : row ∈ w150D6Samples0265) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0265.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0265, List.all_append, Bool.and_self,
      w150D6Samples0265Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0265_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0265) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0265.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0265, List.all_append, Bool.and_self,
      w150D6Samples0265Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0265_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0265) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0265.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0265, List.all_append, Bool.and_self,
      w150D6Samples0265Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0266Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8264, 8296, 9624, 9912, 10656, 10848], 16⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 92846242⟩, ⟨46666762, 0⟩, ⟨102205934, 0⟩⟩⟩]

theorem w150D6Samples0266Chunk01_first : w150D6Samples0266Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0266Chunk01_second : w150D6Samples0266Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0266Chunk01_third : w150D6Samples0266Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0266Chunk01_fourth : w150D6Samples0266Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0266Chunk01_fifth : w150D6Samples0266Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0266 : List (SampleRow 6) :=
  w150D6Samples0266Chunk01

theorem w150D6Samples0266_first {row : SampleRow 6} (h : row ∈ w150D6Samples0266) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0266.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0266, List.all_append, Bool.and_self,
      w150D6Samples0266Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0266_second {row : SampleRow 6} (h : row ∈ w150D6Samples0266) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0266.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0266, List.all_append, Bool.and_self,
      w150D6Samples0266Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0266_third {row : SampleRow 6} (h : row ∈ w150D6Samples0266) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0266.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0266, List.all_append, Bool.and_self,
      w150D6Samples0266Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0266_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0266) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0266.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0266, List.all_append, Bool.and_self,
      w150D6Samples0266Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0266_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0266) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0266.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0266, List.all_append, Bool.and_self,
      w150D6Samples0266Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0267Chunk01 : List (SampleRow 6) := [
  ⟨⟨![13352, 13464, 15798, 15910, 17316, 17760], 26⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 91153934⟩, ⟨33777874, 0⟩, ⟨95243114, 0⟩⟩⟩]

theorem w150D6Samples0267Chunk01_first : w150D6Samples0267Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0267Chunk01_second : w150D6Samples0267Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0267Chunk01_third : w150D6Samples0267Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0267Chunk01_fourth : w150D6Samples0267Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0267Chunk01_fifth : w150D6Samples0267Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0267 : List (SampleRow 6) :=
  w150D6Samples0267Chunk01

theorem w150D6Samples0267_first {row : SampleRow 6} (h : row ∈ w150D6Samples0267) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0267.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0267, List.all_append, Bool.and_self,
      w150D6Samples0267Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0267_second {row : SampleRow 6} (h : row ∈ w150D6Samples0267) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0267.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0267, List.all_append, Bool.and_self,
      w150D6Samples0267Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0267_third {row : SampleRow 6} (h : row ∈ w150D6Samples0267) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0267.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0267, List.all_append, Bool.and_self,
      w150D6Samples0267Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0267_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0267) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0267.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0267, List.all_append, Bool.and_self,
      w150D6Samples0267Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0267_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0267) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0267.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0267, List.all_append, Bool.and_self,
      w150D6Samples0267Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0268Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5544, 5580, 5634, 5670, 6660, 6912], 10⟩, ⟨⟨0, 190153934⟩, ⟨0, 240000000⟩, ⟨0, 90307780⟩, ⟨27333430, 0⟩, ⟨91761704, 0⟩⟩⟩]

theorem w150D6Samples0268Chunk01_first : w150D6Samples0268Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0268Chunk01_second : w150D6Samples0268Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0268Chunk01_third : w150D6Samples0268Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0268Chunk01_fourth : w150D6Samples0268Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0268Chunk01_fifth : w150D6Samples0268Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0268Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5506, 5670, 5686, 5702, 6660, 6776], 10⟩, ⟨⟨0, 195384702⟩, ⟨0, 240000000⟩, ⟨0, 95461626⟩, ⟨30000096, 0⟩, ⟨105112130, 0⟩⟩⟩]

theorem w150D6Samples0268Chunk02_first : w150D6Samples0268Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0268Chunk02_second : w150D6Samples0268Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0268Chunk02_third : w150D6Samples0268Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0268Chunk02_fourth : w150D6Samples0268Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0268Chunk02_fifth : w150D6Samples0268Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0268 : List (SampleRow 6) :=
  w150D6Samples0268Chunk01 ++ w150D6Samples0268Chunk02

theorem w150D6Samples0268_first {row : SampleRow 6} (h : row ∈ w150D6Samples0268) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0268.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0268, List.all_append, Bool.and_self,
      w150D6Samples0268Chunk01_first, w150D6Samples0268Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0268_second {row : SampleRow 6} (h : row ∈ w150D6Samples0268) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0268.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0268, List.all_append, Bool.and_self,
      w150D6Samples0268Chunk01_second, w150D6Samples0268Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0268_third {row : SampleRow 6} (h : row ∈ w150D6Samples0268) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0268.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0268, List.all_append, Bool.and_self,
      w150D6Samples0268Chunk01_third, w150D6Samples0268Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0268_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0268) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0268.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0268, List.all_append, Bool.and_self,
      w150D6Samples0268Chunk01_fourth, w150D6Samples0268Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0268_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0268) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0268.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0268, List.all_append, Bool.and_self,
      w150D6Samples0268Chunk01_fifth, w150D6Samples0268Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
