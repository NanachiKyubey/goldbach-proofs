import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0010Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2348, 2552, 2756, 3130, 7214], 5⟩, ⟨⟨0, 6000042⟩, ⟨0, 48000000⟩, ⟨0, 4000030⟩, ⟨57333370, 0⟩, ⟨27620482, 0⟩⟩⟩,
  ⟨⟨![2382, 2722, 2926, 3028, 6942], 5⟩, ⟨⟨0, 6153886⟩, ⟨0, 48000000⟩, ⟨0, 8000028⟩, ⟨38666704, 0⟩, ⟨26076892, 0⟩⟩⟩,
  ⟨⟨![2399, 2467, 2569, 2773, 7792], 5⟩, ⟨⟨0, 10769278⟩, ⟨0, 48000000⟩, ⟨3384580, 0⟩, ⟨104000036, 0⟩, ⟨35456380, 0⟩⟩⟩]

theorem w150D5Samples0010Chunk01_first : w150D5Samples0010Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0010Chunk01_second : w150D5Samples0010Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0010Chunk01_third : w150D5Samples0010Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0010Chunk01_fourth : w150D5Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0010Chunk01_fifth : w150D5Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0010Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2518, 2620, 2824, 3130, 6908], 5⟩, ⟨⟨0, 6153886⟩, ⟨0, 48000000⟩, ⟨0, 8000028⟩, ⟨38666704, 0⟩, ⟨26076892, 0⟩⟩⟩,
  ⟨⟨![2416, 2518, 2722, 3232, 7112], 5⟩, ⟨⟨0, 11230810⟩, ⟨0, 48000000⟩, ⟨0, 8615414⟩, ⟨48000038, 0⟩, ⟨30825610, 0⟩⟩⟩,
  ⟨⟨![5670, 5787, 6036, 6387, 19320], 12⟩, ⟨⟨13615336, 0⟩, ⟨0, 0⟩, ⟨20205094, 0⟩, ⟨100000036, 0⟩, ⟨12635868, 0⟩⟩⟩]

theorem w150D5Samples0010Chunk02_first : w150D5Samples0010Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0010Chunk02_second : w150D5Samples0010Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0010Chunk02_third : w150D5Samples0010Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0010Chunk02_fourth : w150D5Samples0010Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0010Chunk02_fifth : w150D5Samples0010Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0010 : List (SampleRow 5) :=
  w150D5Samples0010Chunk01 ++ w150D5Samples0010Chunk02

theorem w150D5Samples0010_first {row : SampleRow 5} (h : row ∈ w150D5Samples0010) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0010.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0010, List.all_append, Bool.and_self,
      w150D5Samples0010Chunk01_first, w150D5Samples0010Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0010_second {row : SampleRow 5} (h : row ∈ w150D5Samples0010) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0010.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0010, List.all_append, Bool.and_self,
      w150D5Samples0010Chunk01_second, w150D5Samples0010Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0010_third {row : SampleRow 5} (h : row ∈ w150D5Samples0010) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0010.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0010, List.all_append, Bool.and_self,
      w150D5Samples0010Chunk01_third, w150D5Samples0010Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0010_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0010) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0010.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0010, List.all_append, Bool.and_self,
      w150D5Samples0010Chunk01_fourth, w150D5Samples0010Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0010_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0010) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0010.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0010, List.all_append, Bool.and_self,
      w150D5Samples0010Chunk01_fifth, w150D5Samples0010Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0011Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6120, 6199, 6391, 6628, 21462], 13⟩, ⟨⟨13615336, 0⟩, ⟨0, 0⟩, ⟨20205094, 0⟩, ⟨100000036, 0⟩, ⟨12635868, 0⟩⟩⟩,
  ⟨⟨![6006, 6047, 6125, 6248, 22374], 13⟩, ⟨⟨13615336, 0⟩, ⟨0, 0⟩, ⟨22512786, 0⟩, ⟨100000036, 0⟩, ⟨12635868, 0⟩⟩⟩,
  ⟨⟨![4137, 4148, 4181, 4214, 15720], 9⟩, ⟨⟨13615336, 0⟩, ⟨0, 0⟩, ⟨22512786, 0⟩, ⟨100000036, 0⟩, ⟨12635868, 0⟩⟩⟩]

theorem w150D5Samples0011Chunk01_first : w150D5Samples0011Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0011Chunk01_second : w150D5Samples0011Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0011Chunk01_third : w150D5Samples0011Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0011Chunk01_fourth : w150D5Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0011Chunk01_fifth : w150D5Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0011Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5060, 5180, 5240, 5328, 7992], 8⟩, ⟨⟨0, 4615414⟩, ⟨0, 0⟩, ⟨307662, 0⟩, ⟨22, 0⟩, ⟨11196138, 0⟩⟩⟩]

theorem w150D5Samples0011Chunk02_first : w150D5Samples0011Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0011Chunk02_second : w150D5Samples0011Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0011Chunk02_third : w150D5Samples0011Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0011Chunk02_fourth : w150D5Samples0011Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0011Chunk02_fifth : w150D5Samples0011Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0011 : List (SampleRow 5) :=
  w150D5Samples0011Chunk01 ++ w150D5Samples0011Chunk02

theorem w150D5Samples0011_first {row : SampleRow 5} (h : row ∈ w150D5Samples0011) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0011.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0011, List.all_append, Bool.and_self,
      w150D5Samples0011Chunk01_first, w150D5Samples0011Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0011_second {row : SampleRow 5} (h : row ∈ w150D5Samples0011) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0011.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0011, List.all_append, Bool.and_self,
      w150D5Samples0011Chunk01_second, w150D5Samples0011Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0011_third {row : SampleRow 5} (h : row ∈ w150D5Samples0011) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0011.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0011, List.all_append, Bool.and_self,
      w150D5Samples0011Chunk01_third, w150D5Samples0011Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0011_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0011) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0011.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0011, List.all_append, Bool.and_self,
      w150D5Samples0011Chunk01_fourth, w150D5Samples0011Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0011_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0011) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0011.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0011, List.all_append, Bool.and_self,
      w150D5Samples0011Chunk01_fifth, w150D5Samples0011Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0012Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7106, 7550, 7772, 7992, 12780], 12⟩, ⟨⟨0, 4615414⟩, ⟨0, 0⟩, ⟨307662, 0⟩, ⟨22, 0⟩, ⟨11196138, 0⟩⟩⟩,
  ⟨⟨![6688, 7360, 7696, 7992, 13464], 12⟩, ⟨⟨0, 4730800⟩, ⟨0, 0⟩, ⟨192276, 0⟩, ⟨22, 0⟩, ⟨11196138, 0⟩⟩⟩]

theorem w150D5Samples0012Chunk01_first : w150D5Samples0012Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0012Chunk01_second : w150D5Samples0012Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0012Chunk01_third : w150D5Samples0012Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0012Chunk01_fourth : w150D5Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0012Chunk01_fifth : w150D5Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0012 : List (SampleRow 5) :=
  w150D5Samples0012Chunk01

theorem w150D5Samples0012_first {row : SampleRow 5} (h : row ∈ w150D5Samples0012) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0012.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0012, List.all_append, Bool.and_self,
      w150D5Samples0012Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0012_second {row : SampleRow 5} (h : row ∈ w150D5Samples0012) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0012.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0012, List.all_append, Bool.and_self,
      w150D5Samples0012Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0012_third {row : SampleRow 5} (h : row ∈ w150D5Samples0012) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0012.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0012, List.all_append, Bool.and_self,
      w150D5Samples0012Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0012_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0012) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0012.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0012, List.all_append, Bool.and_self,
      w150D5Samples0012Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0012_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0012) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0012.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0012, List.all_append, Bool.and_self,
      w150D5Samples0012Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0013Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3732, 5070, 5154, 5328, 9516], 8⟩, ⟨⟨7999970, 0⟩, ⟨0, 0⟩, ⟨7999968, 0⟩, ⟨26666688, 0⟩, ⟨25828614, 0⟩⟩⟩,
  ⟨⟨![6234, 6990, 7752, 7992, 14232], 12⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨3230738, 0⟩, ⟨14666688, 0⟩, ⟨21820068, 0⟩⟩⟩]

theorem w150D5Samples0013Chunk01_first : w150D5Samples0013Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0013Chunk01_second : w150D5Samples0013Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0013Chunk01_third : w150D5Samples0013Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0013Chunk01_fourth : w150D5Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0013Chunk01_fifth : w150D5Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0013 : List (SampleRow 5) :=
  w150D5Samples0013Chunk01

theorem w150D5Samples0013_first {row : SampleRow 5} (h : row ∈ w150D5Samples0013) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0013.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0013, List.all_append, Bool.and_self,
      w150D5Samples0013Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0013_second {row : SampleRow 5} (h : row ∈ w150D5Samples0013) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0013.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0013, List.all_append, Bool.and_self,
      w150D5Samples0013Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0013_third {row : SampleRow 5} (h : row ∈ w150D5Samples0013) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0013.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0013, List.all_append, Bool.and_self,
      w150D5Samples0013Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0013_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0013) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0013.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0013, List.all_append, Bool.and_self,
      w150D5Samples0013Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0013_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0013) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0013.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0013, List.all_append, Bool.and_self,
      w150D5Samples0013Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
