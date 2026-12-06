import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0371Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4570, 5540, 5630, 5650, 6740, 7870], 10⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 82461638⟩, ⟨60666770, 0⟩, ⟨84713172, 0⟩⟩⟩]

theorem w150D6Samples0371Chunk01_first : w150D6Samples0371Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0371Chunk01_second : w150D6Samples0371Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0371Chunk01_third : w150D6Samples0371Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0371Chunk01_fourth : w150D6Samples0371Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0371Chunk01_fifth : w150D6Samples0371Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0371 : List (SampleRow 6) :=
  w150D6Samples0371Chunk01

theorem w150D6Samples0371_first {row : SampleRow 6} (h : row ∈ w150D6Samples0371) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0371.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0371, List.all_append, Bool.and_self,
      w150D6Samples0371Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0371_second {row : SampleRow 6} (h : row ∈ w150D6Samples0371) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0371.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0371, List.all_append, Bool.and_self,
      w150D6Samples0371Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0371_third {row : SampleRow 6} (h : row ∈ w150D6Samples0371) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0371.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0371, List.all_append, Bool.and_self,
      w150D6Samples0371Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0371_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0371) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0371.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0371, List.all_append, Bool.and_self,
      w150D6Samples0371Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0371_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0371) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0371.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0371, List.all_append, Bool.and_self,
      w150D6Samples0371Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0372Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7326, 8920, 8970, 8990, 10788, 12606], 16⟩, ⟨⟨0, 179692398⟩, ⟨0, 240000000⟩, ⟨0, 78153946⟩, ⟨60666770, 0⟩, ⟨78956334, 0⟩⟩⟩]

theorem w150D6Samples0372Chunk01_first : w150D6Samples0372Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0372Chunk01_second : w150D6Samples0372Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0372Chunk01_third : w150D6Samples0372Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0372Chunk01_fourth : w150D6Samples0372Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0372Chunk01_fifth : w150D6Samples0372Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0372 : List (SampleRow 6) :=
  w150D6Samples0372Chunk01

theorem w150D6Samples0372_first {row : SampleRow 6} (h : row ∈ w150D6Samples0372) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0372.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0372, List.all_append, Bool.and_self,
      w150D6Samples0372Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0372_second {row : SampleRow 6} (h : row ∈ w150D6Samples0372) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0372.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0372, List.all_append, Bool.and_self,
      w150D6Samples0372Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0372_third {row : SampleRow 6} (h : row ∈ w150D6Samples0372) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0372.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0372, List.all_append, Bool.and_self,
      w150D6Samples0372Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0372_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0372) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0372.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0372, List.all_append, Bool.and_self,
      w150D6Samples0372Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0372_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0372) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0372.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0372, List.all_append, Bool.and_self,
      w150D6Samples0372Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0373Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7550, 7804, 8152, 10386, 10784, 12924], 16⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 96923176⟩, ⟨78000104, 0⟩, ⟨99821292, 0⟩⟩⟩]

theorem w150D6Samples0373Chunk01_first : w150D6Samples0373Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0373Chunk01_second : w150D6Samples0373Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0373Chunk01_third : w150D6Samples0373Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0373Chunk01_fourth : w150D6Samples0373Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0373Chunk01_fifth : w150D6Samples0373Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0373 : List (SampleRow 6) :=
  w150D6Samples0373Chunk01

theorem w150D6Samples0373_first {row : SampleRow 6} (h : row ∈ w150D6Samples0373) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0373.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0373, List.all_append, Bool.and_self,
      w150D6Samples0373Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0373_second {row : SampleRow 6} (h : row ∈ w150D6Samples0373) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0373.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0373, List.all_append, Bool.and_self,
      w150D6Samples0373Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0373_third {row : SampleRow 6} (h : row ∈ w150D6Samples0373) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0373.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0373, List.all_append, Bool.and_self,
      w150D6Samples0373Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0373_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0373) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0373.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0373, List.all_append, Bool.and_self,
      w150D6Samples0373Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0373_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0373) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0373.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0373, List.all_append, Bool.and_self,
      w150D6Samples0373Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0374Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5782, 5864, 6028, 7838, 8092, 9596], 12⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 101230868⟩, ⟨78000104, 0⟩, ⟨105578130, 0⟩⟩⟩]

theorem w150D6Samples0374Chunk01_first : w150D6Samples0374Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0374Chunk01_second : w150D6Samples0374Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0374Chunk01_third : w150D6Samples0374Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0374Chunk01_fourth : w150D6Samples0374Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0374Chunk01_fifth : w150D6Samples0374Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0374 : List (SampleRow 6) :=
  w150D6Samples0374Chunk01

theorem w150D6Samples0374_first {row : SampleRow 6} (h : row ∈ w150D6Samples0374) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0374.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0374, List.all_append, Bool.and_self,
      w150D6Samples0374Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0374_second {row : SampleRow 6} (h : row ∈ w150D6Samples0374) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0374.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0374, List.all_append, Bool.and_self,
      w150D6Samples0374Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0374_third {row : SampleRow 6} (h : row ∈ w150D6Samples0374) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0374.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0374, List.all_append, Bool.and_self,
      w150D6Samples0374Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0374_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0374) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0374.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0374, List.all_append, Bool.and_self,
      w150D6Samples0374Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0374_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0374) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0374.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0374, List.all_append, Bool.and_self,
      w150D6Samples0374Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0375Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8544, 8604, 9216, 11604, 12132, 14700], 18⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 92615484⟩, ⟨78000104, 0⟩, ⟨94064454, 0⟩⟩⟩]

theorem w150D6Samples0375Chunk01_first : w150D6Samples0375Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0375Chunk01_second : w150D6Samples0375Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0375Chunk01_third : w150D6Samples0375Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0375Chunk01_fourth : w150D6Samples0375Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0375Chunk01_fifth : w150D6Samples0375Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0375 : List (SampleRow 6) :=
  w150D6Samples0375Chunk01

theorem w150D6Samples0375_first {row : SampleRow 6} (h : row ∈ w150D6Samples0375) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0375.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0375, List.all_append, Bool.and_self,
      w150D6Samples0375Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0375_second {row : SampleRow 6} (h : row ∈ w150D6Samples0375) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0375.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0375, List.all_append, Bool.and_self,
      w150D6Samples0375Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0375_third {row : SampleRow 6} (h : row ∈ w150D6Samples0375) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0375.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0375, List.all_append, Bool.and_self,
      w150D6Samples0375Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0375_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0375) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0375.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0375, List.all_append, Bool.and_self,
      w150D6Samples0375Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0375_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0375) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0375.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0375, List.all_append, Bool.and_self,
      w150D6Samples0375Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0376Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7724, 7764, 7804, 10172, 10784, 13352], 16⟩, ⟨⟨0, 180153938⟩, ⟨0, 240000000⟩, ⟨0, 88307792⟩, ⟨78000104, 0⟩, ⟨88307616, 0⟩⟩⟩]

theorem w150D6Samples0376Chunk01_first : w150D6Samples0376Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0376Chunk01_second : w150D6Samples0376Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0376Chunk01_third : w150D6Samples0376Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0376Chunk01_fourth : w150D6Samples0376Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0376Chunk01_fifth : w150D6Samples0376Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0376 : List (SampleRow 6) :=
  w150D6Samples0376Chunk01

theorem w150D6Samples0376_first {row : SampleRow 6} (h : row ∈ w150D6Samples0376) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0376.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0376, List.all_append, Bool.and_self,
      w150D6Samples0376Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0376_second {row : SampleRow 6} (h : row ∈ w150D6Samples0376) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0376.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0376, List.all_append, Bool.and_self,
      w150D6Samples0376Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0376_third {row : SampleRow 6} (h : row ∈ w150D6Samples0376) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0376.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0376, List.all_append, Bool.and_self,
      w150D6Samples0376Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0376_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0376) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0376.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0376, List.all_append, Bool.and_self,
      w150D6Samples0376Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0376_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0376) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0376.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0376, List.all_append, Bool.and_self,
      w150D6Samples0376Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
