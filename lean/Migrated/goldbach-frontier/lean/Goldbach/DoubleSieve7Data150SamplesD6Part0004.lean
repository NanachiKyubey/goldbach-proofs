import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0014Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5614, 5726, 5941, 6025, 6193, 6501], 10⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

theorem w150D6Samples0014Chunk01_first : w150D6Samples0014Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0014Chunk01_second : w150D6Samples0014Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0014Chunk01_third : w150D6Samples0014Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0014Chunk01_fourth : w150D6Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0014Chunk01_fifth : w150D6Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0014Chunk02 : List (SampleRow 6) := [
  ⟨⟨![3438, 3498, 3528, 3573, 3663, 3900], 6⟩, ⟨⟨0, 195384720⟩, ⟨0, 240000000⟩, ⟨0, 112307790⟩, ⟨26666810, 0⟩, ⟨112307610, 0⟩⟩⟩]

theorem w150D6Samples0014Chunk02_first : w150D6Samples0014Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0014Chunk02_second : w150D6Samples0014Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0014Chunk02_third : w150D6Samples0014Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0014Chunk02_fourth : w150D6Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0014Chunk02_fifth : w150D6Samples0014Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0014 : List (SampleRow 6) :=
  w150D6Samples0014Chunk01 ++ w150D6Samples0014Chunk02

theorem w150D6Samples0014_first {row : SampleRow 6} (h : row ∈ w150D6Samples0014) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0014.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0014, List.all_append, Bool.and_self,
      w150D6Samples0014Chunk01_first, w150D6Samples0014Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0014_second {row : SampleRow 6} (h : row ∈ w150D6Samples0014) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0014.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0014, List.all_append, Bool.and_self,
      w150D6Samples0014Chunk01_second, w150D6Samples0014Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0014_third {row : SampleRow 6} (h : row ∈ w150D6Samples0014) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0014.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0014, List.all_append, Bool.and_self,
      w150D6Samples0014Chunk01_third, w150D6Samples0014Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0014_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0014) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0014.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0014, List.all_append, Bool.and_self,
      w150D6Samples0014Chunk01_fourth, w150D6Samples0014Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0014_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0014) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0014.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0014, List.all_append, Bool.and_self,
      w150D6Samples0014Chunk01_fifth, w150D6Samples0014Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0015Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4668, 5817, 6141, 6303, 6411, 6660], 10⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 85846254⟩, ⟨101333424, 0⟩, ⟨95611044, 0⟩⟩⟩]

theorem w150D6Samples0015Chunk01_first : w150D6Samples0015Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0015Chunk01_second : w150D6Samples0015Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0015Chunk01_third : w150D6Samples0015Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0015Chunk01_fourth : w150D6Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0015Chunk01_fifth : w150D6Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0015 : List (SampleRow 6) :=
  w150D6Samples0015Chunk01

theorem w150D6Samples0015_first {row : SampleRow 6} (h : row ∈ w150D6Samples0015) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0015.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0015, List.all_append, Bool.and_self,
      w150D6Samples0015Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0015_second {row : SampleRow 6} (h : row ∈ w150D6Samples0015) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0015.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0015, List.all_append, Bool.and_self,
      w150D6Samples0015Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0015_third {row : SampleRow 6} (h : row ∈ w150D6Samples0015) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0015.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0015, List.all_append, Bool.and_self,
      w150D6Samples0015Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0015_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0015) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0015.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0015, List.all_append, Bool.and_self,
      w150D6Samples0015Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0015_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0015) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0015.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0015, List.all_append, Bool.and_self,
      w150D6Samples0015Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0016Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7632, 9168, 9744, 10032, 10368, 10656], 16⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 93077022⟩, ⟨80000092, 0⟩, ⟨101006556, 0⟩⟩⟩]

theorem w150D6Samples0016Chunk01_first : w150D6Samples0016Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0016Chunk01_second : w150D6Samples0016Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0016Chunk01_third : w150D6Samples0016Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0016Chunk01_fourth : w150D6Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0016Chunk01_fifth : w150D6Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0016 : List (SampleRow 6) :=
  w150D6Samples0016Chunk01

theorem w150D6Samples0016_first {row : SampleRow 6} (h : row ∈ w150D6Samples0016) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0016.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0016, List.all_append, Bool.and_self,
      w150D6Samples0016Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0016_second {row : SampleRow 6} (h : row ∈ w150D6Samples0016) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0016.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0016, List.all_append, Bool.and_self,
      w150D6Samples0016Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0016_third {row : SampleRow 6} (h : row ∈ w150D6Samples0016) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0016.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0016, List.all_append, Bool.and_self,
      w150D6Samples0016Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0016_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0016) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0016.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0016, List.all_append, Bool.and_self,
      w150D6Samples0016Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0016_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0016) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0016.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0016, List.all_append, Bool.and_self,
      w150D6Samples0016Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0017Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4950, 5748, 6000, 6126, 6516, 6660], 10⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 92461638⟩, ⟨82666758, 0⟩, ⟨101423008, 0⟩⟩⟩]

theorem w150D6Samples0017Chunk01_first : w150D6Samples0017Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0017Chunk01_second : w150D6Samples0017Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0017Chunk01_third : w150D6Samples0017Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0017Chunk01_fourth : w150D6Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0017Chunk01_fifth : w150D6Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0017Chunk02 : List (SampleRow 6) := [
  ⟨⟨![5300, 5420, 5660, 6420, 6540, 6660], 10⟩, ⟨⟨0, 171846254⟩, ⟨0, 240000000⟩, ⟨0, 92461638⟩, ⟨82666758, 0⟩, ⟨101423008, 0⟩⟩⟩]

theorem w150D6Samples0017Chunk02_first : w150D6Samples0017Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0017Chunk02_second : w150D6Samples0017Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0017Chunk02_third : w150D6Samples0017Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0017Chunk02_fourth : w150D6Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0017Chunk02_fifth : w150D6Samples0017Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0017 : List (SampleRow 6) :=
  w150D6Samples0017Chunk01 ++ w150D6Samples0017Chunk02

theorem w150D6Samples0017_first {row : SampleRow 6} (h : row ∈ w150D6Samples0017) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0017.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0017, List.all_append, Bool.and_self,
      w150D6Samples0017Chunk01_first, w150D6Samples0017Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0017_second {row : SampleRow 6} (h : row ∈ w150D6Samples0017) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0017.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0017, List.all_append, Bool.and_self,
      w150D6Samples0017Chunk01_second, w150D6Samples0017Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0017_third {row : SampleRow 6} (h : row ∈ w150D6Samples0017) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0017.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0017, List.all_append, Bool.and_self,
      w150D6Samples0017Chunk01_third, w150D6Samples0017Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0017_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0017) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0017.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0017, List.all_append, Bool.and_self,
      w150D6Samples0017Chunk01_fourth, w150D6Samples0017Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0017_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0017) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0017.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0017, List.all_append, Bool.and_self,
      w150D6Samples0017Chunk01_fifth, w150D6Samples0017Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
