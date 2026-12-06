import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0055Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5315, 5956, 5995, 6844, 6922, 8568], 11⟩, ⟨⟨0, 156615490⟩, ⟨0, 240000000⟩, ⟨0, 76307786⟩, ⟨108666800, 0⟩, ⟨81637538, 0⟩⟩⟩]

theorem w150D6Samples0055Chunk01_first : w150D6Samples0055Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0055Chunk01_second : w150D6Samples0055Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0055Chunk01_third : w150D6Samples0055Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0055Chunk01_fourth : w150D6Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0055Chunk01_fifth : w150D6Samples0055Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0055Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4755, 5424, 5580, 6288, 6366, 7587], 10⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 69077016⟩, ⟨104222356, 0⟩, ⟨75755916, 0⟩⟩⟩]

theorem w150D6Samples0055Chunk02_first : w150D6Samples0055Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0055Chunk02_second : w150D6Samples0055Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0055Chunk02_third : w150D6Samples0055Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0055Chunk02_fourth : w150D6Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0055Chunk02_fifth : w150D6Samples0055Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0055 : List (SampleRow 6) :=
  w150D6Samples0055Chunk01 ++ w150D6Samples0055Chunk02

theorem w150D6Samples0055_first {row : SampleRow 6} (h : row ∈ w150D6Samples0055) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0055.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0055, List.all_append, Bool.and_self,
      w150D6Samples0055Chunk01_first, w150D6Samples0055Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0055_second {row : SampleRow 6} (h : row ∈ w150D6Samples0055) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0055.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0055, List.all_append, Bool.and_self,
      w150D6Samples0055Chunk01_second, w150D6Samples0055Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0055_third {row : SampleRow 6} (h : row ∈ w150D6Samples0055) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0055.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0055, List.all_append, Bool.and_self,
      w150D6Samples0055Chunk01_third, w150D6Samples0055Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0055_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0055) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0055.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0055, List.all_append, Bool.and_self,
      w150D6Samples0055Chunk01_fourth, w150D6Samples0055Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0055_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0055) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0055.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0055, List.all_append, Bool.and_self,
      w150D6Samples0055Chunk01_fifth, w150D6Samples0055Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0056Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8658, 9438, 10389, 11124, 11334, 13857], 18⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 67615478⟩, ⟨100444578, 0⟩, ⟨72690958, 0⟩⟩⟩]

theorem w150D6Samples0056Chunk01_first : w150D6Samples0056Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0056Chunk01_second : w150D6Samples0056Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0056Chunk01_third : w150D6Samples0056Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0056Chunk01_fourth : w150D6Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0056Chunk01_fifth : w150D6Samples0056Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0056 : List (SampleRow 6) :=
  w150D6Samples0056Chunk01

theorem w150D6Samples0056_first {row : SampleRow 6} (h : row ∈ w150D6Samples0056) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0056.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0056, List.all_append, Bool.and_self,
      w150D6Samples0056Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0056_second {row : SampleRow 6} (h : row ∈ w150D6Samples0056) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0056.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0056, List.all_append, Bool.and_self,
      w150D6Samples0056Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0056_third {row : SampleRow 6} (h : row ∈ w150D6Samples0056) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0056.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0056, List.all_append, Bool.and_self,
      w150D6Samples0056Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0056_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0056) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0056.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0056, List.all_append, Bool.and_self,
      w150D6Samples0056Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0056_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0056) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0056.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0056, List.all_append, Bool.and_self,
      w150D6Samples0056Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0057Chunk01 : List (SampleRow 6) := [
  ⟨⟨![8397, 9147, 9525, 10386, 10518, 13227], 17⟩, ⟨⟨0, 156153950⟩, ⟨0, 240000000⟩, ⟨0, 66153940⟩, ⟨96666800, 0⟩, ⟨69626000, 0⟩⟩⟩]

theorem w150D6Samples0057Chunk01_first : w150D6Samples0057Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0057Chunk01_second : w150D6Samples0057Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0057Chunk01_third : w150D6Samples0057Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0057Chunk01_fourth : w150D6Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0057Chunk01_fifth : w150D6Samples0057Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0057 : List (SampleRow 6) :=
  w150D6Samples0057Chunk01

theorem w150D6Samples0057_first {row : SampleRow 6} (h : row ∈ w150D6Samples0057) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0057.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0057, List.all_append, Bool.and_self,
      w150D6Samples0057Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0057_second {row : SampleRow 6} (h : row ∈ w150D6Samples0057) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0057.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0057, List.all_append, Bool.and_self,
      w150D6Samples0057Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0057_third {row : SampleRow 6} (h : row ∈ w150D6Samples0057) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0057.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0057, List.all_append, Bool.and_self,
      w150D6Samples0057Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0057_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0057) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0057.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0057, List.all_append, Bool.and_self,
      w150D6Samples0057Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0057_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0057) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0057.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0057, List.all_append, Bool.and_self,
      w150D6Samples0057Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0058Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6616, 8145, 8497, 8673, 8905, 9564], 14⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 76615476⟩, ⟨97777914, 0⟩, ⟨85806772, 0⟩⟩⟩]

theorem w150D6Samples0058Chunk01_first : w150D6Samples0058Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0058Chunk01_second : w150D6Samples0058Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0058Chunk01_third : w150D6Samples0058Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0058Chunk01_fourth : w150D6Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0058Chunk01_fifth : w150D6Samples0058Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0058Chunk02 : List (SampleRow 6) := [
  ⟨⟨![2796, 3420, 3600, 3690, 3840, 4254], 6⟩, ⟨⟨0, 164000102⟩, ⟨0, 240000000⟩, ⟨0, 75153938⟩, ⟨94000136, 0⟩, ⟨82741814, 0⟩⟩⟩]

theorem w150D6Samples0058Chunk02_first : w150D6Samples0058Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0058Chunk02_second : w150D6Samples0058Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0058Chunk02_third : w150D6Samples0058Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0058Chunk02_fourth : w150D6Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0058Chunk02_fifth : w150D6Samples0058Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0058 : List (SampleRow 6) :=
  w150D6Samples0058Chunk01 ++ w150D6Samples0058Chunk02

theorem w150D6Samples0058_first {row : SampleRow 6} (h : row ∈ w150D6Samples0058) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0058.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0058, List.all_append, Bool.and_self,
      w150D6Samples0058Chunk01_first, w150D6Samples0058Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0058_second {row : SampleRow 6} (h : row ∈ w150D6Samples0058) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0058.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0058, List.all_append, Bool.and_self,
      w150D6Samples0058Chunk01_second, w150D6Samples0058Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0058_third {row : SampleRow 6} (h : row ∈ w150D6Samples0058) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0058.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0058, List.all_append, Bool.and_self,
      w150D6Samples0058Chunk01_third, w150D6Samples0058Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0058_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0058) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0058.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0058, List.all_append, Bool.and_self,
      w150D6Samples0058Chunk01_fourth, w150D6Samples0058Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0058_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0058) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0058.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0058, List.all_append, Bool.and_self,
      w150D6Samples0058Chunk01_fifth, w150D6Samples0058Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
