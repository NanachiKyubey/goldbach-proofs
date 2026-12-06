import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0271Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6636, 6736, 6778, 6814, 9036], 10⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 125333322⟩, ⟨28664526, 0⟩⟩⟩,
  ⟨⟨![5332, 5384, 5412, 5420, 7252], 8⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615364, 0⟩, ⟨0, 261333322⟩, ⟨16477346, 0⟩⟩⟩,
  ⟨⟨![3304, 3364, 3382, 3386, 4564], 5⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615364, 0⟩, ⟨0, 261333322⟩, ⟨16477346, 0⟩⟩⟩]

theorem w150D5Samples0271Chunk01_first : w150D5Samples0271Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0271Chunk01_second : w150D5Samples0271Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0271Chunk01_third : w150D5Samples0271Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0271Chunk01_fourth : w150D5Samples0271Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0271Chunk01_fifth : w150D5Samples0271Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0271 : List (SampleRow 5) :=
  w150D5Samples0271Chunk01

theorem w150D5Samples0271_first {row : SampleRow 5} (h : row ∈ w150D5Samples0271) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0271.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0271, List.all_append, Bool.and_self,
      w150D5Samples0271Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0271_second {row : SampleRow 5} (h : row ∈ w150D5Samples0271) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0271.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0271, List.all_append, Bool.and_self,
      w150D5Samples0271Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0271_third {row : SampleRow 5} (h : row ∈ w150D5Samples0271) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0271.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0271, List.all_append, Bool.and_self,
      w150D5Samples0271Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0271_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0271) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0271.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0271, List.all_append, Bool.and_self,
      w150D5Samples0271Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0271_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0271) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0271.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0271, List.all_append, Bool.and_self,
      w150D5Samples0271Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0272Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7992, 8088, 8160, 9456, 9504], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076954⟩, ⟨53333334, 0⟩, ⟨34525206, 0⟩⟩⟩,
  ⟨⟨![10656, 11021, 11621, 12031, 12271], 16⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615404⟩, ⟨32000022, 0⟩, ⟨46825008, 0⟩⟩⟩]

theorem w150D5Samples0272Chunk01_first : w150D5Samples0272Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0272Chunk01_second : w150D5Samples0272Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0272Chunk01_third : w150D5Samples0272Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0272Chunk01_fourth : w150D5Samples0272Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0272Chunk01_fifth : w150D5Samples0272Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0272 : List (SampleRow 5) :=
  w150D5Samples0272Chunk01

theorem w150D5Samples0272_first {row : SampleRow 5} (h : row ∈ w150D5Samples0272) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0272.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0272, List.all_append, Bool.and_self,
      w150D5Samples0272Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0272_second {row : SampleRow 5} (h : row ∈ w150D5Samples0272) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0272.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0272, List.all_append, Bool.and_self,
      w150D5Samples0272Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0272_third {row : SampleRow 5} (h : row ∈ w150D5Samples0272) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0272.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0272, List.all_append, Bool.and_self,
      w150D5Samples0272Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0272_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0272) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0272.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0272, List.all_append, Bool.and_self,
      w150D5Samples0272Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0272_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0272) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0272.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0272, List.all_append, Bool.and_self,
      w150D5Samples0272Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0273Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7992, 8212, 8372, 8782, 9842], 12⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨48000016, 0⟩, ⟨43632696, 0⟩⟩⟩,
  ⟨⟨![7992, 8132, 8172, 8822, 10082], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076946⟩, ⟨0, 87999984⟩, ⟨32923082, 0⟩⟩⟩]

theorem w150D5Samples0273Chunk01_first : w150D5Samples0273Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0273Chunk01_second : w150D5Samples0273Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0273Chunk01_third : w150D5Samples0273Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0273Chunk01_fourth : w150D5Samples0273Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0273Chunk01_fifth : w150D5Samples0273Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0273 : List (SampleRow 5) :=
  w150D5Samples0273Chunk01

theorem w150D5Samples0273_first {row : SampleRow 5} (h : row ∈ w150D5Samples0273) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0273.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0273, List.all_append, Bool.and_self,
      w150D5Samples0273Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0273_second {row : SampleRow 5} (h : row ∈ w150D5Samples0273) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0273.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0273, List.all_append, Bool.and_self,
      w150D5Samples0273Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0273_third {row : SampleRow 5} (h : row ∈ w150D5Samples0273) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0273.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0273, List.all_append, Bool.and_self,
      w150D5Samples0273Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0273_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0273) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0273.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0273, List.all_append, Bool.and_self,
      w150D5Samples0273Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0273_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0273) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0273.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0273, List.all_append, Bool.and_self,
      w150D5Samples0273Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0274Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5328, 5418, 5448, 5468, 7138], 8⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538486⟩, ⟨0, 223999984⟩, ⟨22213468, 0⟩⟩⟩,
  ⟨⟨![6648, 6774, 6790, 6822, 8966], 10⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 359999984⟩, ⟨11503854, 0⟩⟩⟩,
  ⟨⟨![3312, 3384, 3390, 3402, 4512], 5⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨0, 383999984⟩, ⟨15191034, 0⟩⟩⟩]

theorem w150D5Samples0274Chunk01_first : w150D5Samples0274Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0274Chunk01_second : w150D5Samples0274Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0274Chunk01_third : w150D5Samples0274Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0274Chunk01_fourth : w150D5Samples0274Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0274Chunk01_fifth : w150D5Samples0274Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0274Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5328, 5418, 5438, 6298, 6318], 8⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076948⟩, ⟨0, 71999992⟩, ⟨28307694, 0⟩⟩⟩]

theorem w150D5Samples0274Chunk02_first : w150D5Samples0274Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0274Chunk02_second : w150D5Samples0274Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0274Chunk02_third : w150D5Samples0274Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0274Chunk02_fourth : w150D5Samples0274Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0274Chunk02_fifth : w150D5Samples0274Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0274 : List (SampleRow 5) :=
  w150D5Samples0274Chunk01 ++ w150D5Samples0274Chunk02

theorem w150D5Samples0274_first {row : SampleRow 5} (h : row ∈ w150D5Samples0274) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0274.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0274, List.all_append, Bool.and_self,
      w150D5Samples0274Chunk01_first, w150D5Samples0274Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0274_second {row : SampleRow 5} (h : row ∈ w150D5Samples0274) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0274.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0274, List.all_append, Bool.and_self,
      w150D5Samples0274Chunk01_second, w150D5Samples0274Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0274_third {row : SampleRow 5} (h : row ∈ w150D5Samples0274) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0274.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0274, List.all_append, Bool.and_self,
      w150D5Samples0274Chunk01_third, w150D5Samples0274Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0274_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0274) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0274.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0274, List.all_append, Bool.and_self,
      w150D5Samples0274Chunk01_fourth, w150D5Samples0274Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0274_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0274) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0274.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0274, List.all_append, Bool.and_self,
      w150D5Samples0274Chunk01_fifth, w150D5Samples0274Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
