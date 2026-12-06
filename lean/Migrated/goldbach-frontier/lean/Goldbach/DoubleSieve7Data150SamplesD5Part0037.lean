import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0188Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6277, 7321, 8989, 10556, 13657], 13⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨1307668, 0⟩, ⟨17111146, 0⟩, ⟨18887600, 0⟩⟩⟩,
  ⟨⟨![2331, 2535, 3675, 4032, 5427], 5⟩, ⟨⟨10307666, 0⟩, ⟨0, 0⟩, ⟨0, 846176⟩, ⟨17111146, 0⟩, ⟨32029480, 0⟩⟩⟩,
  ⟨⟨![5573, 5801, 7527, 8866, 11833], 11⟩, ⟨⟨1692282, 0⟩, ⟨0, 0⟩, ⟨10846130, 0⟩, ⟨6444480, 0⟩, ⟨10567088, 0⟩⟩⟩]

theorem w150D5Samples0188Chunk01_first : w150D5Samples0188Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0188Chunk01_second : w150D5Samples0188Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0188Chunk01_third : w150D5Samples0188Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0188Chunk01_fourth : w150D5Samples0188Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0188Chunk01_fifth : w150D5Samples0188Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0188 : List (SampleRow 5) :=
  w150D5Samples0188Chunk01

theorem w150D5Samples0188_first {row : SampleRow 5} (h : row ∈ w150D5Samples0188) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0188.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0188, List.all_append, Bool.and_self,
      w150D5Samples0188Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0188_second {row : SampleRow 5} (h : row ∈ w150D5Samples0188) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0188.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0188, List.all_append, Bool.and_self,
      w150D5Samples0188Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0188_third {row : SampleRow 5} (h : row ∈ w150D5Samples0188) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0188.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0188, List.all_append, Bool.and_self,
      w150D5Samples0188Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0188_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0188) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0188.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0188, List.all_append, Bool.and_self,
      w150D5Samples0188Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0188_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0188) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0188.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0188, List.all_append, Bool.and_self,
      w150D5Samples0188Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0189Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2382, 2484, 3573, 4032, 5529], 5⟩, ⟨⟨5692282, 0⟩, ⟨0, 0⟩, ⟨8692286, 0⟩, ⟨6444480, 0⟩, ⟨23708968, 0⟩⟩⟩,
  ⟨⟨![4056, 4888, 5424, 6304, 8128], 8⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨3615360, 0⟩, ⟨17111146, 0⟩, ⟨18000848, 0⟩⟩⟩,
  ⟨⟨![3344, 3368, 4064, 4724, 6100], 6⟩, ⟨⟨1692282, 0⟩, ⟨0, 0⟩, ⟨13153822, 0⟩, ⟨6444480, 0⟩, ⟨9680336, 0⟩⟩⟩]

theorem w150D5Samples0189Chunk01_first : w150D5Samples0189Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0189Chunk01_second : w150D5Samples0189Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0189Chunk01_third : w150D5Samples0189Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0189Chunk01_fourth : w150D5Samples0189Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0189Chunk01_fifth : w150D5Samples0189Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0189Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4261, 4575, 6108, 7388, 10068], 9⟩, ⟨⟨2307664, 0⟩, ⟨0, 0⟩, ⟨11461514, 0⟩, ⟨6444480, 0⟩, ⟨10567088, 0⟩⟩⟩]

theorem w150D5Samples0189Chunk02_first : w150D5Samples0189Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0189Chunk02_second : w150D5Samples0189Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0189Chunk02_third : w150D5Samples0189Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0189Chunk02_fourth : w150D5Samples0189Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0189Chunk02_fifth : w150D5Samples0189Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0189 : List (SampleRow 5) :=
  w150D5Samples0189Chunk01 ++ w150D5Samples0189Chunk02

theorem w150D5Samples0189_first {row : SampleRow 5} (h : row ∈ w150D5Samples0189) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0189.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0189, List.all_append, Bool.and_self,
      w150D5Samples0189Chunk01_first, w150D5Samples0189Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0189_second {row : SampleRow 5} (h : row ∈ w150D5Samples0189) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0189.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0189, List.all_append, Bool.and_self,
      w150D5Samples0189Chunk01_second, w150D5Samples0189Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0189_third {row : SampleRow 5} (h : row ∈ w150D5Samples0189) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0189.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0189, List.all_append, Bool.and_self,
      w150D5Samples0189Chunk01_third, w150D5Samples0189Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0189_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0189) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0189.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0189, List.all_append, Bool.and_self,
      w150D5Samples0189Chunk01_fourth, w150D5Samples0189Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0189_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0189) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0189.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0189, List.all_append, Bool.and_self,
      w150D5Samples0189Chunk01_fifth, w150D5Samples0189Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0190Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5167, 5469, 7668, 8948, 12348], 11⟩, ⟨⟨2307664, 0⟩, ⟨0, 0⟩, ⟨5307670, 0⟩, ⟨6444480, 0⟩, ⟨23708968, 0⟩⟩⟩,
  ⟨⟨![3710, 3834, 5532, 6412, 9312], 8⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨1769206, 0⟩, ⟨6444480, 0⟩, ⟨23708968, 0⟩⟩⟩,
  ⟨⟨![2293, 2319, 3406, 3956, 6026], 5⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨1769206, 0⟩, ⟨0, 1555520⟩, ⟨23708968, 0⟩⟩⟩]

theorem w150D5Samples0190Chunk01_first : w150D5Samples0190Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0190Chunk01_second : w150D5Samples0190Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0190Chunk01_third : w150D5Samples0190Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0190Chunk01_fourth : w150D5Samples0190Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0190Chunk01_fifth : w150D5Samples0190Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0190 : List (SampleRow 5) :=
  w150D5Samples0190Chunk01

theorem w150D5Samples0190_first {row : SampleRow 5} (h : row ∈ w150D5Samples0190) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0190.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0190, List.all_append, Bool.and_self,
      w150D5Samples0190Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0190_second {row : SampleRow 5} (h : row ∈ w150D5Samples0190) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0190.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0190, List.all_append, Bool.and_self,
      w150D5Samples0190Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0190_third {row : SampleRow 5} (h : row ∈ w150D5Samples0190) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0190.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0190, List.all_append, Bool.and_self,
      w150D5Samples0190Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0190_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0190) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0190.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0190, List.all_append, Bool.and_self,
      w150D5Samples0190Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0190_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0190) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0190.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0190, List.all_append, Bool.and_self,
      w150D5Samples0190Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0191Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7931, 9201, 11492, 14456, 14520], 16⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777812, 0⟩, ⟨15541446, 0⟩⟩⟩,
  ⟨⟨![4068, 4876, 5424, 7208, 7224], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨3615364, 0⟩, ⟨11777812, 0⟩, ⟨14654694, 0⟩⟩⟩]

theorem w150D5Samples0191Chunk01_first : w150D5Samples0191Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0191Chunk01_second : w150D5Samples0191Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0191Chunk01_third : w150D5Samples0191Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0191Chunk01_fourth : w150D5Samples0191Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0191Chunk01_fifth : w150D5Samples0191Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0191 : List (SampleRow 5) :=
  w150D5Samples0191Chunk01

theorem w150D5Samples0191_first {row : SampleRow 5} (h : row ∈ w150D5Samples0191) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0191.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0191, List.all_append, Bool.and_self,
      w150D5Samples0191Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0191_second {row : SampleRow 5} (h : row ∈ w150D5Samples0191) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0191.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0191, List.all_append, Bool.and_self,
      w150D5Samples0191Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0191_third {row : SampleRow 5} (h : row ∈ w150D5Samples0191) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0191.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0191, List.all_append, Bool.and_self,
      w150D5Samples0191Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0191_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0191) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0191.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0191, List.all_append, Bool.and_self,
      w150D5Samples0191Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0191_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0191) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0191.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0191, List.all_append, Bool.and_self,
      w150D5Samples0191Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0192Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7666, 8406, 11660, 14496, 15372], 16⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777812, 0⟩, ⟨15541446, 0⟩⟩⟩,
  ⟨⟨![3740, 3924, 5592, 7248, 8296], 8⟩, ⟨⟨6307674, 0⟩, ⟨0, 0⟩, ⟨1307672, 0⟩, ⟨11777812, 0⟩, ⟨15541446, 0⟩⟩⟩]

theorem w150D5Samples0192Chunk01_first : w150D5Samples0192Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0192Chunk01_second : w150D5Samples0192Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0192Chunk01_third : w150D5Samples0192Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0192Chunk01_fourth : w150D5Samples0192Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0192Chunk01_fifth : w150D5Samples0192Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0192 : List (SampleRow 5) :=
  w150D5Samples0192Chunk01

theorem w150D5Samples0192_first {row : SampleRow 5} (h : row ∈ w150D5Samples0192) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0192.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0192, List.all_append, Bool.and_self,
      w150D5Samples0192Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0192_second {row : SampleRow 5} (h : row ∈ w150D5Samples0192) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0192.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0192, List.all_append, Bool.and_self,
      w150D5Samples0192Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0192_third {row : SampleRow 5} (h : row ∈ w150D5Samples0192) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0192.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0192, List.all_append, Bool.and_self,
      w150D5Samples0192Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0192_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0192) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0192.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0192, List.all_append, Bool.and_self,
      w150D5Samples0192Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0192_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0192) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0192.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0192, List.all_append, Bool.and_self,
      w150D5Samples0192Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
