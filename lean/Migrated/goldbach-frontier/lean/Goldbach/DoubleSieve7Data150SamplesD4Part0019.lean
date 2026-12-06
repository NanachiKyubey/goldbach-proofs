import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Samples0063Chunk01 : List (SampleRow 4) := [
  ⟨⟨![3894, 4524, 4548, 5034], 5⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5710, 7228, 7260, 8602], 8⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2712, 3604, 3612, 4472], 4⟩, ⟨⟨615382, 0⟩, ⟨0, 0⟩, ⟨615384, 0⟩, ⟨6, 0⟩, ⟨1692308, 0⟩⟩⟩,
  ⟨⟨![7384, 9060, 9582, 9974], 10⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4240, 5436, 5656, 6268], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0063Chunk01_first : w150D4Samples0063Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0063Chunk01_second : w150D4Samples0063Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0063Chunk01_third : w150D4Samples0063Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0063Chunk01_fourth : w150D4Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0063Chunk01_fifth : w150D4Samples0063Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0063Chunk02 : List (SampleRow 4) := [
  ⟨⟨![7176, 9377, 9596, 9851], 10⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2790, 3691, 3777, 4142], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3578, 3590, 3596, 3636], 4⟩, ⟨⟨21384608, 0⟩, ⟨32000000, 0⟩, ⟨21384612, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5169, 5295, 5358, 5778], 6⟩, ⟨⟨21384608, 0⟩, ⟨32000000, 0⟩, ⟨21384612, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0063Chunk02_first : w150D4Samples0063Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0063Chunk02_second : w150D4Samples0063Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0063Chunk02_third : w150D4Samples0063Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0063Chunk02_fourth : w150D4Samples0063Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0063Chunk02_fifth : w150D4Samples0063Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0063 : List (SampleRow 4) :=
  w150D4Samples0063Chunk01 ++ w150D4Samples0063Chunk02

theorem w150D4Samples0063_first {row : SampleRow 4} (h : row ∈ w150D4Samples0063) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0063.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0063, List.all_append, Bool.and_self,
      w150D4Samples0063Chunk01_first, w150D4Samples0063Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0063_second {row : SampleRow 4} (h : row ∈ w150D4Samples0063) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0063.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0063, List.all_append, Bool.and_self,
      w150D4Samples0063Chunk01_second, w150D4Samples0063Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0063_third {row : SampleRow 4} (h : row ∈ w150D4Samples0063) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0063.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0063, List.all_append, Bool.and_self,
      w150D4Samples0063Chunk01_third, w150D4Samples0063Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0063_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0063) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0063.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0063, List.all_append, Bool.and_self,
      w150D4Samples0063Chunk01_fourth, w150D4Samples0063Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0063_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0063) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0063.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0063, List.all_append, Bool.and_self,
      w150D4Samples0063Chunk01_fifth, w150D4Samples0063Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0064Chunk01 : List (SampleRow 4) := [
  ⟨⟨![5683, 5872, 6139, 7506], 7⟩, ⟨⟨28307684, 0⟩, ⟨32000000, 0⟩, ⟨28307688, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5588, 5720, 6044, 7848], 7⟩, ⟨⟨24923066, 0⟩, ⟨32000000, 0⟩, ⟨24923072, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4768, 4846, 5002, 6984], 6⟩, ⟨⟨19076916, 0⟩, ⟨32000000, 0⟩, ⟨19076914, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3158, 3179, 3221, 4842], 4⟩, ⟨⟨19076916, 0⟩, ⟨32000000, 0⟩, ⟨19076914, 0⟩, ⟨0, 4000000⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3552, 3588, 3624, 3636], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0064Chunk01_first : w150D4Samples0064Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0064Chunk01_second : w150D4Samples0064Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0064Chunk01_third : w150D4Samples0064Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0064Chunk01_fourth : w150D4Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0064Chunk01_fifth : w150D4Samples0064Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0064Chunk02 : List (SampleRow 4) := [
  ⟨⟨![3570, 3582, 3612, 3636], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5010, 5376, 5448, 5766], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5922, 6150, 6336, 6792], 7⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5616, 5844, 6336, 7404], 7⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3150, 3162, 3612, 4476], 4⟩, ⟨⟨10769224, 0⟩, ⟨16000000, 0⟩, ⟨10769228, 0⟩, ⟨0, 0⟩, ⟨846154, 0⟩⟩⟩]

theorem w150D4Samples0064Chunk02_first : w150D4Samples0064Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0064Chunk02_second : w150D4Samples0064Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0064Chunk02_third : w150D4Samples0064Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0064Chunk02_fourth : w150D4Samples0064Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0064Chunk02_fifth : w150D4Samples0064Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0064 : List (SampleRow 4) :=
  w150D4Samples0064Chunk01 ++ w150D4Samples0064Chunk02

theorem w150D4Samples0064_first {row : SampleRow 4} (h : row ∈ w150D4Samples0064) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0064.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0064, List.all_append, Bool.and_self,
      w150D4Samples0064Chunk01_first, w150D4Samples0064Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0064_second {row : SampleRow 4} (h : row ∈ w150D4Samples0064) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0064.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0064, List.all_append, Bool.and_self,
      w150D4Samples0064Chunk01_second, w150D4Samples0064Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0064_third {row : SampleRow 4} (h : row ∈ w150D4Samples0064) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0064.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0064, List.all_append, Bool.and_self,
      w150D4Samples0064Chunk01_third, w150D4Samples0064Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0064_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0064) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0064.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0064, List.all_append, Bool.and_self,
      w150D4Samples0064Chunk01_fourth, w150D4Samples0064Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0064_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0064) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0064.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0064, List.all_append, Bool.and_self,
      w150D4Samples0064Chunk01_fifth, w150D4Samples0064Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D4Samples0065Chunk01 : List (SampleRow 4) := [
  ⟨⟨![4908, 5262, 5619, 5811], 6⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3297, 3399, 3750, 3954], 4⟩, ⟨⟨9538458, 0⟩, ⟨16000000, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3195, 3297, 3750, 4158], 4⟩, ⟨⟨14153842, 0⟩, ⟨16000000, 0⟩, ⟨14153844, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3528, 3612, 3624, 3636], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4986, 5424, 5448, 5742], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0065Chunk01_first : w150D4Samples0065Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0065Chunk01_second : w150D4Samples0065Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0065Chunk01_third : w150D4Samples0065Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0065Chunk01_fourth : w150D4Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0065Chunk01_fifth : w150D4Samples0065Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0065Chunk02 : List (SampleRow 4) := [
  ⟨⟨![4884, 5436, 5556, 5724], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3222, 3674, 3713, 3791], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D4Samples0065Chunk02_first : w150D4Samples0065Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D4Samples0065Chunk02_second : w150D4Samples0065Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D4Samples0065Chunk02_third : w150D4Samples0065Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D4Samples0065Chunk02_fourth : w150D4Samples0065Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D4Samples0065Chunk02_fifth : w150D4Samples0065Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D4Samples0065 : List (SampleRow 4) :=
  w150D4Samples0065Chunk01 ++ w150D4Samples0065Chunk02

theorem w150D4Samples0065_first {row : SampleRow 4} (h : row ∈ w150D4Samples0065) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D4Samples0065.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D4Samples0065, List.all_append, Bool.and_self,
      w150D4Samples0065Chunk01_first, w150D4Samples0065Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0065_second {row : SampleRow 4} (h : row ∈ w150D4Samples0065) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D4Samples0065.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D4Samples0065, List.all_append, Bool.and_self,
      w150D4Samples0065Chunk01_second, w150D4Samples0065Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0065_third {row : SampleRow 4} (h : row ∈ w150D4Samples0065) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D4Samples0065.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D4Samples0065, List.all_append, Bool.and_self,
      w150D4Samples0065Chunk01_third, w150D4Samples0065Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0065_fourth {row : SampleRow 4} (h : row ∈ w150D4Samples0065) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D4Samples0065.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D4Samples0065, List.all_append, Bool.and_self,
      w150D4Samples0065Chunk01_fourth, w150D4Samples0065Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D4Samples0065_fifth {row : SampleRow 4} (h : row ∈ w150D4Samples0065) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D4Samples0065.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D4Samples0065, List.all_append, Bool.and_self,
      w150D4Samples0065Chunk01_fifth, w150D4Samples0065Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
