import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0185Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2382, 3096, 3624, 4032, 4866], 5⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨10666702, 0⟩, ⟨9207258, 0⟩⟩⟩,
  ⟨⟨![3852, 4872, 5542, 6626, 7908], 8⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 1000024⟩, ⟨17111146, 0⟩, ⟨18887600, 0⟩⟩⟩,
  ⟨⟨![5919, 6617, 7680, 9058, 10326], 11⟩, ⟨⟨4615358, 0⟩, ⟨0, 0⟩, ⟨0, 9538488⟩, ⟨21333368, 0⟩, ⟨16641018, 0⟩⟩⟩]

theorem w150D5Samples0185Chunk01_first : w150D5Samples0185Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0185Chunk01_second : w150D5Samples0185Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0185Chunk01_third : w150D5Samples0185Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0185Chunk01_fourth : w150D5Samples0185Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0185Chunk01_fifth : w150D5Samples0185Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0185Chunk02 : List (SampleRow 5) := [
  ⟨⟨![4732, 5336, 6108, 7714, 8510], 9⟩, ⟨⟨8615358, 0⟩, ⟨0, 0⟩, ⟨0, 8230794⟩, ⟨27777812, 0⟩, ⟨26321360, 0⟩⟩⟩]

theorem w150D5Samples0185Chunk02_first : w150D5Samples0185Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0185Chunk02_second : w150D5Samples0185Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0185Chunk02_third : w150D5Samples0185Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0185Chunk02_fourth : w150D5Samples0185Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0185Chunk02_fifth : w150D5Samples0185Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0185 : List (SampleRow 5) :=
  w150D5Samples0185Chunk01 ++ w150D5Samples0185Chunk02

theorem w150D5Samples0185_first {row : SampleRow 5} (h : row ∈ w150D5Samples0185) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0185.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0185, List.all_append, Bool.and_self,
      w150D5Samples0185Chunk01_first, w150D5Samples0185Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0185_second {row : SampleRow 5} (h : row ∈ w150D5Samples0185) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0185.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0185, List.all_append, Bool.and_self,
      w150D5Samples0185Chunk01_second, w150D5Samples0185Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0185_third {row : SampleRow 5} (h : row ∈ w150D5Samples0185) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0185.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0185, List.all_append, Bool.and_self,
      w150D5Samples0185Chunk01_third, w150D5Samples0185Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0185_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0185) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0185.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0185, List.all_append, Bool.and_self,
      w150D5Samples0185Chunk01_fourth, w150D5Samples0185Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0185_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0185) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0185.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0185, List.all_append, Bool.and_self,
      w150D5Samples0185Chunk01_fifth, w150D5Samples0185Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0186Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5106, 6212, 6894, 8068, 9720], 10⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨10666702, 0⟩, ⟨8320506, 0⟩⟩⟩,
  ⟨⟨![4988, 6204, 6784, 8194, 9830], 10⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨1307668, 0⟩, ⟨17111146, 0⟩, ⟨18000848, 0⟩⟩⟩,
  ⟨⟨![2806, 2814, 3388, 3934, 5058], 5⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨9538436, 0⟩, ⟨36, 0⟩, ⟨0, 6⟩⟩⟩]

theorem w150D5Samples0186Chunk01_first : w150D5Samples0186Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0186Chunk01_second : w150D5Samples0186Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0186Chunk01_third : w150D5Samples0186Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0186Chunk01_fourth : w150D5Samples0186Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0186Chunk01_fifth : w150D5Samples0186Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0186Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2798, 2806, 3388, 3942, 5066], 5⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨10846130, 0⟩, ⟨6444480, 0⟩, ⟨9680336, 0⟩⟩⟩]

theorem w150D5Samples0186Chunk02_first : w150D5Samples0186Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0186Chunk02_second : w150D5Samples0186Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0186Chunk02_third : w150D5Samples0186Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0186Chunk02_fourth : w150D5Samples0186Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0186Chunk02_fifth : w150D5Samples0186Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0186 : List (SampleRow 5) :=
  w150D5Samples0186Chunk01 ++ w150D5Samples0186Chunk02

theorem w150D5Samples0186_first {row : SampleRow 5} (h : row ∈ w150D5Samples0186) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0186.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0186, List.all_append, Bool.and_self,
      w150D5Samples0186Chunk01_first, w150D5Samples0186Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0186_second {row : SampleRow 5} (h : row ∈ w150D5Samples0186) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0186.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0186, List.all_append, Bool.and_self,
      w150D5Samples0186Chunk01_second, w150D5Samples0186Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0186_third {row : SampleRow 5} (h : row ∈ w150D5Samples0186) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0186.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0186, List.all_append, Bool.and_self,
      w150D5Samples0186Chunk01_third, w150D5Samples0186Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0186_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0186) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0186.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0186, List.all_append, Bool.and_self,
      w150D5Samples0186Chunk01_fourth, w150D5Samples0186Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0186_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0186) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0186.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0186, List.all_append, Bool.and_self,
      w150D5Samples0186Chunk01_fifth, w150D5Samples0186Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0187Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4461, 4665, 6379, 7514, 9381], 9⟩, ⟨⟨10923050, 0⟩, ⟨0, 0⟩, ⟨0, 8230794⟩, ⟨27777812, 0⟩, ⟨27208112, 0⟩⟩⟩,
  ⟨⟨![2382, 2484, 3777, 4032, 5325], 5⟩, ⟨⟨14923050, 0⟩, ⟨0, 0⟩, ⟨0, 10384638⟩, ⟨27777812, 0⟩, ⟨40349992, 0⟩⟩⟩,
  ⟨⟨![5167, 5469, 7872, 9636, 11456], 11⟩, ⟨⟨6307666, 0⟩, ⟨0, 0⟩, ⟨1307666, 0⟩, ⟨27777812, 0⟩, ⟨15541446, 0⟩⟩⟩]

theorem w150D5Samples0187Chunk01_first : w150D5Samples0187Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0187Chunk01_second : w150D5Samples0187Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0187Chunk01_third : w150D5Samples0187Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0187Chunk01_fourth : w150D5Samples0187Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0187Chunk01_fifth : w150D5Samples0187Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0187Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2331, 2433, 3828, 4134, 5274], 5⟩, ⟨⟨10307666, 0⟩, ⟨0, 0⟩, ⟨0, 846178⟩, ⟨27777812, 0⟩, ⟨28683326, 0⟩⟩⟩]

theorem w150D5Samples0187Chunk02_first : w150D5Samples0187Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0187Chunk02_second : w150D5Samples0187Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0187Chunk02_third : w150D5Samples0187Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0187Chunk02_fourth : w150D5Samples0187Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0187Chunk02_fifth : w150D5Samples0187Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0187 : List (SampleRow 5) :=
  w150D5Samples0187Chunk01 ++ w150D5Samples0187Chunk02

theorem w150D5Samples0187_first {row : SampleRow 5} (h : row ∈ w150D5Samples0187) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0187.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0187, List.all_append, Bool.and_self,
      w150D5Samples0187Chunk01_first, w150D5Samples0187Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0187_second {row : SampleRow 5} (h : row ∈ w150D5Samples0187) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0187.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0187, List.all_append, Bool.and_self,
      w150D5Samples0187Chunk01_second, w150D5Samples0187Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0187_third {row : SampleRow 5} (h : row ∈ w150D5Samples0187) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0187.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0187, List.all_append, Bool.and_self,
      w150D5Samples0187Chunk01_third, w150D5Samples0187Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0187_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0187) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0187.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0187, List.all_append, Bool.and_self,
      w150D5Samples0187Chunk01_fourth, w150D5Samples0187Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0187_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0187) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0187.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0187, List.all_append, Bool.and_self,
      w150D5Samples0187Chunk01_fifth, w150D5Samples0187Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
