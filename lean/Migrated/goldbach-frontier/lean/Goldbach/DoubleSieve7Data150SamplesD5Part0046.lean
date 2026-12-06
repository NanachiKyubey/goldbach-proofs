import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0232Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4596, 6664, 6770, 6790, 11180], 10⟩, ⟨⟨1576898, 0⟩, ⟨0, 0⟩, ⟨15730746, 0⟩, ⟨0, 130666648⟩, ⟨3003848, 0⟩⟩⟩,
  ⟨⟨![3208, 4636, 4740, 4780, 7836], 7⟩, ⟨⟨1576898, 0⟩, ⟨0, 0⟩, ⟨0, 129500022⟩, ⟨8000018, 0⟩, ⟨168136540, 0⟩⟩⟩,
  ⟨⟨![3660, 5292, 5418, 5430, 9000], 8⟩, ⟨⟨1576898, 0⟩, ⟨0, 0⟩, ⟨0, 274730790⟩, ⟨146666684, 0⟩, ⟨333269232, 0⟩⟩⟩]

theorem w150D5Samples0232Chunk01_first : w150D5Samples0232Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0232Chunk01_second : w150D5Samples0232Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0232Chunk01_third : w150D5Samples0232Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0232Chunk01_fourth : w150D5Samples0232Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0232Chunk01_fifth : w150D5Samples0232Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0232Chunk02 : List (SampleRow 5) := [
  ⟨⟨![2284, 3304, 3382, 3386, 5644], 5⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨0, 273538484⟩, ⟨146666684, 0⟩, ⟨333269232, 0⟩⟩⟩]

theorem w150D5Samples0232Chunk02_first : w150D5Samples0232Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0232Chunk02_second : w150D5Samples0232Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0232Chunk02_third : w150D5Samples0232Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0232Chunk02_fourth : w150D5Samples0232Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0232Chunk02_fifth : w150D5Samples0232Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0232 : List (SampleRow 5) :=
  w150D5Samples0232Chunk01 ++ w150D5Samples0232Chunk02

theorem w150D5Samples0232_first {row : SampleRow 5} (h : row ∈ w150D5Samples0232) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0232.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0232, List.all_append, Bool.and_self,
      w150D5Samples0232Chunk01_first, w150D5Samples0232Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0232_second {row : SampleRow 5} (h : row ∈ w150D5Samples0232) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0232.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0232, List.all_append, Bool.and_self,
      w150D5Samples0232Chunk01_second, w150D5Samples0232Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0232_third {row : SampleRow 5} (h : row ∈ w150D5Samples0232) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0232.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0232, List.all_append, Bool.and_self,
      w150D5Samples0232Chunk01_third, w150D5Samples0232Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0232_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0232) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0232.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0232, List.all_append, Bool.and_self,
      w150D5Samples0232Chunk01_fourth, w150D5Samples0232Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0232_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0232) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0232.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0232, List.all_append, Bool.and_self,
      w150D5Samples0232Chunk01_fifth, w150D5Samples0232Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0233Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7196, 7992, 8384, 9678, 9950], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076954⟩, ⟨53333344, 0⟩, ⟨28307690, 0⟩⟩⟩,
  ⟨⟨![6228, 7992, 8552, 9872, 10556], 12⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨45333344, 0⟩, ⟨17141664, 0⟩⟩⟩]

theorem w150D5Samples0233Chunk01_first : w150D5Samples0233Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0233Chunk01_second : w150D5Samples0233Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0233Chunk01_third : w150D5Samples0233Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0233Chunk01_fourth : w150D5Samples0233Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0233Chunk01_fifth : w150D5Samples0233Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0233 : List (SampleRow 5) :=
  w150D5Samples0233Chunk01

theorem w150D5Samples0233_first {row : SampleRow 5} (h : row ∈ w150D5Samples0233) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0233.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0233, List.all_append, Bool.and_self,
      w150D5Samples0233Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0233_second {row : SampleRow 5} (h : row ∈ w150D5Samples0233) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0233.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0233, List.all_append, Bool.and_self,
      w150D5Samples0233Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0233_third {row : SampleRow 5} (h : row ∈ w150D5Samples0233) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0233.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0233, List.all_append, Bool.and_self,
      w150D5Samples0233Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0233_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0233) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0233.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0233, List.all_append, Bool.and_self,
      w150D5Samples0233Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0233_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0233) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0233.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0233, List.all_append, Bool.and_self,
      w150D5Samples0233Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0234Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7132, 9980, 10918, 12816, 13154], 15⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 34⟩, ⟨37333344, 0⟩, ⟨5975638, 0⟩⟩⟩,
  ⟨⟨![5854, 7964, 8450, 10076, 10856], 12⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨0, 9538488⟩, ⟨21333344, 0⟩, ⟨20828844, 0⟩⟩⟩]

theorem w150D5Samples0234Chunk01_first : w150D5Samples0234Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0234Chunk01_second : w150D5Samples0234Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0234Chunk01_third : w150D5Samples0234Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0234Chunk01_fourth : w150D5Samples0234Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0234Chunk01_fifth : w150D5Samples0234Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0234 : List (SampleRow 5) :=
  w150D5Samples0234Chunk01

theorem w150D5Samples0234_first {row : SampleRow 5} (h : row ∈ w150D5Samples0234) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0234.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0234, List.all_append, Bool.and_self,
      w150D5Samples0234Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0234_second {row : SampleRow 5} (h : row ∈ w150D5Samples0234) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0234.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0234, List.all_append, Bool.and_self,
      w150D5Samples0234Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0234_third {row : SampleRow 5} (h : row ∈ w150D5Samples0234) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0234.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0234, List.all_append, Bool.and_self,
      w150D5Samples0234Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0234_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0234) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0234.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0234, List.all_append, Bool.and_self,
      w150D5Samples0234Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0234_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0234) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0234.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0234, List.all_append, Bool.and_self,
      w150D5Samples0234Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0235Chunk01 : List (SampleRow 5) := [
  ⟨⟨![2296, 3308, 3388, 4464, 4544], 5⟩, ⟨⟨8615360, 0⟩, ⟨0, 0⟩, ⟨0, 150769256⟩, ⟨160000010, 0⟩, ⟨185961536, 0⟩⟩⟩,
  ⟨⟨![5512, 7960, 8568, 10328, 10832], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨21333344, 0⟩, ⟨9662818, 0⟩⟩⟩,
  ⟨⟨![3664, 5296, 5424, 7176, 7240], 8⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 141230796⟩, ⟨160000010, 0⟩, ⟨174795510, 0⟩⟩⟩]

theorem w150D5Samples0235Chunk01_first : w150D5Samples0235Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0235Chunk01_second : w150D5Samples0235Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0235Chunk01_third : w150D5Samples0235Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0235Chunk01_fourth : w150D5Samples0235Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0235Chunk01_fifth : w150D5Samples0235Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0235 : List (SampleRow 5) :=
  w150D5Samples0235Chunk01

theorem w150D5Samples0235_first {row : SampleRow 5} (h : row ∈ w150D5Samples0235) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0235.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0235, List.all_append, Bool.and_self,
      w150D5Samples0235Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0235_second {row : SampleRow 5} (h : row ∈ w150D5Samples0235) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0235.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0235, List.all_append, Bool.and_self,
      w150D5Samples0235Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0235_third {row : SampleRow 5} (h : row ∈ w150D5Samples0235) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0235.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0235, List.all_append, Bool.and_self,
      w150D5Samples0235Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0235_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0235) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0235.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0235, List.all_append, Bool.and_self,
      w150D5Samples0235Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0235_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0235) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0235.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0235, List.all_append, Bool.and_self,
      w150D5Samples0235Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0236Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5798, 8008, 8438, 10056, 10900], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨10666678, 0⟩, ⟨8821152, 0⟩⟩⟩,
  ⟨⟨![2288, 3316, 3388, 4456, 4552], 5⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 141230794⟩, ⟨149333344, 0⟩, ⟨173953844, 0⟩⟩⟩,
  ⟨⟨![5696, 7984, 8336, 9836, 11348], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨10666678, 0⟩, ⟨8821152, 0⟩⟩⟩]

theorem w150D5Samples0236Chunk01_first : w150D5Samples0236Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0236Chunk01_second : w150D5Samples0236Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0236Chunk01_third : w150D5Samples0236Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0236Chunk01_fourth : w150D5Samples0236Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0236Chunk01_fifth : w150D5Samples0236Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0236 : List (SampleRow 5) :=
  w150D5Samples0236Chunk01

theorem w150D5Samples0236_first {row : SampleRow 5} (h : row ∈ w150D5Samples0236) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0236.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0236, List.all_append, Bool.and_self,
      w150D5Samples0236Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0236_second {row : SampleRow 5} (h : row ∈ w150D5Samples0236) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0236.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0236, List.all_append, Bool.and_self,
      w150D5Samples0236Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0236_third {row : SampleRow 5} (h : row ∈ w150D5Samples0236) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0236.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0236, List.all_append, Bool.and_self,
      w150D5Samples0236Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0236_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0236) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0236.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0236, List.all_append, Bool.and_self,
      w150D5Samples0236Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0236_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0236) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0236.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0236, List.all_append, Bool.and_self,
      w150D5Samples0236Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
