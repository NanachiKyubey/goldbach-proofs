import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D3Samples0001Chunk01 : List (SampleRow 3) := [
  ⟨⟨![1674, 1878, 7248], 3⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1470, 1674, 7656], 3⟩, ⟨⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2232, 2664, 9504], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2232, 2696, 9472], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2232, 2924, 9244], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2232, 3372, 8796], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2232, 3624, 8544], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1935, 2997, 5868], 3⟩, ⟨⟨0, 11538462⟩, ⟨0, 0⟩, ⟨2615384, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2493, 3909, 7998], 4⟩, ⟨⟨0, 14153846⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨24000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2130, 3852, 8418], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1947, 3315, 5538], 3⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2517, 4341, 7542], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3018, 5286, 9696], 5⟩, ⟨⟨0, 11538462⟩, ⟨0, 0⟩, ⟨2615384, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2142, 4260, 7998], 4⟩, ⟨⟨0, 14153846⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨24000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1470, 3144, 6186], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1968, 3372, 5460], 3⟩, ⟨⟨0, 5461540⟩, ⟨0, 0⟩, ⟨6384614, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D3Samples0001Chunk01_first : w150D3Samples0001Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0001Chunk01_second : w150D3Samples0001Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0001Chunk01_third : w150D3Samples0001Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0001Chunk01_fourth : w150D3Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0001Chunk01_fifth : w150D3Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0001 : List (SampleRow 3) :=
  w150D3Samples0001Chunk01

theorem w150D3Samples0001_first {row : SampleRow 3} (h : row ∈ w150D3Samples0001) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0001.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0001, List.all_append, Bool.and_self,
      w150D3Samples0001Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0001_second {row : SampleRow 3} (h : row ∈ w150D3Samples0001) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0001.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0001, List.all_append, Bool.and_self,
      w150D3Samples0001Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0001_third {row : SampleRow 3} (h : row ∈ w150D3Samples0001) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0001.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0001, List.all_append, Bool.and_self,
      w150D3Samples0001Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0001_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0001) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0001.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0001, List.all_append, Bool.and_self,
      w150D3Samples0001Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0001_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0001) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0001.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0001, List.all_append, Bool.and_self,
      w150D3Samples0001Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0002Chunk01 : List (SampleRow 3) := [
  ⟨⟨![2550, 4488, 7362], 4⟩, ⟨⟨0, 5461540⟩, ⟨0, 0⟩, ⟨6384614, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2370, 4488, 7542], 4⟩, ⟨⟨0, 5461540⟩, ⟨0, 0⟩, ⟨6384614, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2142, 4488, 7770], 4⟩, ⟨⟨0, 10692310⟩, ⟨0, 0⟩, ⟨3461538, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1926, 4488, 7986], 4⟩, ⟨⟨0, 13307694⟩, ⟨0, 24000000⟩, ⟨846154, 0⟩, ⟨24000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1977, 3597, 5226], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2601, 4761, 7038], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2544, 4704, 7152], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3144, 5796, 9060], 5⟩, ⟨⟨0, 4000000⟩, ⟨0, 0⟩, ⟨7846152, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2382, 4656, 7362], 4⟩, ⟨⟨0, 4000000⟩, ⟨0, 0⟩, ⟨7846152, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2202, 4656, 7542], 4⟩, ⟨⟨0, 4000000⟩, ⟨0, 0⟩, ⟨7846152, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2457, 5829, 9714], 5⟩, ⟨⟨0, 9230770⟩, ⟨0, 0⟩, ⟨4923076, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1413, 3429, 5958], 3⟩, ⟨⟨0, 11846154⟩, ⟨0, 24000000⟩, ⟨2307692, 0⟩, ⟨24000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1941, 4011, 4848], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨4000002, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2505, 5265, 6630], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨4000002, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![3048, 6354, 8598], 5⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨4000002, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D3Samples0002Chunk01_first : w150D3Samples0002Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0002Chunk01_second : w150D3Samples0002Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0002Chunk01_third : w150D3Samples0002Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0002Chunk01_fourth : w150D3Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0002Chunk01_fifth : w150D3Samples0002Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0002 : List (SampleRow 3) :=
  w150D3Samples0002Chunk01

theorem w150D3Samples0002_first {row : SampleRow 3} (h : row ∈ w150D3Samples0002) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0002.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0002, List.all_append, Bool.and_self,
      w150D3Samples0002Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0002_second {row : SampleRow 3} (h : row ∈ w150D3Samples0002) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0002.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0002, List.all_append, Bool.and_self,
      w150D3Samples0002Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0002_third {row : SampleRow 3} (h : row ∈ w150D3Samples0002) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0002.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0002, List.all_append, Bool.and_self,
      w150D3Samples0002Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0002_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0002) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0002.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0002, List.all_append, Bool.and_self,
      w150D3Samples0002Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0002_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0002) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0002.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0002, List.all_append, Bool.and_self,
      w150D3Samples0002Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0003Chunk01 : List (SampleRow 3) := [
  ⟨⟨![2262, 5100, 7038], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨4000002, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2610, 6444, 8946], 5⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨4000002, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2088, 5064, 7248], 4⟩, ⟨⟨0, 4000000⟩, ⟨0, 0⟩, ⟨7846152, 0⟩, ⟨4000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2031, 5007, 7362], 4⟩, ⟨⟨0, 4000000⟩, ⟨0, 0⟩, ⟨7846152, 0⟩, ⟨4000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1941, 4917, 7542], 4⟩, ⟨⟨0, 4000000⟩, ⟨0, 0⟩, ⟨7846152, 0⟩, ⟨4000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1398, 3630, 5772], 3⟩, ⟨⟨0, 9230770⟩, ⟨0, 0⟩, ⟨4923076, 0⟩, ⟨4000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2544, 5436, 6420], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2334, 5436, 6630], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2106, 5436, 6858], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1926, 5436, 7038], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1386, 4068, 5346], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1776, 4410, 4614], 3⟩, ⟨⟨0, 4615384⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨2, 0⟩, ⟨4775640, 0⟩⟩⟩,
  ⟨⟨![2175, 5823, 6402], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2061, 5709, 6630], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1947, 5595, 6858], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D3Samples0003Chunk01_first : w150D3Samples0003Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0003Chunk01_second : w150D3Samples0003Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0003Chunk01_third : w150D3Samples0003Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0003Chunk01_fourth : w150D3Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0003Chunk01_fifth : w150D3Samples0003Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0003 : List (SampleRow 3) :=
  w150D3Samples0003Chunk01

theorem w150D3Samples0003_first {row : SampleRow 3} (h : row ∈ w150D3Samples0003) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0003.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0003, List.all_append, Bool.and_self,
      w150D3Samples0003Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0003_second {row : SampleRow 3} (h : row ∈ w150D3Samples0003) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0003.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0003, List.all_append, Bool.and_self,
      w150D3Samples0003Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0003_third {row : SampleRow 3} (h : row ∈ w150D3Samples0003) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0003.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0003, List.all_append, Bool.and_self,
      w150D3Samples0003Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0003_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0003) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0003.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0003, List.all_append, Bool.and_self,
      w150D3Samples0003Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0003_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0003) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0003.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0003, List.all_append, Bool.and_self,
      w150D3Samples0003Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0004Chunk01 : List (SampleRow 3) := [
  ⟨⟨![1401, 4137, 5262], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![1992, 2004, 6804], 3⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩⟩⟩,
  ⟨⟨![2664, 2696, 9040], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2664, 2924, 8812], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 3372, 8364], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2004, 2724, 6072], 3⟩, ⟨⟨0, 14153846⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨23999998, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1992, 2712, 6096], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨3687180, 0⟩⟩⟩,
  ⟨⟨![2664, 3954, 7782], 4⟩, ⟨⟨0, 11538462⟩, ⟨0, 0⟩, ⟨2615384, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 3750, 7986], 4⟩, ⟨⟨0, 14153846⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨23999998, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2004, 3336, 5460], 3⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 4374, 7362], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 4194, 7542], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1992, 3054, 5754], 3⟩, ⟨⟨0, 11538462⟩, ⟨0, 0⟩, ⟨2615384, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 4488, 7248], 4⟩, ⟨⟨0, 3884616⟩, ⟨0, 0⟩, ⟨7961536, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 4782, 6954], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 4698, 7038], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩]

theorem w150D3Samples0004Chunk01_first : w150D3Samples0004Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0004Chunk01_second : w150D3Samples0004Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0004Chunk01_third : w150D3Samples0004Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0004Chunk01_fourth : w150D3Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0004Chunk01_fifth : w150D3Samples0004Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0004 : List (SampleRow 3) :=
  w150D3Samples0004Chunk01

theorem w150D3Samples0004_first {row : SampleRow 3} (h : row ∈ w150D3Samples0004) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0004.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0004, List.all_append, Bool.and_self,
      w150D3Samples0004Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0004_second {row : SampleRow 3} (h : row ∈ w150D3Samples0004) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0004.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0004, List.all_append, Bool.and_self,
      w150D3Samples0004Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0004_third {row : SampleRow 3} (h : row ∈ w150D3Samples0004) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0004.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0004, List.all_append, Bool.and_self,
      w150D3Samples0004Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0004_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0004) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0004.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0004, List.all_append, Bool.and_self,
      w150D3Samples0004Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0004_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0004) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0004.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0004, List.all_append, Bool.and_self,
      w150D3Samples0004Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0005Chunk01 : List (SampleRow 3) := [
  ⟨⟨![2664, 4584, 7152], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1992, 3396, 5412], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨11846152, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 5310, 6426], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨3999998, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 5106, 6630], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨3999998, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 4896, 6840], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨3999998, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2004, 4092, 4704], 3⟩, ⟨⟨0, 4615384⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨0, 2⟩, ⟨4275000, 0⟩⟩⟩,
  ⟨⟨![2664, 5424, 6312], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2664, 5670, 6066], 4⟩, ⟨⟨0, 4615384⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨0, 2⟩, ⟨4275000, 0⟩⟩⟩,
  ⟨⟨![2020, 2024, 6756], 3⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨14666668, 0⟩, ⟨5687176, 0⟩⟩⟩,
  ⟨⟨![2696, 2924, 8780], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨6217520, 0⟩⟩⟩,
  ⟨⟨![2024, 2696, 6080], 3⟩, ⟨⟨0, 14153848⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨24000000, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 3368, 8336], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨1076922, 0⟩⟩⟩,
  ⟨⟨![2696, 3624, 8080], 4⟩, ⟨⟨0, 14153846⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨24000000, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2024, 3038, 5738], 3⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 3934, 7770], 4⟩, ⟨⟨0, 11538462⟩, ⟨0, 0⟩, ⟨2615384, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 3734, 7970], 4⟩, ⟨⟨0, 14153846⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨24000000, 0⟩, ⟨0, 2⟩⟩⟩]

theorem w150D3Samples0005Chunk01_first : w150D3Samples0005Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0005Chunk01_second : w150D3Samples0005Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0005Chunk01_third : w150D3Samples0005Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0005Chunk01_fourth : w150D3Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0005Chunk01_fifth : w150D3Samples0005Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0005 : List (SampleRow 3) :=
  w150D3Samples0005Chunk01

theorem w150D3Samples0005_first {row : SampleRow 3} (h : row ∈ w150D3Samples0005) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0005.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0005, List.all_append, Bool.and_self,
      w150D3Samples0005Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0005_second {row : SampleRow 3} (h : row ∈ w150D3Samples0005) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0005.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0005, List.all_append, Bool.and_self,
      w150D3Samples0005Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0005_third {row : SampleRow 3} (h : row ∈ w150D3Samples0005) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0005.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0005, List.all_append, Bool.and_self,
      w150D3Samples0005Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0005_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0005) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0005.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0005, List.all_append, Bool.and_self,
      w150D3Samples0005Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0005_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0005) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0005.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0005, List.all_append, Bool.and_self,
      w150D3Samples0005Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0006Chunk01 : List (SampleRow 3) := [
  ⟨⟨![2696, 4436, 7268], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 4342, 7362], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 4166, 7538], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2024, 3380, 5396], 3⟩, ⟨⟨0, 2307694⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 4484, 7220], 4⟩, ⟨⟨0, 2307694⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2696, 4766, 6938], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 4666, 7038], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 4556, 7148], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 5294, 6410], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨4000000, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 5074, 6630], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨4000000, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 4880, 6824], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨4000000, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 5444, 6260], 4⟩, ⟨⟨0, 4615384⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨3525640, 0⟩⟩⟩,
  ⟨⟨![2696, 5408, 6296], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩⟩,
  ⟨⟨![2696, 5662, 6042], 4⟩, ⟨⟨0, 4615384⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨3525640, 0⟩⟩⟩,
  ⟨⟨![2138, 2248, 6414], 3⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨692308, 0⟩⟩⟩]

theorem w150D3Samples0006Chunk01_first : w150D3Samples0006Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0006Chunk01_second : w150D3Samples0006Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0006Chunk01_third : w150D3Samples0006Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0006Chunk01_fourth : w150D3Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0006Chunk01_fifth : w150D3Samples0006Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0006 : List (SampleRow 3) :=
  w150D3Samples0006Chunk01

theorem w150D3Samples0006_first {row : SampleRow 3} (h : row ∈ w150D3Samples0006) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0006.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0006, List.all_append, Bool.and_self,
      w150D3Samples0006Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0006_second {row : SampleRow 3} (h : row ∈ w150D3Samples0006) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0006.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0006, List.all_append, Bool.and_self,
      w150D3Samples0006Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0006_third {row : SampleRow 3} (h : row ∈ w150D3Samples0006) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0006.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0006, List.all_append, Bool.and_self,
      w150D3Samples0006Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0006_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0006) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0006.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0006, List.all_append, Bool.and_self,
      w150D3Samples0006Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0006_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0006) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0006.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0006, List.all_append, Bool.and_self,
      w150D3Samples0006Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0007Chunk01 : List (SampleRow 3) := [
  ⟨⟨![2301, 2643, 5856], 3⟩, ⟨⟨0, 11538464⟩, ⟨0, 0⟩, ⟨2615384, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3653, 4325, 10022], 5⟩, ⟨⟨0, 14153848⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨24000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2138, 2468, 6194], 3⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2115384, 0⟩⟩⟩,
  ⟨⟨![2346, 2724, 5730], 3⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3006, 3624, 7770], 4⟩, ⟨⟨0, 11538462⟩, ⟨0, 0⟩, ⟨2615384, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2798, 3624, 7978], 4⟩, ⟨⟨0, 14153846⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨24000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2334, 3018, 5448], 3⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3063, 3975, 7362], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4427, 5819, 11354], 6⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2843, 3787, 7770], 4⟩, ⟨⟨0, 11538462⟩, ⟨0, 0⟩, ⟨2615384, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2069, 2777, 5954], 3⟩, ⟨⟨0, 14153846⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨24000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2313, 3303, 5184], 3⟩, ⟨⟨0, 2307692⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3021, 4341, 7038], 4⟩, ⟨⟨0, 2307692⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2964, 4284, 7152], 4⟩, ⟨⟨0, 2307692⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3584, 5360, 9056], 5⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D3Samples0007Chunk01_first : w150D3Samples0007Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0007Chunk01_second : w150D3Samples0007Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0007Chunk01_third : w150D3Samples0007Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0007Chunk01_fourth : w150D3Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0007Chunk01_fifth : w150D3Samples0007Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0007 : List (SampleRow 3) :=
  w150D3Samples0007Chunk01

theorem w150D3Samples0007_first {row : SampleRow 3} (h : row ∈ w150D3Samples0007) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0007.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0007, List.all_append, Bool.and_self,
      w150D3Samples0007Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0007_second {row : SampleRow 3} (h : row ∈ w150D3Samples0007) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0007.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0007, List.all_append, Bool.and_self,
      w150D3Samples0007Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0007_third {row : SampleRow 3} (h : row ∈ w150D3Samples0007) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0007.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0007, List.all_append, Bool.and_self,
      w150D3Samples0007Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0007_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0007) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0007.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0007, List.all_append, Bool.and_self,
      w150D3Samples0007Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0007_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0007) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0007.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0007, List.all_append, Bool.and_self,
      w150D3Samples0007Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
