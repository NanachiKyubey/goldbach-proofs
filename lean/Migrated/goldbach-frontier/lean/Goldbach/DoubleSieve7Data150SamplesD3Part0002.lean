import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D3Samples0008Chunk01 : List (SampleRow 3) := [
  ⟨⟨![2843, 4195, 7362], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2081, 3095, 5624], 3⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3042, 4488, 6870], 4⟩, ⟨⟨0, 2307694⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2874, 4488, 7038], 4⟩, ⟨⟨0, 2307694⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3440, 5612, 8948], 5⟩, ⟨⟨0, 2307694⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2036, 3356, 5408], 3⟩, ⟨⟨0, 2307694⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2343, 3585, 4872], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3057, 4713, 6630], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3581, 5837, 8582], 5⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2777, 4585, 7038], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2048, 3404, 5348], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2250, 3942, 4608], 3⟩, ⟨⟨0, 14153846⟩, ⟨0, 16000000⟩, ⟨0, 2⟩, ⟨10666668, 0⟩, ⟨2487180, 0⟩⟩⟩,
  ⟨⟨![4373, 7637, 9590], 6⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨4000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2837, 4933, 6630], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨4000002, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2066, 3638, 5096], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307690, 0⟩, ⟨4000002, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D3Samples0008Chunk01_first : w150D3Samples0008Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0008Chunk01_second : w150D3Samples0008Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0008Chunk01_third : w150D3Samples0008Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0008Chunk01_fourth : w150D3Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0008Chunk01_fifth : w150D3Samples0008Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0008 : List (SampleRow 3) :=
  w150D3Samples0008Chunk01

theorem w150D3Samples0008_first {row : SampleRow 3} (h : row ∈ w150D3Samples0008) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0008.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0008, List.all_append, Bool.and_self,
      w150D3Samples0008Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0008_second {row : SampleRow 3} (h : row ∈ w150D3Samples0008) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0008.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0008, List.all_append, Bool.and_self,
      w150D3Samples0008Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0008_third {row : SampleRow 3} (h : row ∈ w150D3Samples0008) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0008.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0008, List.all_append, Bool.and_self,
      w150D3Samples0008Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0008_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0008) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0008.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0008, List.all_append, Bool.and_self,
      w150D3Samples0008Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0008_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0008) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0008.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0008, List.all_append, Bool.and_self,
      w150D3Samples0008Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0009Chunk01 : List (SampleRow 3) := [
  ⟨⟨![3602, 6788, 7610], 5⟩, ⟨⟨0, 4615384⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨2666668, 0⟩, ⟨2487180, 0⟩⟩⟩,
  ⟨⟨![2030, 4052, 4718], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2924, 5605, 5871], 4⟩, ⟨⟨0, 4615384⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨2666668, 0⟩, ⟨2487180, 0⟩⟩⟩,
  ⟨⟨![2664, 2688, 5448], 3⟩, ⟨⟨0, 6307694⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4350, 4431, 9219], 5⟩, ⟨⟨0, 6307694⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4215, 4386, 9399], 5⟩, ⟨⟨0, 6307694⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4044, 4215, 9741], 5⟩, ⟨⟨0, 11538464⟩, ⟨0, 0⟩, ⟨2615384, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3201, 3258, 7941], 4⟩, ⟨⟨0, 14153848⟩, ⟨0, 24000000⟩, ⟨0, 0⟩, ⟨24000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2688, 2724, 5388], 3⟩, ⟨⟨0, 2307692⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3528, 3624, 7248], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3414, 3624, 7362], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3246, 3624, 7530], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2643, 2985, 5172], 3⟩, ⟨⟨0, 2307692⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3453, 3909, 7038], 4⟩, ⟨⟨0, 2307692⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4284, 4776, 8940], 5⟩, ⟨⟨0, 2307692⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D3Samples0009Chunk01_first : w150D3Samples0009Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0009Chunk01_second : w150D3Samples0009Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0009Chunk01_third : w150D3Samples0009Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0009Chunk01_fourth : w150D3Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0009Chunk01_fifth : w150D3Samples0009Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0009 : List (SampleRow 3) :=
  w150D3Samples0009Chunk01

theorem w150D3Samples0009_first {row : SampleRow 3} (h : row ∈ w150D3Samples0009) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0009.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0009, List.all_append, Bool.and_self,
      w150D3Samples0009Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0009_second {row : SampleRow 3} (h : row ∈ w150D3Samples0009) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0009.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0009, List.all_append, Bool.and_self,
      w150D3Samples0009Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0009_third {row : SampleRow 3} (h : row ∈ w150D3Samples0009) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0009.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0009, List.all_append, Bool.and_self,
      w150D3Samples0009Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0009_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0009) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0009.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0009, List.all_append, Bool.and_self,
      w150D3Samples0009Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0009_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0009) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0009.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0009, List.all_append, Bool.and_self,
      w150D3Samples0009Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0010Chunk01 : List (SampleRow 3) := [
  ⟨⟨![3324, 3828, 7248], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3267, 3771, 7362], 4⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2403, 2781, 5616], 3⟩, ⟨⟨0, 6307692⟩, ⟨0, 0⟩, ⟨5538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2655, 3303, 4842], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3453, 4317, 6630], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4113, 5331, 8556], 5⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3225, 4137, 7038], 4⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2382, 3066, 5352], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3498, 4488, 6414], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3282, 4488, 6630], 4⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2370, 3360, 5070], 3⟩, ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2628, 3528, 4644], 3⟩, ⟨⟨0, 14153846⟩, ⟨0, 16000000⟩, ⟨0, 2⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4143, 5841, 8016], 5⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2415, 3441, 4944], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2682, 4032, 4086], 3⟩, ⟨⟨0, 14153846⟩, ⟨0, 16000000⟩, ⟨0, 2⟩, ⟨16000000, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D3Samples0010Chunk01_first : w150D3Samples0010Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0010Chunk01_second : w150D3Samples0010Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0010Chunk01_third : w150D3Samples0010Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0010Chunk01_fourth : w150D3Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0010Chunk01_fifth : w150D3Samples0010Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0010 : List (SampleRow 3) :=
  w150D3Samples0010Chunk01

theorem w150D3Samples0010_first {row : SampleRow 3} (h : row ∈ w150D3Samples0010) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0010.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0010, List.all_append, Bool.and_self,
      w150D3Samples0010Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0010_second {row : SampleRow 3} (h : row ∈ w150D3Samples0010) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0010.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0010, List.all_append, Bool.and_self,
      w150D3Samples0010Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0010_third {row : SampleRow 3} (h : row ∈ w150D3Samples0010) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0010.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0010, List.all_append, Bool.and_self,
      w150D3Samples0010Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0010_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0010) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0010.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0010, List.all_append, Bool.and_self,
      w150D3Samples0010Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0010_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0010) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0010.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0010, List.all_append, Bool.and_self,
      w150D3Samples0010Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0011Chunk01 : List (SampleRow 3) := [
  ⟨⟨![5082, 7674, 8844], 6⟩, ⟨⟨0, 14153846⟩, ⟨0, 16000000⟩, ⟨0, 2⟩, ⟨16000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2400, 3642, 4758], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨4000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2646, 4068, 4086], 3⟩, ⟨⟨0, 4615384⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3318, 5436, 5646], 4⟩, ⟨⟨0, 4615384⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2436, 4143, 4221], 3⟩, ⟨⟨0, 4615384⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2712, 2724, 5364], 3⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2724, 3030, 5046], 3⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3624, 3918, 6858], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3624, 3738, 7038], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2712, 2748, 5340], 3⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3624, 4362, 6414], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3624, 4158, 6618], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2724, 3372, 4704], 3⟩, ⟨⟨0, 2923076⟩, ⟨0, 0⟩, ⟨11230768, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2712, 3360, 4728], 3⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨846154, 0⟩⟩⟩,
  ⟨⟨![3624, 4656, 6120], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨14153844, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2724, 4032, 4044], 3⟩, ⟨⟨0, 9538460⟩, ⟨0, 16000000⟩, ⟨4615382, 0⟩, ⟨16000000, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D3Samples0011Chunk01_first : w150D3Samples0011Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0011Chunk01_second : w150D3Samples0011Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0011Chunk01_third : w150D3Samples0011Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0011Chunk01_fourth : w150D3Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0011Chunk01_fifth : w150D3Samples0011Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0011 : List (SampleRow 3) :=
  w150D3Samples0011Chunk01

theorem w150D3Samples0011_first {row : SampleRow 3} (h : row ∈ w150D3Samples0011) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0011.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0011, List.all_append, Bool.and_self,
      w150D3Samples0011Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0011_second {row : SampleRow 3} (h : row ∈ w150D3Samples0011) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0011.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0011, List.all_append, Bool.and_self,
      w150D3Samples0011Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0011_third {row : SampleRow 3} (h : row ∈ w150D3Samples0011) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0011.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0011, List.all_append, Bool.and_self,
      w150D3Samples0011Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0011_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0011) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0011.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0011, List.all_append, Bool.and_self,
      w150D3Samples0011Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0011_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0011) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0011.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0011, List.all_append, Bool.and_self,
      w150D3Samples0011Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0012Chunk01 : List (SampleRow 3) := [
  ⟨⟨![3624, 5340, 5436], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨14153844, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3624, 5052, 5724], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨14153844, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3942, 3999, 6459], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5709, 5958, 9933], 6⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4638, 4761, 8601], 5⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3681, 3714, 7005], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨2307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2940, 3246, 4614], 3⟩, ⟨⟨0, 4615382⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3795, 4203, 6402], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2781, 3087, 4932], 3⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3852, 4488, 6060], 4⟩, ⟨⟨0, 2923076⟩, ⟨0, 0⟩, ⟨11230768, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3852, 4656, 5892], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨14153844, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3852, 5211, 5337], 4⟩, ⟨⟨0, 9538460⟩, ⟨0, 16000000⟩, ⟨4615382, 0⟩, ⟨16000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3852, 5112, 5436], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨14153844, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3852, 4938, 5610], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨14153844, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3144, 3246, 4410], 3⟩, ⟨⟨0, 4615382⟩, ⟨0, 0⟩, ⟨9538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3336, 3372, 4092], 3⟩, ⟨⟨0, 2923076⟩, ⟨0, 0⟩, ⟨11230768, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D3Samples0012Chunk01_first : w150D3Samples0012Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0012Chunk01_second : w150D3Samples0012Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0012Chunk01_third : w150D3Samples0012Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0012Chunk01_fourth : w150D3Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0012Chunk01_fifth : w150D3Samples0012Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0012 : List (SampleRow 3) :=
  w150D3Samples0012Chunk01

theorem w150D3Samples0012_first {row : SampleRow 3} (h : row ∈ w150D3Samples0012) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0012.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0012, List.all_append, Bool.and_self,
      w150D3Samples0012Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0012_second {row : SampleRow 3} (h : row ∈ w150D3Samples0012) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0012.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0012, List.all_append, Bool.and_self,
      w150D3Samples0012Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0012_third {row : SampleRow 3} (h : row ∈ w150D3Samples0012) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0012.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0012, List.all_append, Bool.and_self,
      w150D3Samples0012Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0012_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0012) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0012.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0012, List.all_append, Bool.and_self,
      w150D3Samples0012Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0012_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0012) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0012.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0012, List.all_append, Bool.and_self,
      w150D3Samples0012Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D3Samples0013Chunk01 : List (SampleRow 3) := [
  ⟨⟨![4248, 4488, 5664], 4⟩, ⟨⟨0, 2923076⟩, ⟨0, 0⟩, ⟨11230768, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3282, 3534, 3984], 3⟩, ⟨⟨0, 9538460⟩, ⟨0, 16000000⟩, ⟨4615382, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5418, 5790, 6792], 5⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨14153844, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4164, 4656, 5580], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨14153844, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5310, 6171, 6519], 5⟩, ⟨⟨0, 9538460⟩, ⟨0, 16000000⟩, ⟨4615382, 0⟩, ⟨16000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4110, 4854, 5436], 4⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨14153844, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3060, 3618, 4122], 3⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨14153844, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3375, 3381, 4044], 3⟩, ⟨⟨0, 10769232⟩, ⟨0, 16000000⟩, ⟨3384614, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4479, 4497, 5424], 4⟩, ⟨⟨0, 1230770⟩, ⟨0, 0⟩, ⟨12923076, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![5610, 5790, 6600], 5⟩, ⟨⟨0, 7846154⟩, ⟨0, 16000000⟩, ⟨6307690, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3354, 3390, 4056], 3⟩, ⟨⟨1692308, 0⟩, ⟨0, 0⟩, ⟨15846152, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![4488, 4878, 5034], 4⟩, ⟨⟨0, 7846154⟩, ⟨0, 16000000⟩, ⟨6307690, 0⟩, ⟨16000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3456, 3528, 3816], 3⟩, ⟨⟨0, 4923076⟩, ⟨0, 16000000⟩, ⟨9230766, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3456, 3636, 3708], 3⟩, ⟨⟨0, 4923076⟩, ⟨0, 16000000⟩, ⟨9230766, 0⟩, ⟨16000000, 0⟩, ⟨0, 0⟩⟩⟩]

theorem w150D3Samples0013Chunk01_first : w150D3Samples0013Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D3Samples0013Chunk01_second : w150D3Samples0013Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D3Samples0013Chunk01_third : w150D3Samples0013Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D3Samples0013Chunk01_fourth : w150D3Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D3Samples0013Chunk01_fifth : w150D3Samples0013Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D3Samples0013 : List (SampleRow 3) :=
  w150D3Samples0013Chunk01

theorem w150D3Samples0013_first {row : SampleRow 3} (h : row ∈ w150D3Samples0013) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D3Samples0013.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D3Samples0013, List.all_append, Bool.and_self,
      w150D3Samples0013Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0013_second {row : SampleRow 3} (h : row ∈ w150D3Samples0013) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D3Samples0013.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D3Samples0013, List.all_append, Bool.and_self,
      w150D3Samples0013Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0013_third {row : SampleRow 3} (h : row ∈ w150D3Samples0013) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D3Samples0013.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D3Samples0013, List.all_append, Bool.and_self,
      w150D3Samples0013Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0013_fourth {row : SampleRow 3} (h : row ∈ w150D3Samples0013) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D3Samples0013.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D3Samples0013, List.all_append, Bool.and_self,
      w150D3Samples0013Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D3Samples0013_fifth {row : SampleRow 3} (h : row ∈ w150D3Samples0013) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D3Samples0013.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D3Samples0013, List.all_append, Bool.and_self,
      w150D3Samples0013Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
