import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0141Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6176, 6848, 8088, 9064, 13024], 12⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨7384592, 0⟩, ⟨7333370, 0⟩, ⟨16807246, 0⟩⟩⟩,
  ⟨⟨![4096, 5096, 5392, 5920, 8296], 8⟩, ⟨⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 2307718⟩, ⟨2666702, 0⟩, ⟨19659812, 0⟩⟩⟩]

theorem w150D5Samples0141Chunk01_first : w150D5Samples0141Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0141Chunk01_second : w150D5Samples0141Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0141Chunk01_third : w150D5Samples0141Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0141Chunk01_fourth : w150D5Samples0141Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0141Chunk01_fifth : w150D5Samples0141Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0141 : List (SampleRow 5) :=
  w150D5Samples0141Chunk01

theorem w150D5Samples0141_first {row : SampleRow 5} (h : row ∈ w150D5Samples0141) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0141.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0141, List.all_append, Bool.and_self,
      w150D5Samples0141Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0141_second {row : SampleRow 5} (h : row ∈ w150D5Samples0141) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0141.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0141, List.all_append, Bool.and_self,
      w150D5Samples0141Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0141_third {row : SampleRow 5} (h : row ∈ w150D5Samples0141) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0141.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0141, List.all_append, Bool.and_self,
      w150D5Samples0141Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0141_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0141) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0141.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0141, List.all_append, Bool.and_self,
      w150D5Samples0141Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0141_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0141) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0141.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0141, List.all_append, Bool.and_self,
      w150D5Samples0141Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0142Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5900, 7552, 8088, 9064, 12596], 12⟩, ⟨⟨3999974, 0⟩, ⟨0, 0⟩, ⟨0, 153870⟩, ⟨2666702, 0⟩, ⟨27044854, 0⟩⟩⟩]

theorem w150D5Samples0142Chunk01_first : w150D5Samples0142Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0142Chunk01_second : w150D5Samples0142Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0142Chunk01_third : w150D5Samples0142Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0142Chunk01_fourth : w150D5Samples0142Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0142Chunk01_fifth : w150D5Samples0142Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0142 : List (SampleRow 5) :=
  w150D5Samples0142Chunk01

theorem w150D5Samples0142_first {row : SampleRow 5} (h : row ∈ w150D5Samples0142) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0142.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0142, List.all_append, Bool.and_self,
      w150D5Samples0142Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0142_second {row : SampleRow 5} (h : row ∈ w150D5Samples0142) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0142.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0142, List.all_append, Bool.and_self,
      w150D5Samples0142Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0142_third {row : SampleRow 5} (h : row ∈ w150D5Samples0142) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0142.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0142, List.all_append, Bool.and_self,
      w150D5Samples0142Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0142_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0142) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0142.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0142, List.all_append, Bool.and_self,
      w150D5Samples0142Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0142_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0142) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0142.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0142, List.all_append, Bool.and_self,
      w150D5Samples0142Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0143Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10818, 12358, 13480, 14064, 21280], 20⟩, ⟨⟨0, 4615410⟩, ⟨0, 0⟩, ⟨7230744, 0⟩, ⟨36, 0⟩, ⟨9217504, 0⟩⟩⟩]

theorem w150D5Samples0143Chunk01_first : w150D5Samples0143Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0143Chunk01_second : w150D5Samples0143Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0143Chunk01_third : w150D5Samples0143Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0143Chunk01_fourth : w150D5Samples0143Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0143Chunk01_fifth : w150D5Samples0143Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0143 : List (SampleRow 5) :=
  w150D5Samples0143Chunk01

theorem w150D5Samples0143_first {row : SampleRow 5} (h : row ∈ w150D5Samples0143) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0143.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0143, List.all_append, Bool.and_self,
      w150D5Samples0143Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0143_second {row : SampleRow 5} (h : row ∈ w150D5Samples0143) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0143.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0143, List.all_append, Bool.and_self,
      w150D5Samples0143Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0143_third {row : SampleRow 5} (h : row ∈ w150D5Samples0143) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0143.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0143, List.all_append, Bool.and_self,
      w150D5Samples0143Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0143_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0143) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0143.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0143, List.all_append, Bool.and_self,
      w150D5Samples0143Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0143_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0143) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0143.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0143, List.all_append, Bool.and_self,
      w150D5Samples0143Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0144Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9472, 10716, 12132, 13188, 19292], 18⟩, ⟨⟨0, 615410⟩, ⟨0, 0⟩, ⟨9384592, 0⟩, ⟨36, 0⟩, ⟨16602546, 0⟩⟩⟩]

theorem w150D5Samples0144Chunk01_first : w150D5Samples0144Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0144Chunk01_second : w150D5Samples0144Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0144Chunk01_third : w150D5Samples0144Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0144Chunk01_fourth : w150D5Samples0144Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0144Chunk01_fifth : w150D5Samples0144Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0144 : List (SampleRow 5) :=
  w150D5Samples0144Chunk01

theorem w150D5Samples0144_first {row : SampleRow 5} (h : row ∈ w150D5Samples0144) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0144.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0144, List.all_append, Bool.and_self,
      w150D5Samples0144Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0144_second {row : SampleRow 5} (h : row ∈ w150D5Samples0144) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0144.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0144, List.all_append, Bool.and_self,
      w150D5Samples0144Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0144_third {row : SampleRow 5} (h : row ∈ w150D5Samples0144) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0144.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0144, List.all_append, Bool.and_self,
      w150D5Samples0144Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0144_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0144) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0144.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0144, List.all_append, Bool.and_self,
      w150D5Samples0144Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0144_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0144) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0144.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0144, List.all_append, Bool.and_self,
      w150D5Samples0144Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0145Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7918, 9162, 10784, 11800, 17936], 16⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨7999976, 0⟩, ⟨7333370, 0⟩, ⟨16807248, 0⟩⟩⟩]

theorem w150D5Samples0145Chunk01_first : w150D5Samples0145Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0145Chunk01_second : w150D5Samples0145Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0145Chunk01_third : w150D5Samples0145Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0145Chunk01_fourth : w150D5Samples0145Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0145Chunk01_fifth : w150D5Samples0145Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0145 : List (SampleRow 5) :=
  w150D5Samples0145Chunk01

theorem w150D5Samples0145_first {row : SampleRow 5} (h : row ∈ w150D5Samples0145) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0145.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0145, List.all_append, Bool.and_self,
      w150D5Samples0145Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0145_second {row : SampleRow 5} (h : row ∈ w150D5Samples0145) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0145.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0145, List.all_append, Bool.and_self,
      w150D5Samples0145Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0145_third {row : SampleRow 5} (h : row ∈ w150D5Samples0145) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0145.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0145, List.all_append, Bool.and_self,
      w150D5Samples0145Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0145_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0145) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0145.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0145, List.all_append, Bool.and_self,
      w150D5Samples0145Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0145_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0145) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0145.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0145, List.all_append, Bool.and_self,
      w150D5Samples0145Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0146Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5929, 6843, 8096, 8812, 13520], 12⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨5307670, 0⟩, ⟨13777814, 0⟩, ⟨26487588, 0⟩⟩⟩,
  ⟨⟨![6198, 7346, 8088, 8144, 13424], 12⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨11846128, 0⟩, ⟨36, 0⟩, ⟨9217506, 0⟩⟩⟩]

theorem w150D5Samples0146Chunk01_first : w150D5Samples0146Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0146Chunk01_second : w150D5Samples0146Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0146Chunk01_third : w150D5Samples0146Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0146Chunk01_fourth : w150D5Samples0146Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0146Chunk01_fifth : w150D5Samples0146Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0146 : List (SampleRow 5) :=
  w150D5Samples0146Chunk01

theorem w150D5Samples0146_first {row : SampleRow 5} (h : row ∈ w150D5Samples0146) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0146.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0146, List.all_append, Bool.and_self,
      w150D5Samples0146Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0146_second {row : SampleRow 5} (h : row ∈ w150D5Samples0146) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0146.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0146, List.all_append, Bool.and_self,
      w150D5Samples0146Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0146_third {row : SampleRow 5} (h : row ∈ w150D5Samples0146) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0146.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0146, List.all_append, Bool.and_self,
      w150D5Samples0146Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0146_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0146) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0146.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0146, List.all_append, Bool.and_self,
      w150D5Samples0146Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0146_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0146) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0146.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0146, List.all_append, Bool.and_self,
      w150D5Samples0146Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0147Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9198, 10986, 12128, 12304, 20184], 18⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨9999976, 0⟩, ⟨36, 0⟩, ⟨16602548, 0⟩⟩⟩]

theorem w150D5Samples0147Chunk01_first : w150D5Samples0147Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0147Chunk01_second : w150D5Samples0147Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0147Chunk01_third : w150D5Samples0147Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0147Chunk01_fourth : w150D5Samples0147Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0147Chunk01_fifth : w150D5Samples0147Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0147 : List (SampleRow 5) :=
  w150D5Samples0147Chunk01

theorem w150D5Samples0147_first {row : SampleRow 5} (h : row ∈ w150D5Samples0147) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0147.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0147, List.all_append, Bool.and_self,
      w150D5Samples0147Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0147_second {row : SampleRow 5} (h : row ∈ w150D5Samples0147) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0147.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0147, List.all_append, Bool.and_self,
      w150D5Samples0147Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0147_third {row : SampleRow 5} (h : row ∈ w150D5Samples0147) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0147.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0147, List.all_append, Bool.and_self,
      w150D5Samples0147Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0147_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0147) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0147.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0147, List.all_append, Bool.and_self,
      w150D5Samples0147Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0147_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0147) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0147.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0147, List.all_append, Bool.and_self,
      w150D5Samples0147Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0148Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6114, 7318, 8096, 8152, 13520], 12⟩, ⟨⟨0, 28⟩, ⟨0, 0⟩, ⟨7307670, 0⟩, ⟨6444480, 0⟩, ⟨26282888, 0⟩⟩⟩]

theorem w150D5Samples0148Chunk01_first : w150D5Samples0148Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0148Chunk01_second : w150D5Samples0148Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0148Chunk01_third : w150D5Samples0148Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0148Chunk01_fourth : w150D5Samples0148Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0148Chunk01_fifth : w150D5Samples0148Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0148 : List (SampleRow 5) :=
  w150D5Samples0148Chunk01

theorem w150D5Samples0148_first {row : SampleRow 5} (h : row ∈ w150D5Samples0148) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0148.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0148, List.all_append, Bool.and_self,
      w150D5Samples0148Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0148_second {row : SampleRow 5} (h : row ∈ w150D5Samples0148) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0148.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0148, List.all_append, Bool.and_self,
      w150D5Samples0148Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0148_third {row : SampleRow 5} (h : row ∈ w150D5Samples0148) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0148.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0148, List.all_append, Bool.and_self,
      w150D5Samples0148Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0148_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0148) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0148.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0148, List.all_append, Bool.and_self,
      w150D5Samples0148Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0148_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0148) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0148.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0148, List.all_append, Bool.and_self,
      w150D5Samples0148Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0149Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9794, 11142, 13480, 14424, 23160], 20⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4076898, 0⟩, ⟨13777814, 0⟩, ⟨26487588, 0⟩⟩⟩]

theorem w150D5Samples0149Chunk01_first : w150D5Samples0149Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0149Chunk01_second : w150D5Samples0149Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0149Chunk01_third : w150D5Samples0149Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0149Chunk01_fourth : w150D5Samples0149Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0149Chunk01_fifth : w150D5Samples0149Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0149 : List (SampleRow 5) :=
  w150D5Samples0149Chunk01

theorem w150D5Samples0149_first {row : SampleRow 5} (h : row ∈ w150D5Samples0149) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0149.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0149, List.all_append, Bool.and_self,
      w150D5Samples0149Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0149_second {row : SampleRow 5} (h : row ∈ w150D5Samples0149) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0149.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0149, List.all_append, Bool.and_self,
      w150D5Samples0149Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0149_third {row : SampleRow 5} (h : row ∈ w150D5Samples0149) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0149.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0149, List.all_append, Bool.and_self,
      w150D5Samples0149Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0149_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0149) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0149.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0149, List.all_append, Bool.and_self,
      w150D5Samples0149Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0149_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0149) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0149.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0149, List.all_append, Bool.and_self,
      w150D5Samples0149Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0150Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6102, 7314, 8088, 8136, 13560], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨6076898, 0⟩, ⟨6444480, 0⟩, ⟨26282888, 0⟩⟩⟩,
  ⟨⟨![5638, 5970, 8088, 8772, 14732], 12⟩, ⟨⟨0, 1230794⟩, ⟨0, 0⟩, ⟨4076898, 0⟩, ⟨5777814, 0⟩, ⟨26487588, 0⟩⟩⟩]

theorem w150D5Samples0150Chunk01_first : w150D5Samples0150Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0150Chunk01_second : w150D5Samples0150Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0150Chunk01_third : w150D5Samples0150Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0150Chunk01_fourth : w150D5Samples0150Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0150Chunk01_fifth : w150D5Samples0150Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0150 : List (SampleRow 5) :=
  w150D5Samples0150Chunk01

theorem w150D5Samples0150_first {row : SampleRow 5} (h : row ∈ w150D5Samples0150) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0150.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0150, List.all_append, Bool.and_self,
      w150D5Samples0150Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0150_second {row : SampleRow 5} (h : row ∈ w150D5Samples0150) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0150.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0150, List.all_append, Bool.and_self,
      w150D5Samples0150Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0150_third {row : SampleRow 5} (h : row ∈ w150D5Samples0150) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0150.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0150, List.all_append, Bool.and_self,
      w150D5Samples0150Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0150_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0150) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0150.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0150, List.all_append, Bool.and_self,
      w150D5Samples0150Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0150_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0150) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0150.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0150, List.all_append, Bool.and_self,
      w150D5Samples0150Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
