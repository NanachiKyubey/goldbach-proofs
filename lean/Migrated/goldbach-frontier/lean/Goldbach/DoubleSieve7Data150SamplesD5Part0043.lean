import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0212Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7584, 7992, 8088, 9096, 10440], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076956⟩, ⟨32000012, 0⟩, ⟨40909818, 0⟩⟩⟩,
  ⟨⟨![7408, 7992, 8096, 8920, 10784], 12⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨29333346, 0⟩, ⟨29296356, 0⟩⟩⟩]

theorem w150D5Samples0212Chunk01_first : w150D5Samples0212Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0212Chunk01_second : w150D5Samples0212Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0212Chunk01_third : w150D5Samples0212Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0212Chunk01_fourth : w150D5Samples0212Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0212Chunk01_fifth : w150D5Samples0212Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0212 : List (SampleRow 5) :=
  w150D5Samples0212Chunk01

theorem w150D5Samples0212_first {row : SampleRow 5} (h : row ∈ w150D5Samples0212) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0212.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0212, List.all_append, Bool.and_self,
      w150D5Samples0212Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0212_second {row : SampleRow 5} (h : row ∈ w150D5Samples0212) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0212.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0212, List.all_append, Bool.and_self,
      w150D5Samples0212Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0212_third {row : SampleRow 5} (h : row ∈ w150D5Samples0212) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0212.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0212, List.all_append, Bool.and_self,
      w150D5Samples0212Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0212_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0212) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0212.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0212, List.all_append, Bool.and_self,
      w150D5Samples0212Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0212_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0212) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0212.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0212, List.all_append, Bool.and_self,
      w150D5Samples0212Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0213Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7392, 7968, 8088, 8904, 10848], 12⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨0, 9538488⟩, ⟨5333346, 0⟩, ⟨32983536, 0⟩⟩⟩,
  ⟨⟨![7344, 8016, 8088, 8856, 10896], 12⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨2666680, 0⟩, ⟨18854048, 0⟩⟩⟩]

theorem w150D5Samples0213Chunk01_first : w150D5Samples0213Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0213Chunk01_second : w150D5Samples0213Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0213Chunk01_third : w150D5Samples0213Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0213Chunk01_fourth : w150D5Samples0213Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0213Chunk01_fifth : w150D5Samples0213Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0213 : List (SampleRow 5) :=
  w150D5Samples0213Chunk01

theorem w150D5Samples0213_first {row : SampleRow 5} (h : row ∈ w150D5Samples0213) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0213.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0213, List.all_append, Bool.and_self,
      w150D5Samples0213Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0213_second {row : SampleRow 5} (h : row ∈ w150D5Samples0213) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0213.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0213, List.all_append, Bool.and_self,
      w150D5Samples0213Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0213_third {row : SampleRow 5} (h : row ∈ w150D5Samples0213) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0213.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0213, List.all_append, Bool.and_self,
      w150D5Samples0213Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0213_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0213) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0213.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0213, List.all_append, Bool.and_self,
      w150D5Samples0213Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0213_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0213) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0213.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0213, List.all_append, Bool.and_self,
      w150D5Samples0213Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0214Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9876, 11996, 12136, 13360, 17432], 18⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨2666680, 0⟩, ⟨18854048, 0⟩⟩⟩]

theorem w150D5Samples0214Chunk01_first : w150D5Samples0214Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0214Chunk01_second : w150D5Samples0214Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0214Chunk01_third : w150D5Samples0214Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0214Chunk01_fourth : w150D5Samples0214Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0214Chunk01_fifth : w150D5Samples0214Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0214 : List (SampleRow 5) :=
  w150D5Samples0214Chunk01

theorem w150D5Samples0214_first {row : SampleRow 5} (h : row ∈ w150D5Samples0214) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0214.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0214, List.all_append, Bool.and_self,
      w150D5Samples0214Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0214_second {row : SampleRow 5} (h : row ∈ w150D5Samples0214) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0214.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0214, List.all_append, Bool.and_self,
      w150D5Samples0214Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0214_third {row : SampleRow 5} (h : row ∈ w150D5Samples0214) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0214.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0214, List.all_append, Bool.and_self,
      w150D5Samples0214Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0214_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0214) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0214.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0214, List.all_append, Bool.and_self,
      w150D5Samples0214Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0214_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0214) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0214.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0214, List.all_append, Bool.and_self,
      w150D5Samples0214Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0215Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9792, 10656, 10784, 10912, 15456], 16⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538436, 0⟩, ⟨14, 0⟩, ⟨9913664, 0⟩⟩⟩]

theorem w150D5Samples0215Chunk01_first : w150D5Samples0215Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0215Chunk01_second : w150D5Samples0215Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0215Chunk01_third : w150D5Samples0215Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0215Chunk01_fourth : w150D5Samples0215Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0215Chunk01_fifth : w150D5Samples0215Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0215 : List (SampleRow 5) :=
  w150D5Samples0215Chunk01

theorem w150D5Samples0215_first {row : SampleRow 5} (h : row ∈ w150D5Samples0215) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0215.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0215, List.all_append, Bool.and_self,
      w150D5Samples0215Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0215_second {row : SampleRow 5} (h : row ∈ w150D5Samples0215) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0215.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0215, List.all_append, Bool.and_self,
      w150D5Samples0215Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0215_third {row : SampleRow 5} (h : row ∈ w150D5Samples0215) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0215.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0215, List.all_append, Bool.and_self,
      w150D5Samples0215Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0215_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0215) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0215.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0215, List.all_append, Bool.and_self,
      w150D5Samples0215Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0215_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0215) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0215.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0215, List.all_append, Bool.and_self,
      w150D5Samples0215Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0216Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6832, 9328, 9440, 10114, 14686], 14⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨2666680, 0⟩, ⟨18854048, 0⟩⟩⟩,
  ⟨⟨![5512, 7960, 8088, 8860, 12780], 12⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 2461564⟩, ⟨138666680, 0⟩, ⟨185025202, 0⟩⟩⟩]

theorem w150D5Samples0216Chunk01_first : w150D5Samples0216Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0216Chunk01_second : w150D5Samples0216Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0216Chunk01_third : w150D5Samples0216Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0216Chunk01_fourth : w150D5Samples0216Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0216Chunk01_fifth : w150D5Samples0216Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0216 : List (SampleRow 5) :=
  w150D5Samples0216Chunk01

theorem w150D5Samples0216_first {row : SampleRow 5} (h : row ∈ w150D5Samples0216) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0216.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0216, List.all_append, Bool.and_self,
      w150D5Samples0216Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0216_second {row : SampleRow 5} (h : row ∈ w150D5Samples0216) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0216.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0216, List.all_append, Bool.and_self,
      w150D5Samples0216Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0216_third {row : SampleRow 5} (h : row ∈ w150D5Samples0216) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0216.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0216, List.all_append, Bool.and_self,
      w150D5Samples0216Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0216_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0216) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0216.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0216, List.all_append, Bool.and_self,
      w150D5Samples0216Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0216_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0216) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0216.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0216, List.all_append, Bool.and_self,
      w150D5Samples0216Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0217Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9616, 12644, 12808, 12964, 20368], 19⟩, ⟨⟨0, 4615408⟩, ⟨0, 0⟩, ⟨9538436, 0⟩, ⟨14, 0⟩, ⟨9913664, 0⟩⟩⟩]

theorem w150D5Samples0217Chunk01_first : w150D5Samples0217Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0217Chunk01_second : w150D5Samples0217Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0217Chunk01_third : w150D5Samples0217Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0217Chunk01_fourth : w150D5Samples0217Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0217Chunk01_fifth : w150D5Samples0217Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0217 : List (SampleRow 5) :=
  w150D5Samples0217Chunk01

theorem w150D5Samples0217_first {row : SampleRow 5} (h : row ∈ w150D5Samples0217) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0217.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0217, List.all_append, Bool.and_self,
      w150D5Samples0217Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0217_second {row : SampleRow 5} (h : row ∈ w150D5Samples0217) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0217.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0217, List.all_append, Bool.and_self,
      w150D5Samples0217Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0217_third {row : SampleRow 5} (h : row ∈ w150D5Samples0217) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0217.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0217, List.all_append, Bool.and_self,
      w150D5Samples0217Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0217_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0217) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0217.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0217, List.all_append, Bool.and_self,
      w150D5Samples0217Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0217_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0217) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0217.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0217, List.all_append, Bool.and_self,
      w150D5Samples0217Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0218Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3688, 5300, 5392, 5512, 8908], 8⟩, ⟨⟨0, 615408⟩, ⟨0, 0⟩, ⟨7076898, 0⟩, ⟨136000014, 0⟩, ⟨176084818, 0⟩⟩⟩,
  ⟨⟨![6472, 9328, 9440, 9500, 15660], 14⟩, ⟨⟨1576898, 0⟩, ⟨0, 0⟩, ⟨15730742, 0⟩, ⟨14, 0⟩, ⟨9913666, 0⟩⟩⟩]

theorem w150D5Samples0218Chunk01_first : w150D5Samples0218Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0218Chunk01_second : w150D5Samples0218Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0218Chunk01_third : w150D5Samples0218Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0218Chunk01_fourth : w150D5Samples0218Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0218Chunk01_fifth : w150D5Samples0218Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0218 : List (SampleRow 5) :=
  w150D5Samples0218Chunk01

theorem w150D5Samples0218_first {row : SampleRow 5} (h : row ∈ w150D5Samples0218) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0218.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0218, List.all_append, Bool.and_self,
      w150D5Samples0218Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0218_second {row : SampleRow 5} (h : row ∈ w150D5Samples0218) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0218.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0218, List.all_append, Bool.and_self,
      w150D5Samples0218Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0218_third {row : SampleRow 5} (h : row ∈ w150D5Samples0218) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0218.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0218, List.all_append, Bool.and_self,
      w150D5Samples0218Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0218_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0218) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0218.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0218, List.all_append, Bool.and_self,
      w150D5Samples0218Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0218_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0218) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0218.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0218, List.all_append, Bool.and_self,
      w150D5Samples0218Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0219Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6432, 9288, 9432, 9548, 15700], 14⟩, ⟨⟨1576898, 0⟩, ⟨0, 0⟩, ⟨9269204, 0⟩, ⟨136000014, 0⟩, ⟨176084820, 0⟩⟩⟩,
  ⟨⟨![4124, 5960, 6072, 6104, 10140], 9⟩, ⟨⟨1576898, 0⟩, ⟨0, 0⟩, ⟨0, 135961564⟩, ⟨274666680, 0⟩, ⟨341217510, 0⟩⟩⟩,
  ⟨⟨![3660, 5292, 5392, 5420, 9036], 8⟩, ⟨⟨2769208, 0⟩, ⟨0, 0⟩, ⟨0, 134769258⟩, ⟨274666680, 0⟩, ⟨341217510, 0⟩⟩⟩]

theorem w150D5Samples0219Chunk01_first : w150D5Samples0219Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0219Chunk01_second : w150D5Samples0219Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0219Chunk01_third : w150D5Samples0219Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0219Chunk01_fourth : w150D5Samples0219Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0219Chunk01_fifth : w150D5Samples0219Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0219 : List (SampleRow 5) :=
  w150D5Samples0219Chunk01

theorem w150D5Samples0219_first {row : SampleRow 5} (h : row ∈ w150D5Samples0219) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0219.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0219, List.all_append, Bool.and_self,
      w150D5Samples0219Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0219_second {row : SampleRow 5} (h : row ∈ w150D5Samples0219) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0219.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0219, List.all_append, Bool.and_self,
      w150D5Samples0219Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0219_third {row : SampleRow 5} (h : row ∈ w150D5Samples0219) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0219.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0219, List.all_append, Bool.and_self,
      w150D5Samples0219Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0219_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0219) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0219.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0219, List.all_append, Bool.and_self,
      w150D5Samples0219Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0219_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0219) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0219.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0219, List.all_append, Bool.and_self,
      w150D5Samples0219Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
