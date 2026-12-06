import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0106Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5085, 5184, 6550, 6808, 6937, 9036], 11⟩, ⟨⟨0, 141846266⟩, ⟨0, 240000000⟩, ⟨0, 76153952⟩, ⟨174000112, 0⟩, ⟨90676426, 0⟩⟩⟩]

theorem w150D6Samples0106Chunk01_first : w150D6Samples0106Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0106Chunk01_second : w150D6Samples0106Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0106Chunk01_third : w150D6Samples0106Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0106Chunk01_fourth : w150D6Samples0106Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0106Chunk01_fifth : w150D6Samples0106Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0106Chunk02 : List (SampleRow 6) := [
  ⟨⟨![4638, 4794, 5606, 5978, 6164, 8820], 10⟩, ⟨⟨0, 141846266⟩, ⟨0, 240000000⟩, ⟨0, 71230876⟩, ⟨176666778, 0⟩, ⟨84149930, 0⟩⟩⟩]

theorem w150D6Samples0106Chunk02_first : w150D6Samples0106Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0106Chunk02_second : w150D6Samples0106Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0106Chunk02_third : w150D6Samples0106Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0106Chunk02_fourth : w150D6Samples0106Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0106Chunk02_fifth : w150D6Samples0106Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0106 : List (SampleRow 6) :=
  w150D6Samples0106Chunk01 ++ w150D6Samples0106Chunk02

theorem w150D6Samples0106_first {row : SampleRow 6} (h : row ∈ w150D6Samples0106) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0106.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0106, List.all_append, Bool.and_self,
      w150D6Samples0106Chunk01_first, w150D6Samples0106Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0106_second {row : SampleRow 6} (h : row ∈ w150D6Samples0106) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0106.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0106, List.all_append, Bool.and_self,
      w150D6Samples0106Chunk01_second, w150D6Samples0106Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0106_third {row : SampleRow 6} (h : row ∈ w150D6Samples0106) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0106.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0106, List.all_append, Bool.and_self,
      w150D6Samples0106Chunk01_third, w150D6Samples0106Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0106_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0106) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0106.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0106, List.all_append, Bool.and_self,
      w150D6Samples0106Chunk01_fourth, w150D6Samples0106Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0106_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0106) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0106.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0106, List.all_append, Bool.and_self,
      w150D6Samples0106Chunk01_fifth, w150D6Samples0106Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0107Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5147, 5246, 6512, 6770, 6961, 8964], 11⟩, ⟨⟨0, 141384726⟩, ⟨0, 240000000⟩, ⟨0, 66000106⟩, ⟨156666778, 0⟩, ⟨81152068, 0⟩⟩⟩]

theorem w150D6Samples0107Chunk01_first : w150D6Samples0107Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0107Chunk01_second : w150D6Samples0107Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0107Chunk01_third : w150D6Samples0107Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0107Chunk01_fourth : w150D6Samples0107Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0107Chunk01_fifth : w150D6Samples0107Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0107 : List (SampleRow 6) :=
  w150D6Samples0107Chunk01

theorem w150D6Samples0107_first {row : SampleRow 6} (h : row ∈ w150D6Samples0107) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0107.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0107, List.all_append, Bool.and_self,
      w150D6Samples0107Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0107_second {row : SampleRow 6} (h : row ∈ w150D6Samples0107) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0107.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0107, List.all_append, Bool.and_self,
      w150D6Samples0107Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0107_third {row : SampleRow 6} (h : row ∈ w150D6Samples0107) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0107.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0107, List.all_append, Bool.and_self,
      w150D6Samples0107Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0107_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0107) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0107.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0107, List.all_append, Bool.and_self,
      w150D6Samples0107Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0107_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0107) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0107.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0107, List.all_append, Bool.and_self,
      w150D6Samples0107Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0108Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6636, 6870, 7710, 8238, 8637, 12309], 14⟩, ⟨⟨0, 141384726⟩, ⟨0, 240000000⟩, ⟨0, 61077030⟩, ⟨159333444, 0⟩, ⟨74625572, 0⟩⟩⟩]

theorem w150D6Samples0108Chunk01_first : w150D6Samples0108Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0108Chunk01_second : w150D6Samples0108Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0108Chunk01_third : w150D6Samples0108Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0108Chunk01_fourth : w150D6Samples0108Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0108Chunk01_fifth : w150D6Samples0108Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0108 : List (SampleRow 6) :=
  w150D6Samples0108Chunk01

theorem w150D6Samples0108_first {row : SampleRow 6} (h : row ∈ w150D6Samples0108) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0108.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0108, List.all_append, Bool.and_self,
      w150D6Samples0108Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0108_second {row : SampleRow 6} (h : row ∈ w150D6Samples0108) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0108.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0108, List.all_append, Bool.and_self,
      w150D6Samples0108Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0108_third {row : SampleRow 6} (h : row ∈ w150D6Samples0108) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0108.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0108, List.all_append, Bool.and_self,
      w150D6Samples0108Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0108_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0108) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0108.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0108, List.all_append, Bool.and_self,
      w150D6Samples0108Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0108_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0108) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0108.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0108, List.all_append, Bool.and_self,
      w150D6Samples0108Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0109Chunk01 : List (SampleRow 6) := [
  ⟨⟨![5231, 5330, 6473, 6815, 6877, 8874], 11⟩, ⟨⟨0, 140923186⟩, ⟨0, 240000000⟩, ⟨0, 55846260⟩, ⟨139333444, 0⟩, ⟨71627710, 0⟩⟩⟩]

theorem w150D6Samples0109Chunk01_first : w150D6Samples0109Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0109Chunk01_second : w150D6Samples0109Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0109Chunk01_third : w150D6Samples0109Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0109Chunk01_fourth : w150D6Samples0109Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0109Chunk01_fifth : w150D6Samples0109Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0109 : List (SampleRow 6) :=
  w150D6Samples0109Chunk01

theorem w150D6Samples0109_first {row : SampleRow 6} (h : row ∈ w150D6Samples0109) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0109.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0109, List.all_append, Bool.and_self,
      w150D6Samples0109Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0109_second {row : SampleRow 6} (h : row ∈ w150D6Samples0109) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0109.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0109, List.all_append, Bool.and_self,
      w150D6Samples0109Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0109_third {row : SampleRow 6} (h : row ∈ w150D6Samples0109) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0109.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0109, List.all_append, Bool.and_self,
      w150D6Samples0109Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0109_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0109) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0109.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0109, List.all_append, Bool.and_self,
      w150D6Samples0109Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0109_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0109) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0109.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0109, List.all_append, Bool.and_self,
      w150D6Samples0109Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0110Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7727, 8045, 8684, 9529, 9652, 13963], 16⟩, ⟨⟨0, 140923186⟩, ⟨0, 240000000⟩, ⟨0, 50923184⟩, ⟨142000110, 0⟩, ⟨65101214, 0⟩⟩⟩]

theorem w150D6Samples0110Chunk01_first : w150D6Samples0110Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0110Chunk01_second : w150D6Samples0110Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0110Chunk01_third : w150D6Samples0110Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0110Chunk01_fourth : w150D6Samples0110Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0110Chunk01_fifth : w150D6Samples0110Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0110 : List (SampleRow 6) :=
  w150D6Samples0110Chunk01

theorem w150D6Samples0110_first {row : SampleRow 6} (h : row ∈ w150D6Samples0110) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0110.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0110, List.all_append, Bool.and_self,
      w150D6Samples0110Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0110_second {row : SampleRow 6} (h : row ∈ w150D6Samples0110) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0110.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0110, List.all_append, Bool.and_self,
      w150D6Samples0110Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0110_third {row : SampleRow 6} (h : row ∈ w150D6Samples0110) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0110.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0110, List.all_append, Bool.and_self,
      w150D6Samples0110Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0110_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0110) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0110.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0110, List.all_append, Bool.and_self,
      w150D6Samples0110Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0110_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0110) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0110.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0110, List.all_append, Bool.and_self,
      w150D6Samples0110Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
