import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Samples0442Chunk01 : List (SampleRow 6) := [
  ⟨⟨![2821, 2872, 3008, 3790, 4291, 4818], 6⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 93153936⟩, ⟨96666786, 0⟩, ⟨98745250, 0⟩⟩⟩]

theorem w150D6Samples0442Chunk01_first : w150D6Samples0442Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0442Chunk01_second : w150D6Samples0442Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0442Chunk01_third : w150D6Samples0442Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0442Chunk01_fourth : w150D6Samples0442Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0442Chunk01_fifth : w150D6Samples0442Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0442 : List (SampleRow 6) :=
  w150D6Samples0442Chunk01

theorem w150D6Samples0442_first {row : SampleRow 6} (h : row ∈ w150D6Samples0442) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0442.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0442, List.all_append, Bool.and_self,
      w150D6Samples0442Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0442_second {row : SampleRow 6} (h : row ∈ w150D6Samples0442) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0442.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0442, List.all_append, Bool.and_self,
      w150D6Samples0442Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0442_third {row : SampleRow 6} (h : row ∈ w150D6Samples0442) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0442.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0442, List.all_append, Bool.and_self,
      w150D6Samples0442Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0442_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0442) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0442.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0442, List.all_append, Bool.and_self,
      w150D6Samples0442Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0442_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0442) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0442.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0442, List.all_append, Bool.and_self,
      w150D6Samples0442Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0443Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7182, 7562, 8078, 8954, 10222, 12002], 15⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 86230860⟩, ⟨109555674, 0⟩, ⟨91822174, 0⟩⟩⟩]

theorem w150D6Samples0443Chunk01_first : w150D6Samples0443Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0443Chunk01_second : w150D6Samples0443Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0443Chunk01_third : w150D6Samples0443Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0443Chunk01_fourth : w150D6Samples0443Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0443Chunk01_fifth : w150D6Samples0443Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0443 : List (SampleRow 6) :=
  w150D6Samples0443Chunk01

theorem w150D6Samples0443_first {row : SampleRow 6} (h : row ∈ w150D6Samples0443) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0443.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0443, List.all_append, Bool.and_self,
      w150D6Samples0443Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0443_second {row : SampleRow 6} (h : row ∈ w150D6Samples0443) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0443.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0443, List.all_append, Bool.and_self,
      w150D6Samples0443Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0443_third {row : SampleRow 6} (h : row ∈ w150D6Samples0443) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0443.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0443, List.all_append, Bool.and_self,
      w150D6Samples0443Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0443_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0443) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0443.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0443, List.all_append, Bool.and_self,
      w150D6Samples0443Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0443_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0443) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0443.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0443, List.all_append, Bool.and_self,
      w150D6Samples0443Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0444Chunk01 : List (SampleRow 6) := [
  ⟨⟨![7734, 8200, 8481, 9423, 10848, 12914], 16⟩, ⟨⟨0, 169692402⟩, ⟨0, 240000000⟩, ⟨0, 82769322⟩, ⟨116000118, 0⟩, ⟨88360636, 0⟩⟩⟩]

theorem w150D6Samples0444Chunk01_first : w150D6Samples0444Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0444Chunk01_second : w150D6Samples0444Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0444Chunk01_third : w150D6Samples0444Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0444Chunk01_fourth : w150D6Samples0444Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0444Chunk01_fifth : w150D6Samples0444Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0444 : List (SampleRow 6) :=
  w150D6Samples0444Chunk01

theorem w150D6Samples0444_first {row : SampleRow 6} (h : row ∈ w150D6Samples0444) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0444.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0444, List.all_append, Bool.and_self,
      w150D6Samples0444Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0444_second {row : SampleRow 6} (h : row ∈ w150D6Samples0444) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0444.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0444, List.all_append, Bool.and_self,
      w150D6Samples0444Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0444_third {row : SampleRow 6} (h : row ∈ w150D6Samples0444) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0444.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0444, List.all_append, Bool.and_self,
      w150D6Samples0444Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0444_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0444) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0444.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0444, List.all_append, Bool.and_self,
      w150D6Samples0444Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0444_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0444) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0444.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0444, List.all_append, Bool.and_self,
      w150D6Samples0444Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0445Chunk01 : List (SampleRow 6) := [
  ⟨⟨![4821, 5295, 5612, 5628, 6776, 7868], 10⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 76077014⟩, ⟨89555674, 0⟩, ⟨83528586, 0⟩⟩⟩]

theorem w150D6Samples0445Chunk01_first : w150D6Samples0445Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0445Chunk01_second : w150D6Samples0445Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0445Chunk01_third : w150D6Samples0445Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0445Chunk01_fourth : w150D6Samples0445Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0445Chunk01_fifth : w150D6Samples0445Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0445 : List (SampleRow 6) :=
  w150D6Samples0445Chunk01

theorem w150D6Samples0445_first {row : SampleRow 6} (h : row ∈ w150D6Samples0445) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0445.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0445, List.all_append, Bool.and_self,
      w150D6Samples0445Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0445_second {row : SampleRow 6} (h : row ∈ w150D6Samples0445) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0445.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0445, List.all_append, Bool.and_self,
      w150D6Samples0445Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0445_third {row : SampleRow 6} (h : row ∈ w150D6Samples0445) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0445.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0445, List.all_append, Bool.and_self,
      w150D6Samples0445Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0445_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0445) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0445.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0445, List.all_append, Bool.and_self,
      w150D6Samples0445Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0445_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0445) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0445.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0445, List.all_append, Bool.and_self,
      w150D6Samples0445Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D6Samples0446Chunk01 : List (SampleRow 6) := [
  ⟨⟨![6783, 7437, 7812, 7860, 9480, 11028], 14⟩, ⟨⟨0, 169230862⟩, ⟨0, 240000000⟩, ⟨0, 72615476⟩, ⟨96000118, 0⟩, ⟨80067048, 0⟩⟩⟩]

theorem w150D6Samples0446Chunk01_first : w150D6Samples0446Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D6Samples0446Chunk01_second : w150D6Samples0446Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D6Samples0446Chunk01_third : w150D6Samples0446Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D6Samples0446Chunk01_fourth : w150D6Samples0446Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D6Samples0446Chunk01_fifth : w150D6Samples0446Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D6Samples0446 : List (SampleRow 6) :=
  w150D6Samples0446Chunk01

theorem w150D6Samples0446_first {row : SampleRow 6} (h : row ∈ w150D6Samples0446) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D6Samples0446.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D6Samples0446, List.all_append, Bool.and_self,
      w150D6Samples0446Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0446_second {row : SampleRow 6} (h : row ∈ w150D6Samples0446) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D6Samples0446.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D6Samples0446, List.all_append, Bool.and_self,
      w150D6Samples0446Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0446_third {row : SampleRow 6} (h : row ∈ w150D6Samples0446) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D6Samples0446.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D6Samples0446, List.all_append, Bool.and_self,
      w150D6Samples0446Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0446_fourth {row : SampleRow 6} (h : row ∈ w150D6Samples0446) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D6Samples0446.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D6Samples0446, List.all_append, Bool.and_self,
      w150D6Samples0446Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D6Samples0446_fifth {row : SampleRow 6} (h : row ∈ w150D6Samples0446) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D6Samples0446.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D6Samples0446, List.all_append, Bool.and_self,
      w150D6Samples0446Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
