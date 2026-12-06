import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0277Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6728, 6744, 6784, 7334, 8410], 10⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999974, 0⟩, ⟨0, 81333310⟩, ⟨62749558, 0⟩⟩⟩,
  ⟨⟨![5380, 5392, 5424, 5440, 7164], 8⟩, ⟨⟨265538428, 0⟩, ⟨248000000, 0⟩, ⟨232615358, 0⟩, ⟨0, 217333310⟩, ⟨51788020, 0⟩⟩⟩,
  ⟨⟨![4036, 4048, 4060, 4068, 5388], 6⟩, ⟨⟨391384582, 0⟩, ⟨372000000, 0⟩, ⟨363230744, 0⟩, ⟨0, 353333310⟩, ⟨42211096, 0⟩⟩⟩]

theorem w150D5Samples0277Chunk01_first : w150D5Samples0277Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0277Chunk01_second : w150D5Samples0277Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0277Chunk01_third : w150D5Samples0277Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0277Chunk01_fourth : w150D5Samples0277Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0277Chunk01_fifth : w150D5Samples0277Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0277Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3366, 3370, 3382, 3386, 4496], 5⟩, ⟨⟨517230736, 0⟩, ⟨496000000, 0⟩, ⟨493846130, 0⟩, ⟨0, 489333310⟩, ⟨32634172, 0⟩⟩⟩,
  ⟨⟨![3362, 3366, 3382, 3386, 4504], 5⟩, ⟨⟨517230744, 0⟩, ⟨496000000, 0⟩, ⟨493846136, 0⟩, ⟨0, 513333310⟩, ⟨32634172, 0⟩⟩⟩]

theorem w150D5Samples0277Chunk02_first : w150D5Samples0277Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0277Chunk02_second : w150D5Samples0277Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0277Chunk02_third : w150D5Samples0277Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0277Chunk02_fourth : w150D5Samples0277Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0277Chunk02_fifth : w150D5Samples0277Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0277 : List (SampleRow 5) :=
  w150D5Samples0277Chunk01 ++ w150D5Samples0277Chunk02

theorem w150D5Samples0277_first {row : SampleRow 5} (h : row ∈ w150D5Samples0277) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0277.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0277, List.all_append, Bool.and_self,
      w150D5Samples0277Chunk01_first, w150D5Samples0277Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0277_second {row : SampleRow 5} (h : row ∈ w150D5Samples0277) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0277.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0277, List.all_append, Bool.and_self,
      w150D5Samples0277Chunk01_second, w150D5Samples0277Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0277_third {row : SampleRow 5} (h : row ∈ w150D5Samples0277) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0277.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0277, List.all_append, Bool.and_self,
      w150D5Samples0277Chunk01_third, w150D5Samples0277Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0277_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0277) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0277.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0277, List.all_append, Bool.and_self,
      w150D5Samples0277Chunk01_fourth, w150D5Samples0277Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0277_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0277) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0277.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0277, List.all_append, Bool.and_self,
      w150D5Samples0277Chunk01_fifth, w150D5Samples0277Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0278Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4708, 4720, 4744, 5508, 5520], 7⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999970, 0⟩, ⟨0, 65333320⟩, ⟨46429898, 0⟩⟩⟩,
  ⟨⟨![11460, 11753, 12313, 12637, 13037], 17⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615404⟩, ⟨32000036, 0⟩, ⟨69447008, 0⟩⟩⟩,
  ⟨⟨![8088, 8264, 8384, 8708, 9756], 12⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨48000030, 0⟩, ⟨61114098, 0⟩⟩⟩]

theorem w150D5Samples0278Chunk01_first : w150D5Samples0278Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0278Chunk01_second : w150D5Samples0278Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0278Chunk01_third : w150D5Samples0278Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0278Chunk01_fourth : w150D5Samples0278Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0278Chunk01_fifth : w150D5Samples0278Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0278 : List (SampleRow 5) :=
  w150D5Samples0278Chunk01

theorem w150D5Samples0278_first {row : SampleRow 5} (h : row ∈ w150D5Samples0278) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0278.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0278, List.all_append, Bool.and_self,
      w150D5Samples0278Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0278_second {row : SampleRow 5} (h : row ∈ w150D5Samples0278) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0278.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0278, List.all_append, Bool.and_self,
      w150D5Samples0278Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0278_third {row : SampleRow 5} (h : row ∈ w150D5Samples0278) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0278.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0278, List.all_append, Bool.and_self,
      w150D5Samples0278Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0278_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0278) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0278.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0278, List.all_append, Bool.and_self,
      w150D5Samples0278Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0278_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0278) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0278.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0278, List.all_append, Bool.and_self,
      w150D5Samples0278Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0279Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5384, 5412, 5420, 5858, 6726], 8⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999978, 0⟩, ⟨0, 87999970⟩, ⟨50498714, 0⟩⟩⟩,
  ⟨⟨![3364, 3382, 3388, 3392, 4474], 5⟩, ⟨⟨265538428, 0⟩, ⟨248000000, 0⟩, ⟨232615362, 0⟩, ⟨0, 223999970⟩, ⟨39883330, 0⟩⟩⟩,
  ⟨⟨![3364, 3382, 3384, 3388, 4482], 5⟩, ⟨⟨391384582, 0⟩, ⟨372000000, 0⟩, ⟨363230746, 0⟩, ⟨0, 359999970⟩, ⟨29267946, 0⟩⟩⟩]

theorem w150D5Samples0279Chunk01_first : w150D5Samples0279Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0279Chunk01_second : w150D5Samples0279Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0279Chunk01_third : w150D5Samples0279Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0279Chunk01_fourth : w150D5Samples0279Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0279Chunk01_fifth : w150D5Samples0279Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0279Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3364, 3382, 3386, 3932, 3936], 5⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999976, 0⟩, ⟨0, 71999978⟩, ⟨40742728, 0⟩⟩⟩,
  ⟨⟨![8211, 8376, 8651, 8761, 9201], 12⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615404⟩, ⟨40000040, 0⟩, ⟨44230780, 0⟩⟩⟩,
  ⟨⟨![5463, 5573, 5628, 5738, 6398], 8⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615404⟩, ⟨56000036, 0⟩, ⟨42461544, 0⟩⟩⟩]

theorem w150D5Samples0279Chunk02_first : w150D5Samples0279Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0279Chunk02_second : w150D5Samples0279Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0279Chunk02_third : w150D5Samples0279Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0279Chunk02_fourth : w150D5Samples0279Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0279Chunk02_fifth : w150D5Samples0279Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0279 : List (SampleRow 5) :=
  w150D5Samples0279Chunk01 ++ w150D5Samples0279Chunk02

theorem w150D5Samples0279_first {row : SampleRow 5} (h : row ∈ w150D5Samples0279) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0279.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0279, List.all_append, Bool.and_self,
      w150D5Samples0279Chunk01_first, w150D5Samples0279Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0279_second {row : SampleRow 5} (h : row ∈ w150D5Samples0279) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0279.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0279, List.all_append, Bool.and_self,
      w150D5Samples0279Chunk01_second, w150D5Samples0279Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0279_third {row : SampleRow 5} (h : row ∈ w150D5Samples0279) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0279.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0279, List.all_append, Bool.and_self,
      w150D5Samples0279Chunk01_third, w150D5Samples0279Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0279_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0279) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0279.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0279, List.all_append, Bool.and_self,
      w150D5Samples0279Chunk01_fourth, w150D5Samples0279Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0279_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0279) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0279.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0279, List.all_append, Bool.and_self,
      w150D5Samples0279Chunk01_fifth, w150D5Samples0279Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
