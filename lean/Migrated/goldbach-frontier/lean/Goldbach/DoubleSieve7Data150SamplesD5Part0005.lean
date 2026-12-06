import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0014Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5748, 7476, 7752, 7992, 14232], 12⟩, ⟨⟨5384586, 0⟩, ⟨0, 0⟩, ⟨5384584, 0⟩, ⟨14666688, 0⟩, ⟨28018998, 0⟩⟩⟩,
  ⟨⟨![4972, 5500, 5764, 5976, 10188], 9⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨0, 307722⟩, ⟨22, 0⟩, ⟨11196138, 0⟩⟩⟩]

theorem w150D5Samples0014Chunk01_first : w150D5Samples0014Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0014Chunk01_second : w150D5Samples0014Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0014Chunk01_third : w150D5Samples0014Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0014Chunk01_fourth : w150D5Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0014Chunk01_fifth : w150D5Samples0014Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0014 : List (SampleRow 5) :=
  w150D5Samples0014Chunk01

theorem w150D5Samples0014_first {row : SampleRow 5} (h : row ∈ w150D5Samples0014) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0014.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0014, List.all_append, Bool.and_self,
      w150D5Samples0014Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0014_second {row : SampleRow 5} (h : row ∈ w150D5Samples0014) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0014.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0014, List.all_append, Bool.and_self,
      w150D5Samples0014Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0014_third {row : SampleRow 5} (h : row ∈ w150D5Samples0014) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0014.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0014, List.all_append, Bool.and_self,
      w150D5Samples0014Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0014_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0014) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0014.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0014, List.all_append, Bool.and_self,
      w150D5Samples0014Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0014_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0014) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0014.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0014, List.all_append, Bool.and_self,
      w150D5Samples0014Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0015Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7690, 8374, 8716, 9336, 16284], 14⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨0, 1538492⟩, ⟨2666688, 0⟩, ⟨17811522, 0⟩⟩⟩]

theorem w150D5Samples0015Chunk01_first : w150D5Samples0015Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0015Chunk01_second : w150D5Samples0015Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0015Chunk01_third : w150D5Samples0015Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0015Chunk01_fourth : w150D5Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0015Chunk01_fifth : w150D5Samples0015Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0015 : List (SampleRow 5) :=
  w150D5Samples0015Chunk01

theorem w150D5Samples0015_first {row : SampleRow 5} (h : row ∈ w150D5Samples0015) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0015.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0015, List.all_append, Bool.and_self,
      w150D5Samples0015Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0015_second {row : SampleRow 5} (h : row ∈ w150D5Samples0015) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0015.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0015, List.all_append, Bool.and_self,
      w150D5Samples0015Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0015_third {row : SampleRow 5} (h : row ∈ w150D5Samples0015) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0015.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0015, List.all_append, Bool.and_self,
      w150D5Samples0015Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0015_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0015) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0015.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0015, List.all_append, Bool.and_self,
      w150D5Samples0015Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0015_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0015) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0015.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0015, List.all_append, Bool.and_self,
      w150D5Samples0015Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0016Chunk01 : List (SampleRow 5) := [
  ⟨⟨![8496, 9504, 10152, 10656, 18792], 16⟩, ⟨⟨0, 1230798⟩, ⟨0, 0⟩, ⟨615354, 0⟩, ⟨2666688, 0⟩, ⟨24010452, 0⟩⟩⟩]

theorem w150D5Samples0016Chunk01_first : w150D5Samples0016Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0016Chunk01_second : w150D5Samples0016Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0016Chunk01_third : w150D5Samples0016Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0016Chunk01_fourth : w150D5Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0016Chunk01_fifth : w150D5Samples0016Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0016 : List (SampleRow 5) :=
  w150D5Samples0016Chunk01

theorem w150D5Samples0016_first {row : SampleRow 5} (h : row ∈ w150D5Samples0016) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0016.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0016, List.all_append, Bool.and_self,
      w150D5Samples0016Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0016_second {row : SampleRow 5} (h : row ∈ w150D5Samples0016) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0016.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0016, List.all_append, Bool.and_self,
      w150D5Samples0016Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0016_third {row : SampleRow 5} (h : row ∈ w150D5Samples0016) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0016.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0016, List.all_append, Bool.and_self,
      w150D5Samples0016Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0016_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0016) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0016.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0016, List.all_append, Bool.and_self,
      w150D5Samples0016Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0016_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0016) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0016.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0016, List.all_append, Bool.and_self,
      w150D5Samples0016Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0017Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5904, 7560, 7632, 7992, 14112], 12⟩, ⟨⟨2769202, 0⟩, ⟨0, 0⟩, ⟨2769200, 0⟩, ⟨2666688, 0⟩, ⟨30209382, 0⟩⟩⟩,
  ⟨⟨![5742, 6966, 7422, 7992, 15078], 12⟩, ⟨⟨7999970, 0⟩, ⟨0, 0⟩, ⟨7999968, 0⟩, ⟨18666688, 0⟩, ⟨25828614, 0⟩⟩⟩]

theorem w150D5Samples0017Chunk01_first : w150D5Samples0017Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0017Chunk01_second : w150D5Samples0017Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0017Chunk01_third : w150D5Samples0017Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0017Chunk01_fourth : w150D5Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0017Chunk01_fifth : w150D5Samples0017Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0017 : List (SampleRow 5) :=
  w150D5Samples0017Chunk01

theorem w150D5Samples0017_first {row : SampleRow 5} (h : row ∈ w150D5Samples0017) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0017.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0017, List.all_append, Bool.and_self,
      w150D5Samples0017Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0017_second {row : SampleRow 5} (h : row ∈ w150D5Samples0017) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0017.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0017, List.all_append, Bool.and_self,
      w150D5Samples0017Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0017_third {row : SampleRow 5} (h : row ∈ w150D5Samples0017) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0017.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0017, List.all_append, Bool.and_self,
      w150D5Samples0017Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0017_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0017) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0017.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0017, List.all_append, Bool.and_self,
      w150D5Samples0017Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0017_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0017) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0017.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0017, List.all_append, Bool.and_self,
      w150D5Samples0017Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0018Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4044, 4224, 4584, 5328, 10620], 8⟩, ⟨⟨14615354, 0⟩, ⟨0, 0⟩, ⟨12769198, 0⟩, ⟨30666688, 0⟩, ⟨29837160, 0⟩⟩⟩,
  ⟨⟨![7734, 8448, 9564, 10656, 21198], 16⟩, ⟨⟨11999970, 0⟩, ⟨0, 0⟩, ⟨10153814, 0⟩, ⟨18666688, 0⟩, ⟨32027544, 0⟩⟩⟩]

theorem w150D5Samples0018Chunk01_first : w150D5Samples0018Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0018Chunk01_second : w150D5Samples0018Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0018Chunk01_third : w150D5Samples0018Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0018Chunk01_fourth : w150D5Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0018Chunk01_fifth : w150D5Samples0018Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0018 : List (SampleRow 5) :=
  w150D5Samples0018Chunk01

theorem w150D5Samples0018_first {row : SampleRow 5} (h : row ∈ w150D5Samples0018) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0018.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0018, List.all_append, Bool.and_self,
      w150D5Samples0018Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0018_second {row : SampleRow 5} (h : row ∈ w150D5Samples0018) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0018.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0018, List.all_append, Bool.and_self,
      w150D5Samples0018Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0018_third {row : SampleRow 5} (h : row ∈ w150D5Samples0018) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0018.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0018, List.all_append, Bool.and_self,
      w150D5Samples0018Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0018_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0018) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0018.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0018, List.all_append, Bool.and_self,
      w150D5Samples0018Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0018_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0018) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0018.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0018, List.all_append, Bool.and_self,
      w150D5Samples0018Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0019Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6234, 6654, 7584, 7992, 14736], 12⟩, ⟨⟨1384586, 0⟩, ⟨0, 0⟩, ⟨3230738, 0⟩, ⟨6666688, 0⟩, ⟨21820068, 0⟩⟩⟩]

theorem w150D5Samples0019Chunk01_first : w150D5Samples0019Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0019Chunk01_second : w150D5Samples0019Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0019Chunk01_third : w150D5Samples0019Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0019Chunk01_fourth : w150D5Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0019Chunk01_fifth : w150D5Samples0019Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0019 : List (SampleRow 5) :=
  w150D5Samples0019Chunk01

theorem w150D5Samples0019_first {row : SampleRow 5} (h : row ∈ w150D5Samples0019) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0019.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0019, List.all_append, Bool.and_self,
      w150D5Samples0019Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0019_second {row : SampleRow 5} (h : row ∈ w150D5Samples0019) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0019.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0019, List.all_append, Bool.and_self,
      w150D5Samples0019Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0019_third {row : SampleRow 5} (h : row ∈ w150D5Samples0019) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0019.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0019, List.all_append, Bool.and_self,
      w150D5Samples0019Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0019_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0019) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0019.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0019, List.all_append, Bool.and_self,
      w150D5Samples0019Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0019_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0019) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0019.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0019, List.all_append, Bool.and_self,
      w150D5Samples0019Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0020Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7962, 9018, 10038, 10656, 19926], 16⟩, ⟨⟨5384586, 0⟩, ⟨0, 0⟩, ⟨5384584, 0⟩, ⟨6666688, 0⟩, ⟨28018998, 0⟩⟩⟩]

theorem w150D5Samples0020Chunk01_first : w150D5Samples0020Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0020Chunk01_second : w150D5Samples0020Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0020Chunk01_third : w150D5Samples0020Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0020Chunk01_fourth : w150D5Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0020Chunk01_fifth : w150D5Samples0020Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0020 : List (SampleRow 5) :=
  w150D5Samples0020Chunk01

theorem w150D5Samples0020_first {row : SampleRow 5} (h : row ∈ w150D5Samples0020) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0020.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0020, List.all_append, Bool.and_self,
      w150D5Samples0020Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0020_second {row : SampleRow 5} (h : row ∈ w150D5Samples0020) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0020.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0020, List.all_append, Bool.and_self,
      w150D5Samples0020Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0020_third {row : SampleRow 5} (h : row ∈ w150D5Samples0020) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0020.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0020, List.all_append, Bool.and_self,
      w150D5Samples0020Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0020_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0020) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0020.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0020, List.all_append, Bool.and_self,
      w150D5Samples0020Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0020_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0020) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0020.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0020, List.all_append, Bool.and_self,
      w150D5Samples0020Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0021Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7962, 8058, 9978, 10656, 20946], 16⟩, ⟨⟨9384586, 0⟩, ⟨0, 0⟩, ⟨7538430, 0⟩, ⟨6666688, 0⟩, ⟨34217928, 0⟩⟩⟩,
  ⟨⟨![4492, 4624, 4690, 5328, 9666], 8⟩, ⟨⟨0, 5230798⟩, ⟨0, 0⟩, ⟨0, 1538492⟩, ⟨0, 5333312⟩, ⟨17811522, 0⟩⟩⟩]

theorem w150D5Samples0021Chunk01_first : w150D5Samples0021Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0021Chunk01_second : w150D5Samples0021Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0021Chunk01_third : w150D5Samples0021Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0021Chunk01_fourth : w150D5Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0021Chunk01_fifth : w150D5Samples0021Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0021 : List (SampleRow 5) :=
  w150D5Samples0021Chunk01

theorem w150D5Samples0021_first {row : SampleRow 5} (h : row ∈ w150D5Samples0021) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0021.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0021, List.all_append, Bool.and_self,
      w150D5Samples0021Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0021_second {row : SampleRow 5} (h : row ∈ w150D5Samples0021) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0021.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0021, List.all_append, Bool.and_self,
      w150D5Samples0021Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0021_third {row : SampleRow 5} (h : row ∈ w150D5Samples0021) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0021.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0021, List.all_append, Bool.and_self,
      w150D5Samples0021Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0021_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0021) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0021.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0021, List.all_append, Bool.and_self,
      w150D5Samples0021Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0021_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0021) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0021.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0021, List.all_append, Bool.and_self,
      w150D5Samples0021Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0022Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6600, 6900, 7158, 7992, 14550], 12⟩, ⟨⟨0, 1230798⟩, ⟨0, 0⟩, ⟨615354, 0⟩, ⟨0, 5333312⟩, ⟨24010452, 0⟩⟩⟩,
  ⟨⟨![6444, 7020, 7092, 7992, 14652], 12⟩, ⟨⟨2769202, 0⟩, ⟨0, 0⟩, ⟨2769200, 0⟩, ⟨0, 5333312⟩, ⟨30209382, 0⟩⟩⟩]

theorem w150D5Samples0022Chunk01_first : w150D5Samples0022Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0022Chunk01_second : w150D5Samples0022Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0022Chunk01_third : w150D5Samples0022Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0022Chunk01_fourth : w150D5Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0022Chunk01_fifth : w150D5Samples0022Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0022 : List (SampleRow 5) :=
  w150D5Samples0022Chunk01

theorem w150D5Samples0022_first {row : SampleRow 5} (h : row ∈ w150D5Samples0022) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0022.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0022, List.all_append, Bool.and_self,
      w150D5Samples0022Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0022_second {row : SampleRow 5} (h : row ∈ w150D5Samples0022) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0022.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0022, List.all_append, Bool.and_self,
      w150D5Samples0022Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0022_third {row : SampleRow 5} (h : row ∈ w150D5Samples0022) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0022.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0022, List.all_append, Bool.and_self,
      w150D5Samples0022Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0022_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0022) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0022.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0022, List.all_append, Bool.and_self,
      w150D5Samples0022Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0022_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0022) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0022.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0022, List.all_append, Bool.and_self,
      w150D5Samples0022Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
