import Goldbach.DoubleSieve7Data150ScoreIndex

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Samples0220Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9440, 10656, 10784, 13080, 13640], 16⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076962⟩, ⟨48000002, 0⟩, ⟨28307680, 0⟩⟩⟩]

theorem w150D5Samples0220Chunk01_first : w150D5Samples0220Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0220Chunk01_second : w150D5Samples0220Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0220Chunk01_third : w150D5Samples0220Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0220Chunk01_fourth : w150D5Samples0220Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0220Chunk01_fifth : w150D5Samples0220Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0220 : List (SampleRow 5) :=
  w150D5Samples0220Chunk01

theorem w150D5Samples0220_first {row : SampleRow 5} (h : row ∈ w150D5Samples0220) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0220.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0220, List.all_append, Bool.and_self,
      w150D5Samples0220Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0220_second {row : SampleRow 5} (h : row ∈ w150D5Samples0220) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0220.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0220, List.all_append, Bool.and_self,
      w150D5Samples0220Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0220_third {row : SampleRow 5} (h : row ∈ w150D5Samples0220) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0220.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0220, List.all_append, Bool.and_self,
      w150D5Samples0220Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0220_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0220) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0220.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0220, List.all_append, Bool.and_self,
      w150D5Samples0220Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0220_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0220) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0220.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0220, List.all_append, Bool.and_self,
      w150D5Samples0220Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0221Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6228, 7992, 8096, 10100, 10784], 12⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538500⟩, ⟨40000002, 0⟩, ⟨18180114, 0⟩⟩⟩,
  ⟨⟨![4156, 5996, 6076, 8082, 8090], 9⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 38⟩, ⟨32000002, 0⟩, ⟨8052548, 0⟩⟩⟩]

theorem w150D5Samples0221Chunk01_first : w150D5Samples0221Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0221Chunk01_second : w150D5Samples0221Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0221Chunk01_third : w150D5Samples0221Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0221Chunk01_fourth : w150D5Samples0221Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0221Chunk01_fifth : w150D5Samples0221Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0221 : List (SampleRow 5) :=
  w150D5Samples0221Chunk01

theorem w150D5Samples0221_first {row : SampleRow 5} (h : row ∈ w150D5Samples0221) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0221.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0221, List.all_append, Bool.and_self,
      w150D5Samples0221Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0221_second {row : SampleRow 5} (h : row ∈ w150D5Samples0221) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0221.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0221, List.all_append, Bool.and_self,
      w150D5Samples0221Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0221_third {row : SampleRow 5} (h : row ∈ w150D5Samples0221) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0221.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0221, List.all_append, Bool.and_self,
      w150D5Samples0221Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0221_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0221) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0221.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0221, List.all_append, Bool.and_self,
      w150D5Samples0221Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0221_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0221) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0221.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0221, List.all_append, Bool.and_self,
      w150D5Samples0221Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0222Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7132, 9296, 9440, 11876, 12656], 14⟩, ⟨⟨4615360, 0⟩, ⟨0, 0⟩, ⟨0, 9538494⟩, ⟨16000002, 0⟩, ⟨21867294, 0⟩⟩⟩,
  ⟨⟨![3688, 5300, 5392, 7164, 7256], 8⟩, ⟨⟨8615360, 0⟩, ⟨0, 0⟩, ⟨0, 12000032⟩, ⟨152000002, 0⟩, ⟨188038448, 0⟩⟩⟩,
  ⟨⟨![3688, 5320, 5400, 7184, 7208], 8⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨16000002, 0⟩, ⟨11739728, 0⟩⟩⟩]

theorem w150D5Samples0222Chunk01_first : w150D5Samples0222Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0222Chunk01_second : w150D5Samples0222Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0222Chunk01_third : w150D5Samples0222Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0222Chunk01_fourth : w150D5Samples0222Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0222Chunk01_fifth : w150D5Samples0222Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0222 : List (SampleRow 5) :=
  w150D5Samples0222Chunk01

theorem w150D5Samples0222_first {row : SampleRow 5} (h : row ∈ w150D5Samples0222) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0222.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0222, List.all_append, Bool.and_self,
      w150D5Samples0222Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0222_second {row : SampleRow 5} (h : row ∈ w150D5Samples0222) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0222.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0222, List.all_append, Bool.and_self,
      w150D5Samples0222Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0222_third {row : SampleRow 5} (h : row ∈ w150D5Samples0222) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0222.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0222, List.all_append, Bool.and_self,
      w150D5Samples0222Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0222_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0222) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0222.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0222, List.all_append, Bool.and_self,
      w150D5Samples0222Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0222_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0222) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0222.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0222, List.all_append, Bool.and_self,
      w150D5Samples0222Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0223Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4132, 5968, 6072, 8088, 8140], 9⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 2461570⟩, ⟨152000002, 0⟩, ⟨177910882, 0⟩⟩⟩,
  ⟨⟨![7052, 9352, 9440, 11844, 12712], 14⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨8000002, 0⟩, ⟨8801908, 0⟩⟩⟩]

theorem w150D5Samples0223Chunk01_first : w150D5Samples0223Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0223Chunk01_second : w150D5Samples0223Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0223Chunk01_third : w150D5Samples0223Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0223Chunk01_fourth : w150D5Samples0223Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0223Chunk01_fifth : w150D5Samples0223Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0223 : List (SampleRow 5) :=
  w150D5Samples0223Chunk01

theorem w150D5Samples0223_first {row : SampleRow 5} (h : row ∈ w150D5Samples0223) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0223.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0223, List.all_append, Bool.and_self,
      w150D5Samples0223Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0223_second {row : SampleRow 5} (h : row ∈ w150D5Samples0223) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0223.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0223, List.all_append, Bool.and_self,
      w150D5Samples0223Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0223_third {row : SampleRow 5} (h : row ∈ w150D5Samples0223) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0223.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0223, List.all_append, Bool.and_self,
      w150D5Samples0223Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0223_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0223) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0223.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0223, List.all_append, Bool.and_self,
      w150D5Samples0223Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0223_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0223) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0223.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0223, List.all_append, Bool.and_self,
      w150D5Samples0223Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0224Chunk01 : List (SampleRow 5) := [
  ⟨⟨![3668, 5320, 5392, 7144, 7276], 8⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 2461570⟩, ⟨144000002, 0⟩, ⟨174973062, 0⟩⟩⟩,
  ⟨⟨![6848, 9328, 9440, 11510, 13274], 14⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 32⟩, ⟨8000002, 0⟩, ⟨8801908, 0⟩⟩⟩]

theorem w150D5Samples0224Chunk01_first : w150D5Samples0224Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0224Chunk01_second : w150D5Samples0224Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0224Chunk01_third : w150D5Samples0224Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0224Chunk01_fourth : w150D5Samples0224Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0224Chunk01_fifth : w150D5Samples0224Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0224 : List (SampleRow 5) :=
  w150D5Samples0224Chunk01

theorem w150D5Samples0224_first {row : SampleRow 5} (h : row ∈ w150D5Samples0224) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0224.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0224, List.all_append, Bool.and_self,
      w150D5Samples0224Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0224_second {row : SampleRow 5} (h : row ∈ w150D5Samples0224) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0224.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0224, List.all_append, Bool.and_self,
      w150D5Samples0224Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0224_third {row : SampleRow 5} (h : row ∈ w150D5Samples0224) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0224.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0224, List.all_append, Bool.and_self,
      w150D5Samples0224Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0224_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0224) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0224.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0224, List.all_append, Bool.and_self,
      w150D5Samples0224Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0224_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0224) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0224.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0224, List.all_append, Bool.and_self,
      w150D5Samples0224Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

def w150D5Samples0225Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5512, 7960, 8088, 10084, 11556], 12⟩, ⟨⟨3999976, 0⟩, ⟨0, 0⟩, ⟨0, 2461570⟩, ⟨144000002, 0⟩, ⟨174973062, 0⟩⟩⟩,
  ⟨⟨![3668, 5300, 5392, 6308, 8132], 8⟩, ⟨⟨6307668, 0⟩, ⟨0, 0⟩, ⟨0, 153878⟩, ⟨144000002, 0⟩, ⟨174973062, 0⟩⟩⟩,
  ⟨⟨![3668, 5300, 5392, 7210, 7230], 8⟩, ⟨⟨6307676, 0⟩, ⟨0, 0⟩, ⟨0, 153872⟩, ⟨136000002, 0⟩, ⟨181598062, 0⟩⟩⟩]

theorem w150D5Samples0225Chunk01_first : w150D5Samples0225Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

theorem w150D5Samples0225Chunk01_second : w150D5Samples0225Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

theorem w150D5Samples0225Chunk01_third : w150D5Samples0225Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

theorem w150D5Samples0225Chunk01_fourth : w150D5Samples0225Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

theorem w150D5Samples0225Chunk01_fifth : w150D5Samples0225Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

def w150D5Samples0225 : List (SampleRow 5) :=
  w150D5Samples0225Chunk01

theorem w150D5Samples0225_first {row : SampleRow 5} (h : row ∈ w150D5Samples0225) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0225.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0225, List.all_append, Bool.and_self,
      w150D5Samples0225Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0225_second {row : SampleRow 5} (h : row ∈ w150D5Samples0225) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0225.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0225, List.all_append, Bool.and_self,
      w150D5Samples0225Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0225_third {row : SampleRow 5} (h : row ∈ w150D5Samples0225) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0225.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0225, List.all_append, Bool.and_self,
      w150D5Samples0225Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0225_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0225) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0225.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0225, List.all_append, Bool.and_self,
      w150D5Samples0225Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

theorem w150D5Samples0225_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0225) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0225.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0225, List.all_append, Bool.and_self,
      w150D5Samples0225Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)


end Goldbach.DS7.Finite
