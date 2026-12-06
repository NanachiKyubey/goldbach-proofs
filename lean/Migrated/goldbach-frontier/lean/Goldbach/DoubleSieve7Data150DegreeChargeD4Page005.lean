import Goldbach.DoubleSieve7Data150DegreeD4Page005
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD4Part0019

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Charge0065 : Component → Lanes × Lanes
  | .rough => (⟨371828867884227052700000000, 0⟩, ⟨371829063583126501440000000, 0⟩)
  | .score .first => (⟨178551413778325894291379986, 0⟩, ⟨178551493760329974358247230, 0⟩)
  | .residual .first => (⟨178551413778325894291379986, 0⟩, ⟨178551493760329974358247230, 0⟩)
  | .score .second => (⟨261061469448021357904000000, 0⟩, ⟨261061596622809017904000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨178551446411009575294049724, 0⟩, ⟨178551526393029552209374468, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0065_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0065 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0065_first hr
  · exact w150D4Samples0065_second hr
  · exact w150D4Samples0065_third hr
  · exact w150D4Samples0065_fourth hr
  · exact w150D4Samples0065_fifth hr

theorem w150D4Charge0065_checked :
    blockCheck w150D4Packet0065 w150D4Samples0065 MeshSide.shared 20000000 w150D4Charge0065 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0065_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0065 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0065 b :=
  blockPrices_sound w150D4Charge0065_checked w150D4Charge0065_columns hb

theorem w150D4Charge0065_peak :
    packetPeaks w150D4Packet0065 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0065_checked w150D4Charge0065_columns (by decide)

def w150D4ChargePage005 : Component → Lanes × Lanes
  | .rough => (⟨371828867884227052700000000, 0⟩, ⟨371829063583126501440000000, 0⟩)
  | .score .first => (⟨178551413778325894291379986, 0⟩, ⟨178551493760329974358247230, 0⟩)
  | .residual .first => (⟨178551413778325894291379986, 0⟩, ⟨178551493760329974358247230, 0⟩)
  | .score .second => (⟨261061469448021357904000000, 0⟩, ⟨261061596622809017904000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨178551446411009575294049724, 0⟩, ⟨178551526393029552209374468, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D4ChargePage005_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D4Page005.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4ChargePage005 b := by
  have h1 := w150D4Charge0065_price hb
  simp only [w150D4Page005, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D4ChargePage005_peak :
    packetPeaks (w150D4Page005.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D4Page005, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D4Charge0065_peak]


end Goldbach.DS7.Finite
