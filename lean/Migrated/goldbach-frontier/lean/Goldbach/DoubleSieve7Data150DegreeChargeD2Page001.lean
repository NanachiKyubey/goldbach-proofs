import Goldbach.DoubleSieve7Data150DegreeD2Page001
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD2Part0001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D2Charge0001 : Component → Lanes × Lanes
  | .rough => (⟨386151539558664629139700000000, 0⟩, ⟨386151797641613028356640000000, 0⟩)
  | .score .first => (⟨150271430311322929369945254342, 0⟩, ⟨150271458360087863672603240148, 0⟩)
  | .residual .first => (⟨150271430311322929369945254342, 0⟩, ⟨150271458360087863672603240148, 0⟩)
  | .score .second => (⟨154230664767979243624344000000, 0⟩, ⟨154230688225477934694392000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨150271411207137163703792705486, 0⟩, ⟨150271439255896972911695096634, 0⟩)
  | .residual .third => (⟨19104185765666152548856, 0⟩, ⟨19104190890760908143514, 0⟩)
  | .score .fourth => (⟨29976124461598325170680000000, 0⟩, ⟨29976137314980861543880000000, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨19104185765666152548856, 0⟩, ⟨19104190890760908143514, 0⟩)

private theorem w150D2Charge0001_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D2Samples0001 := by
  intro row hr i hi
  cases i
  · exact w150D2Samples0001_first hr
  · exact w150D2Samples0001_second hr
  · exact w150D2Samples0001_third hr
  · exact w150D2Samples0001_fourth hr
  · exact w150D2Samples0001_fifth hr

theorem w150D2Charge0001_checked :
    blockCheck w150D2Packet0001 w150D2Samples0001 MeshSide.shared 20000000 w150D2Charge0001 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D2Charge0001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D2Packet0001 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D2Charge0001 b :=
  blockPrices_sound w150D2Charge0001_checked w150D2Charge0001_columns hb

theorem w150D2Charge0001_peak :
    packetPeaks w150D2Packet0001 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D2Charge0001_checked w150D2Charge0001_columns (by decide)

def w150D2ChargePage001 : Component → Lanes × Lanes
  | .rough => (⟨386151539558664629139700000000, 0⟩, ⟨386151797641613028356640000000, 0⟩)
  | .score .first => (⟨150271430311322929369945254342, 0⟩, ⟨150271458360087863672603240148, 0⟩)
  | .residual .first => (⟨150271430311322929369945254342, 0⟩, ⟨150271458360087863672603240148, 0⟩)
  | .score .second => (⟨154230664767979243624344000000, 0⟩, ⟨154230688225477934694392000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨150271411207137163703792705486, 0⟩, ⟨150271439255896972911695096634, 0⟩)
  | .residual .third => (⟨19104185765666152548856, 0⟩, ⟨19104190890760908143514, 0⟩)
  | .score .fourth => (⟨29976124461598325170680000000, 0⟩, ⟨29976137314980861543880000000, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨19104185765666152548856, 0⟩, ⟨19104190890760908143514, 0⟩)

theorem w150D2ChargePage001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D2Page001.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D2ChargePage001 b := by
  have h1 := w150D2Charge0001_price hb
  simp only [w150D2Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D2ChargePage001_peak :
    packetPeaks (w150D2Page001.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D2Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D2Charge0001_peak]


end Goldbach.DS7.Finite
