import Goldbach.DoubleSieve7Data150DegreeD6Group005
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page017
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page018
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page019
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page020

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

attribute [local irreducible] packetPrices packetPeaks w150D6Page017 w150D6Page018 w150D6Page019 w150D6Page020

def w150D6ChargeGroup005 : Component → Lanes × Lanes
  | .rough => (⟨4243844150509461800000000, 0⟩, ⟨4243846195445096280000000, 0⟩)
  | .score .first => (⟨0, 33757957219375678862030198⟩, ⟨0, 33757940772210089342521500⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 47451041182713530352000000⟩, ⟨0, 47451018317808673536000000⟩)
  | .residual .second => (⟨47451018317808673536000000, 0⟩, ⟨47451041182713530352000000, 0⟩)
  | .score .third => (⟨0, 16812322537216345052387778⟩, ⟨0, 16812314501288013133742266⟩)
  | .residual .third => (⟨16812314501288013133742266, 0⟩, ⟨16812322537216345052387778, 0⟩)
  | .score .fourth => (⟨26421286365269982791554938, 0⟩, ⟨26421298148086779381502558, 0⟩)
  | .residual .fourth => (⟨21029734479448405420530480, 0⟩, ⟨21029745561537708170256456, 0⟩)
  | .score .fifth => (⟨19172101144336752128110426, 0⟩, ⟨19172110321210682801536836, 0⟩)
  | .residual .fifth => (⟨1248022951573327160, 0⟩, ⟨1248023486155387942, 0⟩)

theorem w150D6ChargeGroup005_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Group005.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargeGroup005 b := by
  have h1 := w150D6ChargePage017_price hb
  have h2 := w150D6ChargePage018_price hb
  have h3 := w150D6ChargePage019_price hb
  have h4 := w150D6ChargePage020_price hb
  simp only [w150D6Group005, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargeGroup005_peak :
    packetPeaks (w150D6Group005.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Group005, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6ChargePage017_peak, w150D6ChargePage018_peak, w150D6ChargePage019_peak, w150D6ChargePage020_peak]


end Goldbach.DS7.Finite
