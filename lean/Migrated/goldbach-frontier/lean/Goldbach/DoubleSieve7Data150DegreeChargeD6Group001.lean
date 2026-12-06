import Goldbach.DoubleSieve7Data150DegreeD6Group001
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page001
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page002
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page003
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page004

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

attribute [local irreducible] packetPrices packetPeaks w150D6Page001 w150D6Page002 w150D6Page003 w150D6Page004

def w150D6ChargeGroup001 : Component → Lanes × Lanes
  | .rough => (⟨5553558172980005000000000, 0⟩, ⟨5553560965978455960000000, 0⟩)
  | .score .first => (⟨0, 46924533857534347654089842⟩, ⟨0, 46924510171985631640438568⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 66642731591741471520000000⟩, ⟨0, 66642698075760060000000000⟩)
  | .residual .second => (⟨66642698075760060000000000, 0⟩, ⟨66642731591741471520000000, 0⟩)
  | .score .third => (⟨0, 23365019453060994012245948⟩, ⟨0, 23365007596378230687328324⟩)
  | .residual .third => (⟨23365007596378230687328324, 0⟩, ⟨23365019453060994012245948, 0⟩)
  | .score .fourth => (⟨22260628309018110688591484, 0⟩, ⟨22260639240160575387791280, 0⟩)
  | .residual .fourth => (⟨44382069766741949311408516, 0⟩, ⟨44382092351580896132208720, 0⟩)
  | .score .fifth => (⟨24899117357241944798556970, 0⟩, ⟨24899129924194462138451424, 0⟩)
  | .residual .fifth => (⟨2245888440152348760, 0⟩, ⟨2245889843416662480, 0⟩)

theorem w150D6ChargeGroup001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Group001.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargeGroup001 b := by
  have h1 := w150D6ChargePage001_price hb
  have h2 := w150D6ChargePage002_price hb
  have h3 := w150D6ChargePage003_price hb
  have h4 := w150D6ChargePage004_price hb
  simp only [w150D6Group001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargeGroup001_peak :
    packetPeaks (w150D6Group001.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Group001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6ChargePage001_peak, w150D6ChargePage002_peak, w150D6ChargePage003_peak, w150D6ChargePage004_peak]


end Goldbach.DS7.Finite
