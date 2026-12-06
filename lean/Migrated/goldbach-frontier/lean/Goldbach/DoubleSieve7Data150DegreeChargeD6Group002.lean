import Goldbach.DoubleSieve7Data150DegreeD6Group002
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page005
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page006
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page007
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page008

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

attribute [local irreducible] packetPrices packetPeaks w150D6Page005 w150D6Page006 w150D6Page007 w150D6Page008

def w150D6ChargeGroup002 : Component → Lanes × Lanes
  | .rough => (⟨19693892058083148240000000, 0⟩, ⟨19693900149471424500000000, 0⟩)
  | .score .first => (⟨0, 157355794282290201541576306⟩, ⟨0, 157355729173120875275483428⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 236326801793657094000000000⟩, ⟨0, 236326704696997778880000000⟩)
  | .residual .second => (⟨236326704696997778880000000, 0⟩, ⟨236326801793657094000000000, 0⟩)
  | .score .third => (⟨0, 68426516300378056833526548⟩, ⟨0, 68426488090201781219170108⟩)
  | .residual .third => (⟨68426488090201781219170108, 0⟩, ⟨68426516300378056833526548, 0⟩)
  | .score .fourth => (⟨103156459276772873196263066, 0⟩, ⟨103156499935993354167116710, 0⟩)
  | .residual .fourth => (⟨133170245420224905683736934, 0⟩, ⟨133170301857663739832883290, 0⟩)
  | .score .fifth => (⟨76690029720077243685664460, 0⟩, ⟨76690061221914341468499966, 0⟩)
  | .residual .fifth => (⟨931871354292822560, 0⟩, ⟨931871807052337920, 0⟩)

theorem w150D6ChargeGroup002_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Group002.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargeGroup002 b := by
  have h1 := w150D6ChargePage005_price hb
  have h2 := w150D6ChargePage006_price hb
  have h3 := w150D6ChargePage007_price hb
  have h4 := w150D6ChargePage008_price hb
  simp only [w150D6Group002, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargeGroup002_peak :
    packetPeaks (w150D6Group002.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Group002, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6ChargePage005_peak, w150D6ChargePage006_peak, w150D6ChargePage007_peak, w150D6ChargePage008_peak]


end Goldbach.DS7.Finite
