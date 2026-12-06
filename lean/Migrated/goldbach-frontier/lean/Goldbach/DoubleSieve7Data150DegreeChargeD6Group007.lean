import Goldbach.DoubleSieve7Data150DegreeD6Group007
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page025
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page026
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page027
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page028

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

attribute [local irreducible] packetPrices packetPeaks w150D6Page025 w150D6Page026 w150D6Page027 w150D6Page028

def w150D6ChargeGroup007 : Component → Lanes × Lanes
  | .rough => (⟨30170078800457331880000000, 0⟩, ⟨30170110727575619540000000, 0⟩)
  | .score .first => (⟨0, 253089105588473709883188420⟩, ⟨0, 253088830156460210272509324⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 352319946326594470080000000⟩, ⟨0, 352319566936401505440000000⟩)
  | .residual .second => (⟨352319566936401505440000000, 0⟩, ⟨352319946326594470080000000, 0⟩)
  | .score .third => (⟨0, 142967371453428776475742844⟩, ⟨0, 142967218746946403961280804⟩)
  | .residual .third => (⟨142967218746946403961280804, 0⟩, ⟨142967371453428776475742844, 0⟩)
  | .score .fourth => (⟨190159486745917086453880952, 0⟩, ⟨190159664986560648990094534, 0⟩)
  | .residual .fourth => (⟨162160080190484418986119048, 0⟩, ⟨162160281340033821089905466, 0⟩)
  | .score .fifth => (⟨146921203481486634660834430, 0⟩, ⟨146921361022775074596397796, 0⟩)
  | .residual .fifth => (⟨12344857578781473168, 0⟩, ⟨12344861868335670960, 0⟩)

theorem w150D6ChargeGroup007_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Group007.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargeGroup007 b := by
  have h1 := w150D6ChargePage025_price hb
  have h2 := w150D6ChargePage026_price hb
  have h3 := w150D6ChargePage027_price hb
  have h4 := w150D6ChargePage028_price hb
  simp only [w150D6Group007, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargeGroup007_peak :
    packetPeaks (w150D6Group007.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Group007, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6ChargePage025_peak, w150D6ChargePage026_peak, w150D6ChargePage027_peak, w150D6ChargePage028_peak]


end Goldbach.DS7.Finite
