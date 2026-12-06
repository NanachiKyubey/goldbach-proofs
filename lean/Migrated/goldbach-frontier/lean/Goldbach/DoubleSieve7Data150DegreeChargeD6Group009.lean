import Goldbach.DoubleSieve7Data150DegreeD6Group009
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page033
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page034
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page035
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page036

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

attribute [local irreducible] packetPrices packetPeaks w150D6Page033 w150D6Page034 w150D6Page035 w150D6Page036

def w150D6ChargeGroup009 : Component → Lanes × Lanes
  | .rough => (⟨3388823236700526340000000, 0⟩, ⟨3388833128909036800000000, 0⟩)
  | .score .first => (⟨0, 31836842157697966473170270⟩, ⟨0, 31836749182995303377352938⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨39289735847608000000, 40648094496536832432000000⟩, ⟨39289762967704000000, 40647975801336119308000000⟩)
  | .residual .second => (⟨40647975801336119308000000, 0⟩, ⟨40648094496536832432000000, 0⟩)
  | .score .third => (⟨11685000643001098850074, 17692409730226396720405992⟩, ⟨11685007254786920075610, 17692358257234074270991604⟩)
  | .residual .third => (⟨17692358257234074270991604, 0⟩, ⟨17692409730226396720405992, 0⟩)
  | .score .fourth => (⟨15444353002885266024269538, 62668206727260096339962⟩, ⟨15444398511944116196120296, 62668160628420018462062⟩)
  | .residual .fourth => (⟨25277825973351079937666688, 0⟩, ⟨25277899210216507579815086, 0⟩)
  | .score .fifth => (⟨18577532177637798865231044, 0⟩, ⟨18577585634574703587299088, 0⟩)
  | .residual .fifth => (⟨6588832605879749300, 0⟩, ⟨6588857579211537900, 0⟩)

theorem w150D6ChargeGroup009_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Group009.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargeGroup009 b := by
  have h1 := w150D6ChargePage033_price hb
  have h2 := w150D6ChargePage034_price hb
  have h3 := w150D6ChargePage035_price hb
  have h4 := w150D6ChargePage036_price hb
  simp only [w150D6Group009, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargeGroup009_peak :
    packetPeaks (w150D6Group009.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Group009, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6ChargePage033_peak, w150D6ChargePage034_peak, w150D6ChargePage035_peak, w150D6ChargePage036_peak]


end Goldbach.DS7.Finite
