import Goldbach.DoubleSieve7Data150DegreeD6Group004
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page013
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page014
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page015
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page016

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

attribute [local irreducible] packetPrices packetPeaks w150D6Page013 w150D6Page014 w150D6Page015 w150D6Page016

def w150D6ChargeGroup004 : Component → Lanes × Lanes
  | .rough => (⟨7707310183312152320000000, 0⟩, ⟨7707314025698838400000000, 0⟩)
  | .score .first => (⟨512017235532323199365174, 48224288225434607513458944⟩, ⟨512017390530214274452398, 48224259733933273674696402⟩)
  | .residual .first => (⟨512017235532323199365174, 0⟩, ⟨512017390530214274452398, 0⟩)
  | .score .second => (⟨1630389674523591216000000, 68806017634617103776000000⟩, ⟨1630390167355926096000000, 68805978211510973904000000⟩)
  | .residual .second => (⟨68805978211510973904000000, 0⟩, ⟨68806017634617103776000000, 0⟩)
  | .score .third => (⟨2085170657965012698452148, 23075225695373067855004796⟩, ⟨2085171263635587398810102, 23075211476317300595243134⟩)
  | .residual .third => (⟨23075211476317300595243134, 0⟩, ⟨23075225695373067855004796, 0⟩)
  | .score .fourth => (⟨52189463809343087238802762, 0⟩, ⟨52189485899917791081989804, 0⟩)
  | .residual .fourth => (⟨38176467148753095260045434, 0⟩, ⟨38176490646448946614567542, 0⟩)
  | .score .fifth => (⟨31653987535256275889763182, 0⟩, ⟨31654004605696147604536022, 0⟩)
  | .residual .fifth => (⟨340363253142436136, 0⟩, ⟨340363505488340648, 0⟩)

theorem w150D6ChargeGroup004_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Group004.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargeGroup004 b := by
  have h1 := w150D6ChargePage013_price hb
  have h2 := w150D6ChargePage014_price hb
  have h3 := w150D6ChargePage015_price hb
  have h4 := w150D6ChargePage016_price hb
  simp only [w150D6Group004, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargeGroup004_peak :
    packetPeaks (w150D6Group004.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Group004, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6ChargePage013_peak, w150D6ChargePage014_peak, w150D6ChargePage015_peak, w150D6ChargePage016_peak]


end Goldbach.DS7.Finite
