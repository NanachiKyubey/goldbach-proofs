import Goldbach.DoubleSieve7Data150DegreeD6Group008
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page029
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page030
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page031
import Goldbach.DoubleSieve7Data150DegreeChargeD6Page032

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

attribute [local irreducible] packetPrices packetPeaks w150D6Page029 w150D6Page030 w150D6Page031 w150D6Page032

def w150D6ChargeGroup008 : Component → Lanes × Lanes
  | .rough => (⟨4050794565574123380000000, 0⟩, ⟨4050799357785502400000000, 0⟩)
  | .score .first => (⟨0, 26715650000072564538573640⟩, ⟨0, 26715619789292619081705150⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 35715478483682921756000000⟩, ⟨0, 35715437846246171332000000⟩)
  | .residual .second => (⟨35715437846246171332000000, 0⟩, ⟨35715478483682921756000000, 0⟩)
  | .score .third => (⟨72363495687179115454200, 13343475885609130178904142⟩, ⟨72363526534709731430860, 13343460542662183823067714⟩)
  | .residual .third => (⟨13343460542662183823067714, 0⟩, ⟨13343475885609130178904142, 0⟩)
  | .score .fourth => (⟨28384267449709659427099672, 138413602482297870472080⟩, ⟨28384303018633392561131490, 138413539906828843929330⟩)
  | .residual .fourth => (⟨8037520828663471990063836, 0⟩, ⟨8037526678269048465793756, 0⟩)
  | .score .fifth => (⟨18867591933325808417055962, 0⟩, ⟨18867613715017098362708364, 0⟩)
  | .residual .fifth => (⟨8533559978801313260, 0⟩, ⟨8533572594320489212, 0⟩)

theorem w150D6ChargeGroup008_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Group008.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargeGroup008 b := by
  have h1 := w150D6ChargePage029_price hb
  have h2 := w150D6ChargePage030_price hb
  have h3 := w150D6ChargePage031_price hb
  have h4 := w150D6ChargePage032_price hb
  simp only [w150D6Group008, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargeGroup008_peak :
    packetPeaks (w150D6Group008.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Group008, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6ChargePage029_peak, w150D6ChargePage030_peak, w150D6ChargePage031_peak, w150D6ChargePage032_peak]


end Goldbach.DS7.Finite
