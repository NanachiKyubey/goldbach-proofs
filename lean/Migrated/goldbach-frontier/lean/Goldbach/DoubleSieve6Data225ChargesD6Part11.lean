import Goldbach.DoubleSieve6Data225GeometryD6Part11
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part24
import Goldbach.DoubleSieve6Data225SamplesD6Part25

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk051 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 412535090451116340000000⟩, ⟨0, 412534886686499970000000⟩)
  | .score2 => (⟨0, 550046640589011848491968⟩, ⟨0, 550046368902929138133344⟩)
  | .score3 => (⟨550046515581999960000000, 0⟩, ⟨550046787268155120000000, 0⟩)
  | .score4 => (⟨590790459493498644970388, 0⟩, ⟨590790751304434444035336, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨550046368902929138133344, 0⟩, ⟨550046640589011848491968, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨91674419263666660000000, 0⟩, ⟨91674464544692520000000, 0⟩)

def priceD6Chunk051_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk048 compactSamplesD6Chunk048_checked ⟨1, by decide⟩]

theorem priceD6Chunk051_ledger : (compactLinkedCheck geometryD6Chunk051 priceD6Chunk051_scores priceD6Chunk051 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk051) 146932807680000000000000 1270235982600) = true := by decide +kernel

theorem priceD6Chunk051_checked : compactChargeCheck geometryD6Chunk051 priceD6Chunk051 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk051_ledger).1

theorem priceD6Chunk051_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk051) 146932807680000000000000 1270235982600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk051_ledger).2

def priceD6Chunk052 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 357378381218036340000000⟩, ⟨0, 357378147095405850000000⟩)
  | .score2 => (⟨0, 494152694579893068065912⟩, ⟨0, 494152370854858765606780⟩)
  | .score3 => (⟨595630245159009750000000, 0⟩, ⟨595630635363393900000000, 0⟩)
  | .score4 => (⟨494152291437492744405480, 0⟩, ⟨494152615162475019613392, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨494152370854858765606780, 0⟩, ⟨494152694579893068065912, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨79417366021201300, 0⟩, ⟨79417418048452520, 0⟩)
  | .rough => (⟨79417366021201300000000, 0⟩, ⟨79417418048452520000000, 0⟩)

def priceD6Chunk052_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk049 compactSamplesD6Chunk049_checked ⟨0, by decide⟩]

theorem priceD6Chunk052_ledger : (compactLinkedCheck geometryD6Chunk052 priceD6Chunk052_scores priceD6Chunk052 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk052) 146932807680000000000000 1115372350800) = true := by decide +kernel

theorem priceD6Chunk052_checked : compactChargeCheck geometryD6Chunk052 priceD6Chunk052 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk052_ledger).1

theorem priceD6Chunk052_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk052) 146932807680000000000000 1115372350800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk052_ledger).2

def priceD6Chunk053 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 774061294096857250000000⟩, ⟨0, 774060596286821690000000⟩)
  | .score2 => (⟨0, 813155076795276784335900⟩, ⟨0, 813154343742510315295596⟩)
  | .score3 => (⟨492584015818886530000000, 0⟩, ⟨492584459879818250000000, 0⟩)
  | .score4 => (⟨938254892924343242753120, 0⟩, ⟨938255738754351043948000, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨813154343742510315295596, 0⟩, ⟨813155076795276784335900, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨140738290233967580000000, 0⟩, ⟨140738417108519500000000, 0⟩)

def priceD6Chunk053_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk049 compactSamplesD6Chunk049_checked ⟨1, by decide⟩]

theorem priceD6Chunk053_ledger : (compactLinkedCheck geometryD6Chunk053 priceD6Chunk053_scores priceD6Chunk053 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk053) 146932807680000000000000 1940307566400) = true := by decide +kernel

theorem priceD6Chunk053_checked : compactChargeCheck geometryD6Chunk053 priceD6Chunk053 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk053_ledger).1

theorem priceD6Chunk053_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk053) 146932807680000000000000 1940307566400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk053_ledger).2

def priceD6Chunk054 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 217728386861123380000000⟩, ⟨0, 217728305380363800000000⟩)
  | .score2 => (⟨0, 237521813236603873127744⟩, ⟨0, 237521724348526216621440⟩)
  | .score3 => (⟨197934823073058000000000, 0⟩, ⟨197934897146475800000000, 0⟩)
  | .score4 => (⟨255115889497523885804880, 0⟩, ⟨255115984969889873641688, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨237521724348526216621440, 0⟩, ⟨237521813236603873127744, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨39586964614611600000000, 0⟩, ⟨39586979429295160000000, 0⟩)

def priceD6Chunk054_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk050 compactSamplesD6Chunk050_checked ⟨0, by decide⟩]

theorem priceD6Chunk054_ledger : (compactLinkedCheck geometryD6Chunk054 priceD6Chunk054_scores priceD6Chunk054 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk054) 146932807680000000000000 553170643200) = true := by decide +kernel

theorem priceD6Chunk054_checked : compactChargeCheck geometryD6Chunk054 priceD6Chunk054 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk054_ledger).1

theorem priceD6Chunk054_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk054) 146932807680000000000000 553170643200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk054_ledger).2

end Goldbach.DS6.Finite
