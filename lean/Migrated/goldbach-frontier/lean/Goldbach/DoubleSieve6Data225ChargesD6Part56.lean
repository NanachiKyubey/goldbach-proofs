import Goldbach.DoubleSieve6Data225GeometryD6Part56
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part116
import Goldbach.DoubleSieve6Data225SamplesD6Part117

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk276 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 513169022411213600000000⟩, ⟨0, 513168860636325400000000⟩)
  | .score2 => (⟨0, 114037497815166949740560⟩, ⟨0, 114037461865211566671340⟩)
  | .score3 => (⟨136845015818517156364656, 0⟩, ⟨136845058958483029034304, 0⟩)
  | .score4 => (⟨144827655083654367030388, 0⟩, ⟨144827700740122455086192, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨114037461865211566671340, 0⟩, ⟨114037497815166949740560, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨51316886063632540000000, 0⟩, ⟨51316902241121360000000, 0⟩)

def priceD6Chunk276_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk232 compactSamplesD6Chunk232_checked ⟨1, by decide⟩]

theorem priceD6Chunk276_ledger : (compactLinkedCheck geometryD6Chunk276 priceD6Chunk276_scores priceD6Chunk276 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk276) 146932807680000000000000 769534036200) = true := by decide +kernel

theorem priceD6Chunk276_checked : compactChargeCheck geometryD6Chunk276 priceD6Chunk276 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk276_ledger).1

theorem priceD6Chunk276_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk276) 146932807680000000000000 769534036200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk276_ledger).2

def priceD6Chunk277 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 404246484419005800000000⟩, ⟨0, 404246401359845000000000⟩)
  | .score2 => (⟨0, 89832502685208748788180⟩, ⟨0, 89832484227627611574500⟩)
  | .score3 => (⟨94324150884881134936950, 0⟩, ⟨94324170265350050223198, 0⟩)
  | .score4 => (⟨108248203929128275244100, 0⟩, ⟨108248226170525962931124, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨89832484227627611574500, 0⟩, ⟨89832502685208748788180, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨40424640135984500000000, 0⟩, ⟨40424648441900580000000, 0⟩)

def priceD6Chunk277_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk233 compactSamplesD6Chunk233_checked ⟨0, by decide⟩]

theorem priceD6Chunk277_ledger : (compactLinkedCheck geometryD6Chunk277 priceD6Chunk277_scores priceD6Chunk277 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk277) 146932807680000000000000 605403477000) = true := by decide +kernel

theorem priceD6Chunk277_checked : compactChargeCheck geometryD6Chunk277 priceD6Chunk277 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk277_ledger).1

theorem priceD6Chunk277_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk277) 146932807680000000000000 605403477000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk277_ledger).2

def priceD6Chunk278 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1228437878412643400000000⟩, ⟨0, 1228437378879290000000000⟩)
  | .score2 => (⟨0, 272986045060402282899140⟩, ⟨0, 272985934053051470309000⟩)
  | .score3 => (⟨245687451207110422414200, 0⟩, ⟨245687551113771111747132, 0⟩)
  | .score4 => (⟨311204144172335992528600, 0⟩, ⟨311204270720788850750956, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨272985934053051470309000, 0⟩, ⟨272986045060402282899140, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨122843737887929000000000, 0⟩, ⟨122843787841264340000000, 0⟩)

def priceD6Chunk278_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk233 compactSamplesD6Chunk233_checked ⟨1, by decide⟩]

theorem priceD6Chunk278_ledger : (compactLinkedCheck geometryD6Chunk278 priceD6Chunk278_scores priceD6Chunk278 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk278) 146932807680000000000000 1823139657000) = true := by decide +kernel

theorem priceD6Chunk278_checked : compactChargeCheck geometryD6Chunk278 priceD6Chunk278 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk278_ledger).1

theorem priceD6Chunk278_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk278) 146932807680000000000000 1823139657000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk278_ledger).2

end Goldbach.DS6.Finite
