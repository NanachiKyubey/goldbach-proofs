import Goldbach.DoubleSieve6Data225GeometryD6Part18
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part36
import Goldbach.DoubleSieve6Data225SamplesD6Part37

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk086 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 561505551443154220000000⟩, ⟨0, 561505522720672040000000⟩)
  | .score2 => (⟨0, 481290344321434715850464⟩, ⟨0, 481290319702170840989248⟩)
  | .score3 => (⟨280752761360336020000000, 0⟩, ⟨280752775721577110000000, 0⟩)
  | .score4 => (⟨516941380221706945523896, 0⟩, ⟨516941406664616197030628, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨481290319702170840989248, 0⟩, ⟨481290344321434715850464, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨80215074674381720000000, 0⟩, ⟨80215078777593460000000, 0⟩)

def priceD6Chunk086_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk072 compactSamplesD6Chunk072_checked ⟨0, by decide⟩]

theorem priceD6Chunk086_ledger : (compactLinkedCheck geometryD6Chunk086 priceD6Chunk086_scores priceD6Chunk086 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk086) 146932807680000000000000 1147549032000) = true := by decide +kernel

theorem priceD6Chunk086_checked : compactChargeCheck geometryD6Chunk086 priceD6Chunk086 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk086_ledger).1

theorem priceD6Chunk086_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk086) 146932807680000000000000 1147549032000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk086_ledger).2

def priceD6Chunk087 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 241583826670331740000000⟩, ⟨0, 241583682075081360000000⟩)
  | .score2 => (⟨0, 214741123276423937351692⟩, ⟨0, 214740994747345997838288⟩)
  | .score3 => (⟨172559772910772400000000, 0⟩, ⟨172559876193094100000000, 0⟩)
  | .score4 => (⟨214740960235391415683808, 0⟩, ⟨214741088764448698732872, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨214740994747345997838288, 0⟩, ⟨214741123276423937351692, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨34511954582154480, 0⟩, ⟨34511975238618820, 0⟩)
  | .rough => (⟨34511954582154480000000, 0⟩, ⟨34511975238618820000000, 0⟩)

def priceD6Chunk087_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk072 compactSamplesD6Chunk072_checked ⟨1, by decide⟩]

theorem priceD6Chunk087_ledger : (compactLinkedCheck geometryD6Chunk087 priceD6Chunk087_scores priceD6Chunk087 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk087) 146932807680000000000000 507066739200) = true := by decide +kernel

theorem priceD6Chunk087_checked : compactChargeCheck geometryD6Chunk087 priceD6Chunk087 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk087_ledger).1

theorem priceD6Chunk087_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk087) 146932807680000000000000 507066739200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk087_ledger).2

def priceD6Chunk088 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 195989756830497140000000⟩, ⟨0, 195989638298368320000000⟩)
  | .score2 => (⟨0, 174213071762815716107012⟩, ⟨0, 174212966400950901013056⟩)
  | .score3 => (⟨139992598784548800000000, 0⟩, ⟨139992683450355100000000, 0⟩)
  | .score4 => (⟨174212938402431144103296, 0⟩, ⟨174213043764279026035992, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨174212966400950901013056, 0⟩, ⟨174213071762815716107012, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨27998519756909760, 0⟩, ⟨27998536690071020, 0⟩)
  | .rough => (⟨27998519756909760000000, 0⟩, ⟨27998536690071020000000, 0⟩)

def priceD6Chunk088_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk073 compactSamplesD6Chunk073_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk073 compactSamplesD6Chunk073_checked ⟨1, by decide⟩]

theorem priceD6Chunk088_ledger : (compactLinkedCheck geometryD6Chunk088 priceD6Chunk088_scores priceD6Chunk088 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk088) 146932807680000000000000 413144323200) = true := by decide +kernel

theorem priceD6Chunk088_checked : compactChargeCheck geometryD6Chunk088 priceD6Chunk088 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk088_ledger).1

theorem priceD6Chunk088_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk088) 146932807680000000000000 413144323200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk088_ledger).2

end Goldbach.DS6.Finite
