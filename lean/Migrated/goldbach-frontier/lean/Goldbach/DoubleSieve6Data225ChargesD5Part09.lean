import Goldbach.DoubleSieve6Data225GeometryD5Part09
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part16
import Goldbach.DoubleSieve6Data225SamplesD5Part17

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk041 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 88641842246948952180000000⟩, ⟨0, 88641718521315847540000000⟩)
  | .score2 => (⟨57087891417624312086047410, 0⟩, ⟨57087955118274697351025282, 0⟩)
  | .score3 => (⟨43977008580811559968714218, 0⟩, ⟨43977051709008110888627844, 0⟩)
  | .score4 => (⟨52033453284011963432411486, 0⟩, ⟨52033509361496671299748682, 0⟩)
  | .residual1 => (⟨11105735850238298000000000, 0⟩, ⟨11105744112135308940000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨4425556235980767647555858, 0⟩, ⟨4425559992357589939619778, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨112499160643357085680000000, 0⟩, ⟨112499280814766108540000000, 0⟩)

def priceD5Chunk041_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk064 compactSamplesD5Chunk064_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk064 compactSamplesD5Chunk064_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk065 compactSamplesD5Chunk065_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk065 compactSamplesD5Chunk065_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk065 compactSamplesD5Chunk065_checked ⟨2, by decide⟩]

theorem priceD5Chunk041_ledger : (compactLinkedCheck geometryD5Chunk041 priceD5Chunk041_scores priceD5Chunk041 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk041) 18139852800000000 2679019596) = true := by decide +kernel

theorem priceD5Chunk041_checked : compactChargeCheck geometryD5Chunk041 priceD5Chunk041 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk041_ledger).1

theorem priceD5Chunk041_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk041) 18139852800000000 2679019596 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk041_ledger).2

def priceD5Chunk042 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7319155584242045280000000⟩, ⟨0, 7319115200567858560000000⟩)
  | .score2 => (⟨28187104821963456836966258, 0⟩, ⟨28187121094509147345993762, 0⟩)
  | .score3 => (⟨78254516318422066105885284, 0⟩, ⟨78254558202562831284723258, 0⟩)
  | .score4 => (⟨47980782963556218406805820, 0⟩, ⟨47980809368906868827036254, 0⟩)
  | .residual1 => (⟨35566819922024301280000000, 0⟩, ⟨35566835309625836620000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨3866979914615934199268482, 0⟩, ⟨3866983645226728878459118, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨122974839882212225920000000, 0⟩, ⟨122974909377970028820000000, 0⟩)

def priceD5Chunk042_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk066 compactSamplesD5Chunk066_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk066 compactSamplesD5Chunk066_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk066 compactSamplesD5Chunk066_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk067 compactSamplesD5Chunk067_checked ⟨0, by decide⟩]

theorem priceD5Chunk042_ledger : (compactLinkedCheck geometryD5Chunk042 priceD5Chunk042_scores priceD5Chunk042 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk042) 18139852800000000 2799824040) = true := by decide +kernel

theorem priceD5Chunk042_checked : compactChargeCheck geometryD5Chunk042 priceD5Chunk042 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk042_ledger).1

theorem priceD5Chunk042_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk042) 18139852800000000 2799824040 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk042_ledger).2

def priceD5Chunk043 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 63425242437479777240000000⟩, ⟨0, 63425173020354907940000000⟩)
  | .score2 => (⟨23052374340378399272540492, 0⟩, ⟨23052388858114667374557666, 0⟩)
  | .score3 => (⟨46096702895180734554851496, 0⟩, ⟨46096725016357742996929440, 0⟩)
  | .score4 => (⟨34811854918201449357822420, 0⟩, ⟨34811874680515213984900108, 0⟩)
  | .residual1 => (⟨24837679529436304140000000, 0⟩, ⟨24837685623713910700000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨1918606141512261523161060, 0⟩, ⟨1918608497299305752254678, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨101816952739395831580000000, 0⟩, ⟨101817015713342825700000000, 0⟩)

def priceD5Chunk043_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk067 compactSamplesD5Chunk067_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk067 compactSamplesD5Chunk067_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk068 compactSamplesD5Chunk068_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk068 compactSamplesD5Chunk068_checked ⟨1, by decide⟩]

theorem priceD5Chunk043_ledger : (compactLinkedCheck geometryD5Chunk043 priceD5Chunk043_scores priceD5Chunk043 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk043) 18139852800000000 2393170272) = true := by decide +kernel

theorem priceD5Chunk043_checked : compactChargeCheck geometryD5Chunk043 priceD5Chunk043 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk043_ledger).1

theorem priceD5Chunk043_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk043) 18139852800000000 2393170272 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk043_ledger).2

end Goldbach.DS6.Finite
