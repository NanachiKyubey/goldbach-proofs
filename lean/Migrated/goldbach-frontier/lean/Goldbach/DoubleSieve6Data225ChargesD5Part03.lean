import Goldbach.DoubleSieve6Data225GeometryD5Part03
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part06
import Goldbach.DoubleSieve6Data225SamplesD5Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk011 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨55514302313533333200000000, 0⟩, ⟨55514338849169159980000000, 0⟩)
  | .score2 => (⟨3033474573907028448869042, 0⟩, ⟨3033482206093826425592640, 0⟩)
  | .score3 => (⟨16373727749831228190000000, 0⟩, ⟨16373737078507705700000000, 0⟩)
  | .score4 => (⟨56086488567658639452548852, 0⟩, ⟨56086522908640673612705014, 0⟩)
  | .residual1 => (⟨56955267020144198640000000, 0⟩, ⟨56955302517146769060000000, 0⟩)
  | .residual2 => (⟨4302787962820830520703414, 0⟩, ⟨4302790577444374006798692, 0⟩)
  | .residual3 => (⟨40581539270312970450000000, 0⟩, ⟨40581565438639063360000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24140773000770120480000000, 0⟩, ⟨24140787600249230660000000, 0⟩)

def priceD5Chunk011_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk021 compactSamplesD5Chunk021_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk022 compactSamplesD5Chunk022_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk022 compactSamplesD5Chunk022_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk022 compactSamplesD5Chunk022_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk023 compactSamplesD5Chunk023_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk023 compactSamplesD5Chunk023_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk023 compactSamplesD5Chunk023_checked ⟨2, by decide⟩]

theorem priceD5Chunk011_ledger : (compactLinkedCheck geometryD5Chunk011 priceD5Chunk011_scores priceD5Chunk011 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk011) 18139852800000000 446236422) = true := by decide +kernel

theorem priceD5Chunk011_checked : compactChargeCheck geometryD5Chunk011 priceD5Chunk011 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk011_ledger).1

theorem priceD5Chunk011_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk011) 18139852800000000 446236422 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk011_ledger).2

def priceD5Chunk012 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨30267467373778696330000000, 0⟩, ⟨30267482591073706830000000, 0⟩)
  | .score2 => (⟨17954380202756409960336398, 0⟩, ⟨17954389154987531401692596, 0⟩)
  | .score3 => (⟨8883843780285413780000000, 0⟩, ⟨8883847999322984620000000, 0⟩)
  | .score4 => (⟨59408003224784702385107856, 0⟩, ⟨59408032922674882198564250, 0⟩)
  | .residual1 => (⟨30267467373778696330000000, 0⟩, ⟨30267482591073706830000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨21383623593493282550000000, 0⟩, ⟨21383634591750722210000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨32692048809669942420000000, 0⟩, ⟨32692065094801874080000000, 0⟩)

def priceD5Chunk012_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk024 compactSamplesD5Chunk024_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk024 compactSamplesD5Chunk024_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk024 compactSamplesD5Chunk024_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk025 compactSamplesD5Chunk025_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk025 compactSamplesD5Chunk025_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk025 compactSamplesD5Chunk025_checked ⟨2, by decide⟩]

theorem priceD5Chunk012_ledger : (compactLinkedCheck geometryD5Chunk012 priceD5Chunk012_scores priceD5Chunk012 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk012) 18139852800000000 697884672) = true := by decide +kernel

theorem priceD5Chunk012_checked : compactChargeCheck geometryD5Chunk012 priceD5Chunk012 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk012_ledger).1

theorem priceD5Chunk012_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk012) 18139852800000000 697884672 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk012_ledger).2

def priceD5Chunk013 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 12154215772127531600000000⟩, ⟨0, 12154202460579774890000000⟩)
  | .score2 => (⟨6560589989331458957308166, 0⟩, ⟨6560594896369398446452418, 0⟩)
  | .score3 => (⟨9411625575712567500000000, 0⟩, ⟨9411635717766052960000000, 0⟩)
  | .score4 => (⟨22129937062575639652205066, 0⟩, ⟨22129952463366974630646282, 0⟩)
  | .residual1 => (⟨7333785995929842560000000, 0⟩, ⟨7333789521063043390000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨3709235526630663170000000, 0⟩, ⟨3709237034040787560000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨17314011535111394380000000, 0⟩, ⟨17314023881736134260000000, 0⟩)

def priceD5Chunk013_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk026 compactSamplesD5Chunk026_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk026 compactSamplesD5Chunk026_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk026 compactSamplesD5Chunk026_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk027 compactSamplesD5Chunk027_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk027 compactSamplesD5Chunk027_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk027 compactSamplesD5Chunk027_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk028 compactSamplesD5Chunk028_checked ⟨0, by decide⟩]

theorem priceD5Chunk013_ledger : (compactLinkedCheck geometryD5Chunk013 priceD5Chunk013_scores priceD5Chunk013 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk013) 18139852800000000 376754820) = true := by decide +kernel

theorem priceD5Chunk013_checked : compactChargeCheck geometryD5Chunk013 priceD5Chunk013 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk013_ledger).1

theorem priceD5Chunk013_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk013) 18139852800000000 376754820 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk013_ledger).2

end Goldbach.DS6.Finite
