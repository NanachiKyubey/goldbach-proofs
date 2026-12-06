import Goldbach.DoubleSieve6Data225GeometryD4Part01
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6Data225SamplesD4Part01
import Goldbach.DoubleSieve6Data225SamplesD4Part02
import Goldbach.DoubleSieve6Data225SamplesD4Part03
import Goldbach.DoubleSieve6Data225SamplesD4Part04

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD4Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 749100210466919362530000000⟩, ⟨0, 749100132827707918400000000⟩)
  | .score2 => (⟨77637819913039354574010818, 0⟩, ⟨77637854407991334444731644, 0⟩)
  | .score3 => (⟨1686158449973857951210000000, 0⟩, ⟨1686160624727478829680000000, 0⟩)
  | .score4 => (⟨1501710529086231871727009482, 0⟩, ⟨1501711759070390619247061346, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨303463638921393380692, 0⟩, ⟨303463688831306546984, 0⟩)
  | .rough => (⟨4404418578869430863140000000, 0⟩, ⟨4404421176506479579560000000, 0⟩)

def priceD4Chunk001_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk001 compactSamplesD4Chunk001_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk001 compactSamplesD4Chunk001_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk001 compactSamplesD4Chunk001_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk001 compactSamplesD4Chunk001_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk002 compactSamplesD4Chunk002_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk002 compactSamplesD4Chunk002_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk002 compactSamplesD4Chunk002_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk002 compactSamplesD4Chunk002_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk003 compactSamplesD4Chunk003_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk003 compactSamplesD4Chunk003_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk003 compactSamplesD4Chunk003_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk003 compactSamplesD4Chunk003_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk004 compactSamplesD4Chunk004_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk004 compactSamplesD4Chunk004_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk004 compactSamplesD4Chunk004_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk004 compactSamplesD4Chunk004_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk005 compactSamplesD4Chunk005_checked ⟨0, by decide⟩]

theorem priceD4Chunk001_ledger : compactLinkedCheck geometryD4Chunk001 priceD4Chunk001_scores priceD4Chunk001 = true := by decide +kernel

theorem priceD4Chunk001_checked : compactChargeCheck geometryD4Chunk001 priceD4Chunk001 = true :=
  compactLinkedCheck_sound priceD4Chunk001_ledger

def priceD4Chunk002 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨2425241923795753165204957500, 0⟩, ⟨2425243240816897802128038648, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨1748950971373378119195191864, 0⟩, ⟨1748951829937916986608493142, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨704660746891186693982, 0⟩, ⟨704660964748691250112, 0⟩)
  | .rough => (⟨7356840609202239537760000000, 0⟩, ⟨7356844239914687150640000000, 0⟩)

def priceD4Chunk002_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk005 compactSamplesD4Chunk005_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk005 compactSamplesD4Chunk005_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk005 compactSamplesD4Chunk005_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk006 compactSamplesD4Chunk006_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk006 compactSamplesD4Chunk006_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk006 compactSamplesD4Chunk006_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk006 compactSamplesD4Chunk006_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk007 compactSamplesD4Chunk007_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk007 compactSamplesD4Chunk007_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk007 compactSamplesD4Chunk007_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk007 compactSamplesD4Chunk007_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk008 compactSamplesD4Chunk008_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk008 compactSamplesD4Chunk008_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk008 compactSamplesD4Chunk008_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk008 compactSamplesD4Chunk008_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk009 compactSamplesD4Chunk009_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk009 compactSamplesD4Chunk009_checked ⟨1, by decide⟩]

theorem priceD4Chunk002_ledger : compactLinkedCheck geometryD4Chunk002 priceD4Chunk002_scores priceD4Chunk002 = true := by decide +kernel

theorem priceD4Chunk002_checked : compactChargeCheck geometryD4Chunk002 priceD4Chunk002 = true :=
  compactLinkedCheck_sound priceD4Chunk002_ledger

def priceD4Chunk003 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 125777813324710624080000000⟩, ⟨0, 125777790048154043540000000⟩)
  | .score2 => (⟨2246829990572674638371903402, 0⟩, ⟨2246830832895754388899208362, 0⟩)
  | .score3 => (⟨1535917876193794977238123782, 0⟩, ⟨1535918580087272472060150750, 0⟩)
  | .score4 => (⟨1017828866227600083882382414, 0⟩, ⟨1017829261714380423168026672, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14341232291294769805800000000, 0⟩, ⟨14341243803782399741720000000, 0⟩)

def priceD4Chunk003_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk009 compactSamplesD4Chunk009_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk009 compactSamplesD4Chunk009_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk010 compactSamplesD4Chunk010_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk010 compactSamplesD4Chunk010_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk010 compactSamplesD4Chunk010_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk010 compactSamplesD4Chunk010_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk011 compactSamplesD4Chunk011_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk011 compactSamplesD4Chunk011_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk011 compactSamplesD4Chunk011_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk011 compactSamplesD4Chunk011_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk012 compactSamplesD4Chunk012_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk012 compactSamplesD4Chunk012_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk012 compactSamplesD4Chunk012_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk012 compactSamplesD4Chunk012_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk013 compactSamplesD4Chunk013_checked ⟨0, by decide⟩]

theorem priceD4Chunk003_ledger : compactLinkedCheck geometryD4Chunk003 priceD4Chunk003_scores priceD4Chunk003 = true := by decide +kernel

theorem priceD4Chunk003_checked : compactChargeCheck geometryD4Chunk003 priceD4Chunk003 = true :=
  compactLinkedCheck_sound priceD4Chunk003_ledger

end Goldbach.DS6.Finite
