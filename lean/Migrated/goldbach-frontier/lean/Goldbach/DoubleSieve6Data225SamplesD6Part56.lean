import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk111 : List (CompactSampleData 6) := [
  ⟨⟨![3285, 3322, 3470, 3544, 4036, 7543], 7⟩, ⟨⟨9640000000, 9640000000⟩, ⟨10033333332, 10039999968⟩, ⟨9600000000, 9580000000⟩, ⟨9603333334, 9391468304⟩⟩⟩,
  ⟨⟨![4287, 4324, 4398, 4472, 5168, 9751], 9⟩, ⟨⟨9640000000, 9640000000⟩, ⟨10033333332, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9380873064⟩⟩⟩]

theorem compactSamplesD6Chunk111_component0_pos : compactSamplesD6Chunk111.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk111_component0_neg : compactSamplesD6Chunk111.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk111_component0 : compactSamplesD6Chunk111.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk111_component0_pos compactSamplesD6Chunk111_component0_neg

theorem compactSamplesD6Chunk111_component1_pos : compactSamplesD6Chunk111.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk111_component1_neg : compactSamplesD6Chunk111.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk111_component1 : compactSamplesD6Chunk111.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk111_component1_pos compactSamplesD6Chunk111_component1_neg

theorem compactSamplesD6Chunk111_component2_pos : compactSamplesD6Chunk111.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk111_component2_neg : compactSamplesD6Chunk111.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk111_component2 : compactSamplesD6Chunk111.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk111_component2_pos compactSamplesD6Chunk111_component2_neg

theorem compactSamplesD6Chunk111_component3_pos : compactSamplesD6Chunk111.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk111_component3_neg : compactSamplesD6Chunk111.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk111_component3 : compactSamplesD6Chunk111.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk111_component3_pos compactSamplesD6Chunk111_component3_neg

theorem compactSamplesD6Chunk111_checked : compactSamplesD6Chunk111.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk111_component0 compactSamplesD6Chunk111_component1 compactSamplesD6Chunk111_component2 compactSamplesD6Chunk111_component3

def compactSamplesD6Chunk112 : List (CompactSampleData 6) := [
  ⟨⟨![10514, 10995, 11703, 12010, 12775, 21203], 22⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9530000000⟩, ⟨9602960318, 9438293712⟩⟩⟩,
  ⟨⟨![11553, 11794, 12645, 13054, 14027, 23327], 24⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9560000000⟩, ⟨9602960318, 9442738156⟩⟩⟩]

theorem compactSamplesD6Chunk112_component0_pos : compactSamplesD6Chunk112.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk112_component0_neg : compactSamplesD6Chunk112.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk112_component0 : compactSamplesD6Chunk112.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk112_component0_pos compactSamplesD6Chunk112_component0_neg

theorem compactSamplesD6Chunk112_component1_pos : compactSamplesD6Chunk112.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk112_component1_neg : compactSamplesD6Chunk112.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk112_component1 : compactSamplesD6Chunk112.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk112_component1_pos compactSamplesD6Chunk112_component1_neg

theorem compactSamplesD6Chunk112_component2_pos : compactSamplesD6Chunk112.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk112_component2_neg : compactSamplesD6Chunk112.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk112_component2 : compactSamplesD6Chunk112.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk112_component2_pos compactSamplesD6Chunk112_component2_neg

theorem compactSamplesD6Chunk112_component3_pos : compactSamplesD6Chunk112.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk112_component3_neg : compactSamplesD6Chunk112.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk112_component3 : compactSamplesD6Chunk112.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk112_component3_pos compactSamplesD6Chunk112_component3_neg

theorem compactSamplesD6Chunk112_checked : compactSamplesD6Chunk112.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk112_component0 compactSamplesD6Chunk112_component1 compactSamplesD6Chunk112_component2 compactSamplesD6Chunk112_component3

end Goldbach.DS6.Finite
