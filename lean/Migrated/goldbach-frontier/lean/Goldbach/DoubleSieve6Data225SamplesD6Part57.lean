import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk113 : List (CompactSampleData 6) := [
  ⟨⟨![9233, 9399, 10186, 10456, 10994, 18132], 19⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9500000000⟩, ⟨9602960318, 9433849268⟩⟩⟩,
  ⟨⟨![11191, 11690, 12144, 12488, 13424, 21863], 23⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9510000000⟩, ⟨9602960318, 9448888952⟩⟩⟩]

theorem compactSamplesD6Chunk113_component0_pos : compactSamplesD6Chunk113.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk113_component0_neg : compactSamplesD6Chunk113.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk113_component0 : compactSamplesD6Chunk113.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk113_component0_pos compactSamplesD6Chunk113_component0_neg

theorem compactSamplesD6Chunk113_component1_pos : compactSamplesD6Chunk113.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk113_component1_neg : compactSamplesD6Chunk113.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk113_component1 : compactSamplesD6Chunk113.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk113_component1_pos compactSamplesD6Chunk113_component1_neg

theorem compactSamplesD6Chunk113_component2_pos : compactSamplesD6Chunk113.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk113_component2_neg : compactSamplesD6Chunk113.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk113_component2 : compactSamplesD6Chunk113.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk113_component2_pos compactSamplesD6Chunk113_component2_neg

theorem compactSamplesD6Chunk113_component3_pos : compactSamplesD6Chunk113.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk113_component3_neg : compactSamplesD6Chunk113.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk113_component3 : compactSamplesD6Chunk113.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk113_component3_pos compactSamplesD6Chunk113_component3_neg

theorem compactSamplesD6Chunk113_checked : compactSamplesD6Chunk113.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk113_component0 compactSamplesD6Chunk113_component1 compactSamplesD6Chunk113_component2 compactSamplesD6Chunk113_component3

def compactSamplesD6Chunk114 : List (CompactSampleData 6) := [
  ⟨⟨![13234, 13447, 13984, 14662, 15986, 25887], 27⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9602960318, 9453333396⟩⟩⟩,
  ⟨⟨![10889, 11101, 11703, 12010, 12775, 20722], 22⟩, ⟨⟨9500000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9480000000⟩, ⟨9602960318, 9444444508⟩⟩⟩]

theorem compactSamplesD6Chunk114_component0_pos : compactSamplesD6Chunk114.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk114_component0_neg : compactSamplesD6Chunk114.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk114_component0 : compactSamplesD6Chunk114.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk114_component0_pos compactSamplesD6Chunk114_component0_neg

theorem compactSamplesD6Chunk114_component1_pos : compactSamplesD6Chunk114.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk114_component1_neg : compactSamplesD6Chunk114.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk114_component1 : compactSamplesD6Chunk114.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk114_component1_pos compactSamplesD6Chunk114_component1_neg

theorem compactSamplesD6Chunk114_component2_pos : compactSamplesD6Chunk114.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk114_component2_neg : compactSamplesD6Chunk114.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk114_component2 : compactSamplesD6Chunk114.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk114_component2_pos compactSamplesD6Chunk114_component2_neg

theorem compactSamplesD6Chunk114_component3_pos : compactSamplesD6Chunk114.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk114_component3_neg : compactSamplesD6Chunk114.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk114_component3 : compactSamplesD6Chunk114.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk114_component3_pos compactSamplesD6Chunk114_component3_neg

theorem compactSamplesD6Chunk114_checked : compactSamplesD6Chunk114.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk114_component0 compactSamplesD6Chunk114_component1 compactSamplesD6Chunk114_component2 compactSamplesD6Chunk114_component3

end Goldbach.DS6.Finite
