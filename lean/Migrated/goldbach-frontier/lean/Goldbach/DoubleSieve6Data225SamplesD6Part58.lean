import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk115 : List (CompactSampleData 6) := [
  ⟨⟨![8491, 8732, 9361, 9714, 10687, 17815], 18⟩, ⟨⟨9520000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9560000000⟩, ⟨9603333334, 9442738156⟩⟩⟩,
  ⟨⟨![8131, 8344, 8631, 9188, 10299, 16607], 17⟩, ⟨⟨9520000000, 9580000000⟩, ⟨9979999996, 10039999968⟩, ⟨9600000000, 9540000000⟩, ⟨9603333334, 9453333396⟩⟩⟩]

theorem compactSamplesD6Chunk115_component0_pos : compactSamplesD6Chunk115.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk115_component0_neg : compactSamplesD6Chunk115.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk115_component0 : compactSamplesD6Chunk115.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk115_component0_pos compactSamplesD6Chunk115_component0_neg

theorem compactSamplesD6Chunk115_component1_pos : compactSamplesD6Chunk115.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk115_component1_neg : compactSamplesD6Chunk115.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk115_component1 : compactSamplesD6Chunk115.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk115_component1_pos compactSamplesD6Chunk115_component1_neg

theorem compactSamplesD6Chunk115_component2_pos : compactSamplesD6Chunk115.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk115_component2_neg : compactSamplesD6Chunk115.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk115_component2 : compactSamplesD6Chunk115.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk115_component2_pos compactSamplesD6Chunk115_component2_neg

theorem compactSamplesD6Chunk115_component3_pos : compactSamplesD6Chunk115.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk115_component3_neg : compactSamplesD6Chunk115.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk115_component3 : compactSamplesD6Chunk115.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk115_component3_pos compactSamplesD6Chunk115_component3_neg

theorem compactSamplesD6Chunk115_checked : compactSamplesD6Chunk115.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk115_component0 compactSamplesD6Chunk115_component1 compactSamplesD6Chunk115_component2 compactSamplesD6Chunk115_component3

def compactSamplesD6Chunk116 : List (CompactSampleData 6) := [
  ⟨⟨![5665, 5859, 6624, 6736, 6986, 11330], 12⟩, ⟨⟨9480000000, 9560000000⟩, ⟨9942222218, 10039999968⟩, ⟨9600000000, 9520000000⟩, ⟨9602960318, 9433849268⟩⟩⟩,
  ⟨⟨![4714, 4825, 4862, 4936, 5734, 10929], 10⟩, ⟨⟨9670000000, 9670000000⟩, ⟨10060000000, 10039999968⟩, ⟨9600000000, 9600000000⟩, ⟨9603333334, 9376428618⟩⟩⟩]

theorem compactSamplesD6Chunk116_component0_pos : compactSamplesD6Chunk116.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk116_component0_neg : compactSamplesD6Chunk116.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk116_component0 : compactSamplesD6Chunk116.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk116_component0_pos compactSamplesD6Chunk116_component0_neg

theorem compactSamplesD6Chunk116_component1_pos : compactSamplesD6Chunk116.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk116_component1_neg : compactSamplesD6Chunk116.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk116_component1 : compactSamplesD6Chunk116.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk116_component1_pos compactSamplesD6Chunk116_component1_neg

theorem compactSamplesD6Chunk116_component2_pos : compactSamplesD6Chunk116.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk116_component2_neg : compactSamplesD6Chunk116.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk116_component2 : compactSamplesD6Chunk116.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk116_component2_pos compactSamplesD6Chunk116_component2_neg

theorem compactSamplesD6Chunk116_component3_pos : compactSamplesD6Chunk116.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk116_component3_neg : compactSamplesD6Chunk116.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk116_component3 : compactSamplesD6Chunk116.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk116_component3_pos compactSamplesD6Chunk116_component3_neg

theorem compactSamplesD6Chunk116_checked : compactSamplesD6Chunk116.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk116_component0 compactSamplesD6Chunk116_component1 compactSamplesD6Chunk116_component2 compactSamplesD6Chunk116_component3

end Goldbach.DS6.Finite
