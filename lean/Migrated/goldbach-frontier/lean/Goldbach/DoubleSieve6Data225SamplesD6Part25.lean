import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk049 : List (CompactSampleData 6) := [
  ⟨⟨![9193, 9581, 9676, 9918, 10453, 15979], 18⟩, ⟨⟨9470000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9450000000⟩, ⟨9600000000, 9475555608⟩⟩⟩,
  ⟨⟨![6628, 7234, 7728, 7840, 8472, 12498], 14⟩, ⟨⟨9450000000, 9560000000⟩, ⟨9964444440, 10079999964⟩, ⟨9600000000, 9530000000⟩, ⟨9600000000, 9466666720⟩⟩⟩]

theorem compactSamplesD6Chunk049_component0_pos : compactSamplesD6Chunk049.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk049_component0_neg : compactSamplesD6Chunk049.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk049_component0 : compactSamplesD6Chunk049.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk049_component0_pos compactSamplesD6Chunk049_component0_neg

theorem compactSamplesD6Chunk049_component1_pos : compactSamplesD6Chunk049.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk049_component1_neg : compactSamplesD6Chunk049.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk049_component1 : compactSamplesD6Chunk049.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk049_component1_pos compactSamplesD6Chunk049_component1_neg

theorem compactSamplesD6Chunk049_component2_pos : compactSamplesD6Chunk049.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk049_component2_neg : compactSamplesD6Chunk049.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk049_component2 : compactSamplesD6Chunk049.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk049_component2_pos compactSamplesD6Chunk049_component2_neg

theorem compactSamplesD6Chunk049_component3_pos : compactSamplesD6Chunk049.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk049_component3_neg : compactSamplesD6Chunk049.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk049_component3 : compactSamplesD6Chunk049.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk049_component3_pos compactSamplesD6Chunk049_component3_neg

theorem compactSamplesD6Chunk049_checked : compactSamplesD6Chunk049.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk049_component0 compactSamplesD6Chunk049_component1 compactSamplesD6Chunk049_component2 compactSamplesD6Chunk049_component3

def compactSamplesD6Chunk050 : List (CompactSampleData 6) := [
  ⟨⟨![6271, 6895, 7134, 7302, 7753, 11445], 13⟩, ⟨⟨9450000000, 9560000000⟩, ⟨9964444440, 10084444408⟩, ⟨9600000000, 9500000000⟩, ⟨9600000000, 9471111164⟩⟩⟩,
  ⟨⟨![6994, 7484, 7728, 7840, 8208, 12146], 14⟩, ⟨⟨9450000000, 9560000000⟩, ⟨9964444440, 10088888852⟩, ⟨9600000000, 9470000000⟩, ⟨9600000000, 9475555608⟩⟩⟩]

theorem compactSamplesD6Chunk050_component0_pos : compactSamplesD6Chunk050.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk050_component0_neg : compactSamplesD6Chunk050.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk050_component0 : compactSamplesD6Chunk050.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk050_component0_pos compactSamplesD6Chunk050_component0_neg

theorem compactSamplesD6Chunk050_component1_pos : compactSamplesD6Chunk050.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk050_component1_neg : compactSamplesD6Chunk050.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk050_component1 : compactSamplesD6Chunk050.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk050_component1_pos compactSamplesD6Chunk050_component1_neg

theorem compactSamplesD6Chunk050_component2_pos : compactSamplesD6Chunk050.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk050_component2_neg : compactSamplesD6Chunk050.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk050_component2 : compactSamplesD6Chunk050.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk050_component2_pos compactSamplesD6Chunk050_component2_neg

theorem compactSamplesD6Chunk050_component3_pos : compactSamplesD6Chunk050.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk050_component3_neg : compactSamplesD6Chunk050.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk050_component3 : compactSamplesD6Chunk050.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk050_component3_pos compactSamplesD6Chunk050_component3_neg

theorem compactSamplesD6Chunk050_checked : compactSamplesD6Chunk050.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk050_component0 compactSamplesD6Chunk050_component1 compactSamplesD6Chunk050_component2 compactSamplesD6Chunk050_component3

end Goldbach.DS6.Finite
