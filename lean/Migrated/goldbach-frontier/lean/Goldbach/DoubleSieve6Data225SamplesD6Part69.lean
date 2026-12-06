import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk137 : List (CompactSampleData 6) := [
  ⟨⟨![8045, 8504, 8698, 9816, 12920, 13217], 17⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7200000000, 7180000000⟩, ⟨7200000000, 7085476222⟩⟩⟩,
  ⟨⟨![7219, 7293, 7441, 8638, 11440, 11969], 15⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7599999972⟩, ⟨7200000000, 7200000000⟩, ⟨7200000000, 7081547650⟩⟩⟩]

theorem compactSamplesD6Chunk137_component0_pos : compactSamplesD6Chunk137.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk137_component0_neg : compactSamplesD6Chunk137.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk137_component0 : compactSamplesD6Chunk137.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk137_component0_pos compactSamplesD6Chunk137_component0_neg

theorem compactSamplesD6Chunk137_component1_pos : compactSamplesD6Chunk137.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk137_component1_neg : compactSamplesD6Chunk137.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk137_component1 : compactSamplesD6Chunk137.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk137_component1_pos compactSamplesD6Chunk137_component1_neg

theorem compactSamplesD6Chunk137_component2_pos : compactSamplesD6Chunk137.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk137_component2_neg : compactSamplesD6Chunk137.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk137_component2 : compactSamplesD6Chunk137.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk137_component2_pos compactSamplesD6Chunk137_component2_neg

theorem compactSamplesD6Chunk137_component3_pos : compactSamplesD6Chunk137.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk137_component3_neg : compactSamplesD6Chunk137.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk137_component3 : compactSamplesD6Chunk137.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk137_component3_pos compactSamplesD6Chunk137_component3_neg

theorem compactSamplesD6Chunk137_checked : compactSamplesD6Chunk137.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk137_component0 compactSamplesD6Chunk137_component1 compactSamplesD6Chunk137_component2 compactSamplesD6Chunk137_component3

def compactSamplesD6Chunk138 : List (CompactSampleData 6) := [
  ⟨⟨![2821, 2932, 3080, 3470, 4324, 4973], 6⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7094365110⟩⟩⟩,
  ⟨⟨![3823, 3860, 4008, 4602, 5864, 6643], 8⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7599999972⟩, ⟨7213333332, 7200000000⟩, ⟨7200000000, 7090436538⟩⟩⟩]

theorem compactSamplesD6Chunk138_component0_pos : compactSamplesD6Chunk138.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk138_component0_neg : compactSamplesD6Chunk138.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk138_component0 : compactSamplesD6Chunk138.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk138_component0_pos compactSamplesD6Chunk138_component0_neg

theorem compactSamplesD6Chunk138_component1_pos : compactSamplesD6Chunk138.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk138_component1_neg : compactSamplesD6Chunk138.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk138_component1 : compactSamplesD6Chunk138.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk138_component1_pos compactSamplesD6Chunk138_component1_neg

theorem compactSamplesD6Chunk138_component2_pos : compactSamplesD6Chunk138.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk138_component2_neg : compactSamplesD6Chunk138.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk138_component2 : compactSamplesD6Chunk138.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk138_component2_pos compactSamplesD6Chunk138_component2_neg

theorem compactSamplesD6Chunk138_component3_pos : compactSamplesD6Chunk138.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk138_component3_neg : compactSamplesD6Chunk138.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk138_component3 : compactSamplesD6Chunk138.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk138_component3_pos compactSamplesD6Chunk138_component3_neg

theorem compactSamplesD6Chunk138_checked : compactSamplesD6Chunk138.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk138_component0 compactSamplesD6Chunk138_component1 compactSamplesD6Chunk138_component2 compactSamplesD6Chunk138_component3

end Goldbach.DS6.Finite
