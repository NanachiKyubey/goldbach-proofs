import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk215 : List (CompactSampleData 6) := [
  ⟨⟨![5173, 6134, 6833, 6925, 7139, 7396], 11⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![10035, 11580, 12447, 12761, 14098, 14679], 21⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk215_component0_pos : compactSamplesD6Chunk215.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk215_component0_neg : compactSamplesD6Chunk215.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk215_component0 : compactSamplesD6Chunk215.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk215_component0_pos compactSamplesD6Chunk215_component0_neg

theorem compactSamplesD6Chunk215_component1_pos : compactSamplesD6Chunk215.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk215_component1_neg : compactSamplesD6Chunk215.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk215_component1 : compactSamplesD6Chunk215.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk215_component1_pos compactSamplesD6Chunk215_component1_neg

theorem compactSamplesD6Chunk215_component2_pos : compactSamplesD6Chunk215.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk215_component2_neg : compactSamplesD6Chunk215.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk215_component2 : compactSamplesD6Chunk215.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk215_component2_pos compactSamplesD6Chunk215_component2_neg

theorem compactSamplesD6Chunk215_component3_pos : compactSamplesD6Chunk215.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk215_component3_neg : compactSamplesD6Chunk215.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk215_component3 : compactSamplesD6Chunk215.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk215_component3_pos compactSamplesD6Chunk215_component3_neg

theorem compactSamplesD6Chunk215_checked : compactSamplesD6Chunk215.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk215_component0 compactSamplesD6Chunk215_component1 compactSamplesD6Chunk215_component2 compactSamplesD6Chunk215_component3

def compactSamplesD6Chunk216 : List (CompactSampleData 6) := [
  ⟨⟨![8555, 9826, 10461, 11059, 11773, 13126], 18⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩,
  ⟨⟨![10588, 11828, 12867, 13202, 14202, 16513], 22⟩, ⟨⟨4840000000, 5020000000⟩, ⟨5075555560, 5146666644⟩, ⟨4839999996, 4780000000⟩, ⟨4800000000, 4720000014⟩⟩⟩]

theorem compactSamplesD6Chunk216_component0_pos : compactSamplesD6Chunk216.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk216_component0_neg : compactSamplesD6Chunk216.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk216_component0 : compactSamplesD6Chunk216.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk216_component0_pos compactSamplesD6Chunk216_component0_neg

theorem compactSamplesD6Chunk216_component1_pos : compactSamplesD6Chunk216.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk216_component1_neg : compactSamplesD6Chunk216.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk216_component1 : compactSamplesD6Chunk216.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk216_component1_pos compactSamplesD6Chunk216_component1_neg

theorem compactSamplesD6Chunk216_component2_pos : compactSamplesD6Chunk216.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk216_component2_neg : compactSamplesD6Chunk216.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk216_component2 : compactSamplesD6Chunk216.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk216_component2_pos compactSamplesD6Chunk216_component2_neg

theorem compactSamplesD6Chunk216_component3_pos : compactSamplesD6Chunk216.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk216_component3_neg : compactSamplesD6Chunk216.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk216_component3 : compactSamplesD6Chunk216.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk216_component3_pos compactSamplesD6Chunk216_component3_neg

theorem compactSamplesD6Chunk216_checked : compactSamplesD6Chunk216.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk216_component0 compactSamplesD6Chunk216_component1 compactSamplesD6Chunk216_component2 compactSamplesD6Chunk216_component3

end Goldbach.DS6.Finite
