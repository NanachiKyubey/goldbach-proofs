import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk027 : List (CompactSampleData 6) := [
  ⟨⟨![8602, 8896, 9058, 9551, 9858, 18835], 18⟩, ⟨⟨11930000000, 11930000000⟩, ⟨12457777772, 12511111072⟩, ⟨12000000000, 11940000000⟩, ⟨12002222222, 11740000072⟩⟩⟩,
  ⟨⟨![9692, 9773, 9935, 10752, 11078, 20770], 20⟩, ⟨⟨11930000000, 11930000000⟩, ⟨12457777772, 12511111072⟩, ⟨12000000000, 11910000000⟩, ⟨12002222222, 11751111184⟩⟩⟩]

theorem compactSamplesD6Chunk027_component0_pos : compactSamplesD6Chunk027.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk027_component0_neg : compactSamplesD6Chunk027.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk027_component0 : compactSamplesD6Chunk027.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk027_component0_pos compactSamplesD6Chunk027_component0_neg

theorem compactSamplesD6Chunk027_component1_pos : compactSamplesD6Chunk027.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk027_component1_neg : compactSamplesD6Chunk027.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk027_component1 : compactSamplesD6Chunk027.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk027_component1_pos compactSamplesD6Chunk027_component1_neg

theorem compactSamplesD6Chunk027_component2_pos : compactSamplesD6Chunk027.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk027_component2_neg : compactSamplesD6Chunk027.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk027_component2 : compactSamplesD6Chunk027.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk027_component2_pos compactSamplesD6Chunk027_component2_neg

theorem compactSamplesD6Chunk027_component3_pos : compactSamplesD6Chunk027.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk027_component3_neg : compactSamplesD6Chunk027.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk027_component3 : compactSamplesD6Chunk027.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk027_component3_pos compactSamplesD6Chunk027_component3_neg

theorem compactSamplesD6Chunk027_checked : compactSamplesD6Chunk027.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk027_component0 compactSamplesD6Chunk027_component1 compactSamplesD6Chunk027_component2 compactSamplesD6Chunk027_component3

def compactSamplesD6Chunk028 : List (CompactSampleData 6) := [
  ⟨⟨![10119, 10332, 10619, 11031, 11440, 22059], 21⟩, ⟨⟨11930000000, 11930000000⟩, ⟨12457777772, 12511111072⟩, ⟨12000000000, 11970000000⟩, ⟨12002222222, 11728888960⟩⟩⟩,
  ⟨⟨![11165, 11378, 11503, 11915, 12528, 24311], 23⟩, ⟨⟨11930000000, 11930000000⟩, ⟨12457777772, 12511111072⟩, ⟨12000000000, 12000000000⟩, ⟨12002222222, 11717777848⟩⟩⟩]

theorem compactSamplesD6Chunk028_component0_pos : compactSamplesD6Chunk028.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk028_component0_neg : compactSamplesD6Chunk028.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk028_component0 : compactSamplesD6Chunk028.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk028_component0_pos compactSamplesD6Chunk028_component0_neg

theorem compactSamplesD6Chunk028_component1_pos : compactSamplesD6Chunk028.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk028_component1_neg : compactSamplesD6Chunk028.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk028_component1 : compactSamplesD6Chunk028.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk028_component1_pos compactSamplesD6Chunk028_component1_neg

theorem compactSamplesD6Chunk028_component2_pos : compactSamplesD6Chunk028.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk028_component2_neg : compactSamplesD6Chunk028.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk028_component2 : compactSamplesD6Chunk028.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk028_component2_pos compactSamplesD6Chunk028_component2_neg

theorem compactSamplesD6Chunk028_component3_pos : compactSamplesD6Chunk028.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk028_component3_neg : compactSamplesD6Chunk028.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk028_component3 : compactSamplesD6Chunk028.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk028_component3_pos compactSamplesD6Chunk028_component3_neg

theorem compactSamplesD6Chunk028_checked : compactSamplesD6Chunk028.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk028_component0 compactSamplesD6Chunk028_component1 compactSamplesD6Chunk028_component2 compactSamplesD6Chunk028_component3

end Goldbach.DS6.Finite
