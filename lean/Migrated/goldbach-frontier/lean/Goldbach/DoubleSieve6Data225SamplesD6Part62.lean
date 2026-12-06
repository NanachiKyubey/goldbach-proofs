import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk123 : List (CompactSampleData 6) := [
  ⟨⟨![3271, 3294, 3916, 4342, 4388, 5989], 7⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7213333332, 7160000000⟩, ⟨7200000000, 7094365110⟩⟩⟩,
  ⟨⟨![8008, 8225, 9390, 10025, 10265, 15287], 17⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7604444416⟩, ⟨7219999998, 7160000000⟩, ⟨7200000000, 7098809554⟩⟩⟩]

theorem compactSamplesD6Chunk123_component0_pos : compactSamplesD6Chunk123.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk123_component0_neg : compactSamplesD6Chunk123.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk123_component0 : compactSamplesD6Chunk123.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk123_component0_pos compactSamplesD6Chunk123_component0_neg

theorem compactSamplesD6Chunk123_component1_pos : compactSamplesD6Chunk123.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk123_component1_neg : compactSamplesD6Chunk123.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk123_component1 : compactSamplesD6Chunk123.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk123_component1_pos compactSamplesD6Chunk123_component1_neg

theorem compactSamplesD6Chunk123_component2_pos : compactSamplesD6Chunk123.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk123_component2_neg : compactSamplesD6Chunk123.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk123_component2 : compactSamplesD6Chunk123.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk123_component2_pos compactSamplesD6Chunk123_component2_neg

theorem compactSamplesD6Chunk123_component3_pos : compactSamplesD6Chunk123.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk123_component3_neg : compactSamplesD6Chunk123.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk123_component3 : compactSamplesD6Chunk123.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk123_component3_pos compactSamplesD6Chunk123_component3_neg

theorem compactSamplesD6Chunk123_checked : compactSamplesD6Chunk123.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk123_component0 compactSamplesD6Chunk123_component1 compactSamplesD6Chunk123_component2 compactSamplesD6Chunk123_component3

def compactSamplesD6Chunk124 : List (CompactSampleData 6) := [
  ⟨⟨![4245, 4268, 5048, 5553, 5645, 7641], 9⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7213333332, 7140000000⟩, ⟨7200000000, 7098293682⟩⟩⟩,
  ⟨⟨![8105, 8276, 9362, 10081, 10395, 14981], 17⟩, ⟨⟨7180000000, 7280000000⟩, ⟨7520000000, 7608888860⟩, ⟨7219999998, 7140000000⟩, ⟨7200000000, 7102738126⟩⟩⟩]

theorem compactSamplesD6Chunk124_component0_pos : compactSamplesD6Chunk124.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk124_component0_neg : compactSamplesD6Chunk124.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk124_component0 : compactSamplesD6Chunk124.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk124_component0_pos compactSamplesD6Chunk124_component0_neg

theorem compactSamplesD6Chunk124_component1_pos : compactSamplesD6Chunk124.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk124_component1_neg : compactSamplesD6Chunk124.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk124_component1 : compactSamplesD6Chunk124.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk124_component1_pos compactSamplesD6Chunk124_component1_neg

theorem compactSamplesD6Chunk124_component2_pos : compactSamplesD6Chunk124.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk124_component2_neg : compactSamplesD6Chunk124.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk124_component2 : compactSamplesD6Chunk124.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk124_component2_pos compactSamplesD6Chunk124_component2_neg

theorem compactSamplesD6Chunk124_component3_pos : compactSamplesD6Chunk124.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk124_component3_neg : compactSamplesD6Chunk124.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk124_component3 : compactSamplesD6Chunk124.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk124_component3_pos compactSamplesD6Chunk124_component3_neg

theorem compactSamplesD6Chunk124_checked : compactSamplesD6Chunk124.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk124_component0 compactSamplesD6Chunk124_component1 compactSamplesD6Chunk124_component2 compactSamplesD6Chunk124_component3

end Goldbach.DS6.Finite
