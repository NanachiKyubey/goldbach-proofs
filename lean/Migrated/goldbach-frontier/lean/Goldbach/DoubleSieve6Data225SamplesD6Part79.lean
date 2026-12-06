import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk157 : List (CompactSampleData 6) := [
  ⟨⟨![10514, 11703, 12010, 12775, 15993, 16205], 22⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7102222254⟩⟩⟩,
  ⟨⟨![18685, 20642, 21224, 23396, 26907, 29546], 39⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7206666666, 7180000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

theorem compactSamplesD6Chunk157_component0_pos : compactSamplesD6Chunk157.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk157_component0_neg : compactSamplesD6Chunk157.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk157_component0 : compactSamplesD6Chunk157.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk157_component0_pos compactSamplesD6Chunk157_component0_neg

theorem compactSamplesD6Chunk157_component1_pos : compactSamplesD6Chunk157.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk157_component1_neg : compactSamplesD6Chunk157.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk157_component1 : compactSamplesD6Chunk157.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk157_component1_pos compactSamplesD6Chunk157_component1_neg

theorem compactSamplesD6Chunk157_component2_pos : compactSamplesD6Chunk157.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk157_component2_neg : compactSamplesD6Chunk157.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk157_component2 : compactSamplesD6Chunk157.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk157_component2_pos compactSamplesD6Chunk157_component2_neg

theorem compactSamplesD6Chunk157_component3_pos : compactSamplesD6Chunk157.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk157_component3_neg : compactSamplesD6Chunk157.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk157_component3 : compactSamplesD6Chunk157.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk157_component3_pos compactSamplesD6Chunk157_component3_neg

theorem compactSamplesD6Chunk157_checked : compactSamplesD6Chunk157.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk157_component0 compactSamplesD6Chunk157_component1 compactSamplesD6Chunk157_component2 compactSamplesD6Chunk157_component3

def compactSamplesD6Chunk158 : List (CompactSampleData 6) := [
  ⟨⟨![13241, 13866, 14516, 16104, 19505, 19968], 27⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7200000000, 7180000000⟩, ⟨7200000000, 7093333366⟩⟩⟩,
  ⟨⟨![13386, 14570, 15338, 17042, 18369, 22095], 28⟩, ⟨⟨7120000000, 7280000000⟩, ⟨7520000000, 7613333304⟩, ⟨7213333332, 7180000000⟩, ⟨7200000000, 7102222254⟩⟩⟩]

theorem compactSamplesD6Chunk158_component0_pos : compactSamplesD6Chunk158.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk158_component0_neg : compactSamplesD6Chunk158.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk158_component0 : compactSamplesD6Chunk158.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk158_component0_pos compactSamplesD6Chunk158_component0_neg

theorem compactSamplesD6Chunk158_component1_pos : compactSamplesD6Chunk158.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk158_component1_neg : compactSamplesD6Chunk158.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk158_component1 : compactSamplesD6Chunk158.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk158_component1_pos compactSamplesD6Chunk158_component1_neg

theorem compactSamplesD6Chunk158_component2_pos : compactSamplesD6Chunk158.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk158_component2_neg : compactSamplesD6Chunk158.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk158_component2 : compactSamplesD6Chunk158.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk158_component2_pos compactSamplesD6Chunk158_component2_neg

theorem compactSamplesD6Chunk158_component3_pos : compactSamplesD6Chunk158.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk158_component3_neg : compactSamplesD6Chunk158.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk158_component3 : compactSamplesD6Chunk158.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk158_component3_pos compactSamplesD6Chunk158_component3_neg

theorem compactSamplesD6Chunk158_checked : compactSamplesD6Chunk158.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk158_component0 compactSamplesD6Chunk158_component1 compactSamplesD6Chunk158_component2 compactSamplesD6Chunk158_component3

end Goldbach.DS6.Finite
