import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD6Chunk145 : List (CompactSampleData 6) := [
  ⟨⟨![5493, 5882, 5891, 6244, 8036, 8054], 11⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7110000000⟩, ⟨7200000000, 7097777810⟩⟩⟩,
  ⟨⟨![9682, 10071, 10103, 10818, 13636, 14090], 19⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7206666666, 7110000000⟩, ⟨7200000000, 7093333366⟩⟩⟩]

theorem compactSamplesD6Chunk145_component0_pos : compactSamplesD6Chunk145.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk145_component0_neg : compactSamplesD6Chunk145.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk145_component0 : compactSamplesD6Chunk145.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk145_component0_pos compactSamplesD6Chunk145_component0_neg

theorem compactSamplesD6Chunk145_component1_pos : compactSamplesD6Chunk145.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk145_component1_neg : compactSamplesD6Chunk145.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk145_component1 : compactSamplesD6Chunk145.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk145_component1_pos compactSamplesD6Chunk145_component1_neg

theorem compactSamplesD6Chunk145_component2_pos : compactSamplesD6Chunk145.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk145_component2_neg : compactSamplesD6Chunk145.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk145_component2 : compactSamplesD6Chunk145.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk145_component2_pos compactSamplesD6Chunk145_component2_neg

theorem compactSamplesD6Chunk145_component3_pos : compactSamplesD6Chunk145.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk145_component3_neg : compactSamplesD6Chunk145.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk145_component3 : compactSamplesD6Chunk145.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk145_component3_pos compactSamplesD6Chunk145_component3_neg

theorem compactSamplesD6Chunk145_checked : compactSamplesD6Chunk145.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk145_component0 compactSamplesD6Chunk145_component1 compactSamplesD6Chunk145_component2 compactSamplesD6Chunk145_component3

def compactSamplesD6Chunk146 : List (CompactSampleData 6) := [
  ⟨⟨![12887, 13184, 13239, 14260, 18034, 18396], 25⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7200000000, 7110000000⟩, ⟨7200000000, 7088888922⟩⟩⟩,
  ⟨⟨![5196, 5242, 5288, 5706, 7029, 7539], 10⟩, ⟨⟨7160000000, 7280000000⟩, ⟨7520000000, 7617777748⟩, ⟨7213333332, 7110000000⟩, ⟨7200000000, 7097777810⟩⟩⟩]

theorem compactSamplesD6Chunk146_component0_pos : compactSamplesD6Chunk146.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD6Chunk146_component0_neg : compactSamplesD6Chunk146.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD6Chunk146_component0 : compactSamplesD6Chunk146.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk146_component0_pos compactSamplesD6Chunk146_component0_neg

theorem compactSamplesD6Chunk146_component1_pos : compactSamplesD6Chunk146.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD6Chunk146_component1_neg : compactSamplesD6Chunk146.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD6Chunk146_component1 : compactSamplesD6Chunk146.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk146_component1_pos compactSamplesD6Chunk146_component1_neg

theorem compactSamplesD6Chunk146_component2_pos : compactSamplesD6Chunk146.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD6Chunk146_component2_neg : compactSamplesD6Chunk146.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD6Chunk146_component2 : compactSamplesD6Chunk146.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk146_component2_pos compactSamplesD6Chunk146_component2_neg

theorem compactSamplesD6Chunk146_component3_pos : compactSamplesD6Chunk146.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD6Chunk146_component3_neg : compactSamplesD6Chunk146.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD6Chunk146_component3 : compactSamplesD6Chunk146.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD6Chunk146_component3_pos compactSamplesD6Chunk146_component3_neg

theorem compactSamplesD6Chunk146_checked : compactSamplesD6Chunk146.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD6Chunk146_component0 compactSamplesD6Chunk146_component1 compactSamplesD6Chunk146_component2 compactSamplesD6Chunk146_component3

end Goldbach.DS6.Finite
