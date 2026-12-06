import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk133 : List (CompactSampleData 7) := [
  ⟨⟨![14946, 15650, 16096, 16527, 16852, 16907, 18222], 32⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30724444432, 30955555450⟩, ⟨29760000000, 29550000000⟩, ⟨29760000000, 28878650962⟩⟩⟩]

theorem compactSamplesD7Chunk133_component0_pos : compactSamplesD7Chunk133.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk133_component0_neg : compactSamplesD7Chunk133.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk133_component0 : compactSamplesD7Chunk133.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk133_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk133_component0_neg)

theorem compactSamplesD7Chunk133_component1_pos : compactSamplesD7Chunk133.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk133_component1_neg : compactSamplesD7Chunk133.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk133_component1 : compactSamplesD7Chunk133.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk133_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk133_component1_neg)

theorem compactSamplesD7Chunk133_component2_pos : compactSamplesD7Chunk133.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk133_component2_neg : compactSamplesD7Chunk133.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk133_component2 : compactSamplesD7Chunk133.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk133_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk133_component2_neg)

theorem compactSamplesD7Chunk133_component3_pos : compactSamplesD7Chunk133.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk133_component3_neg : compactSamplesD7Chunk133.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk133_component3 : compactSamplesD7Chunk133.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk133_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk133_component3_neg)

theorem compactSamplesD7Chunk133_checked : compactSamplesD7Chunk133.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk133_component0 compactSamplesD7Chunk133_component1 compactSamplesD7Chunk133_component2 compactSamplesD7Chunk133_component3

def compactSamplesD7Chunk134 : List (CompactSampleData 7) := [
  ⟨⟨![13541, 14327, 14689, 14870, 15167, 15252, 16554], 29⟩, ⟨⟨29640000000, 29640000000⟩, ⟨30733333320, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28878135090⟩⟩⟩]

theorem compactSamplesD7Chunk134_component0_pos : compactSamplesD7Chunk134.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk134_component0_neg : compactSamplesD7Chunk134.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk134_component0 : compactSamplesD7Chunk134.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk134_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk134_component0_neg)

theorem compactSamplesD7Chunk134_component1_pos : compactSamplesD7Chunk134.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk134_component1_neg : compactSamplesD7Chunk134.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk134_component1 : compactSamplesD7Chunk134.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk134_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk134_component1_neg)

theorem compactSamplesD7Chunk134_component2_pos : compactSamplesD7Chunk134.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk134_component2_neg : compactSamplesD7Chunk134.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk134_component2 : compactSamplesD7Chunk134.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk134_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk134_component2_neg)

theorem compactSamplesD7Chunk134_component3_pos : compactSamplesD7Chunk134.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk134_component3_neg : compactSamplesD7Chunk134.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk134_component3 : compactSamplesD7Chunk134.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk134_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk134_component3_neg)

theorem compactSamplesD7Chunk134_checked : compactSamplesD7Chunk134.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk134_component0 compactSamplesD7Chunk134_component1 compactSamplesD7Chunk134_component2 compactSamplesD7Chunk134_component3

end Goldbach.DS6.Finite
