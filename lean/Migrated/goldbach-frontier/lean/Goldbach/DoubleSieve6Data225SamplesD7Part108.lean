import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk215 : List (CompactSampleData 7) := [
  ⟨⟨![17519, 17658, 17899, 19040, 19326, 20060, 21698], 37⟩, ⟨⟨29660000000, 29640000000⟩, ⟨30844444432, 30955555450⟩, ⟨29760000000, 29590000000⟩, ⟨29760000000, 28863770014⟩⟩⟩]

theorem compactSamplesD7Chunk215_component0_pos : compactSamplesD7Chunk215.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk215_component0_neg : compactSamplesD7Chunk215.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk215_component0 : compactSamplesD7Chunk215.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk215_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk215_component0_neg)

theorem compactSamplesD7Chunk215_component1_pos : compactSamplesD7Chunk215.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk215_component1_neg : compactSamplesD7Chunk215.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk215_component1 : compactSamplesD7Chunk215.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk215_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk215_component1_neg)

theorem compactSamplesD7Chunk215_component2_pos : compactSamplesD7Chunk215.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk215_component2_neg : compactSamplesD7Chunk215.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk215_component2 : compactSamplesD7Chunk215.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk215_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk215_component2_neg)

theorem compactSamplesD7Chunk215_component3_pos : compactSamplesD7Chunk215.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk215_component3_neg : compactSamplesD7Chunk215.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk215_component3 : compactSamplesD7Chunk215.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk215_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk215_component3_neg)

theorem compactSamplesD7Chunk215_checked : compactSamplesD7Chunk215.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk215_component0 compactSamplesD7Chunk215_component1 compactSamplesD7Chunk215_component2 compactSamplesD7Chunk215_component3

def compactSamplesD7Chunk216 : List (CompactSampleData 7) := [
  ⟨⟨![15223, 15466, 15679, 16054, 16341, 17288, 19149], 32⟩, ⟨⟨29660000000, 29640000000⟩, ⟨30853333320, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28863254142⟩⟩⟩]

theorem compactSamplesD7Chunk216_component0_pos : compactSamplesD7Chunk216.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk216_component0_neg : compactSamplesD7Chunk216.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk216_component0 : compactSamplesD7Chunk216.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk216_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk216_component0_neg)

theorem compactSamplesD7Chunk216_component1_pos : compactSamplesD7Chunk216.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk216_component1_neg : compactSamplesD7Chunk216.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk216_component1 : compactSamplesD7Chunk216.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk216_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk216_component1_neg)

theorem compactSamplesD7Chunk216_component2_pos : compactSamplesD7Chunk216.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk216_component2_neg : compactSamplesD7Chunk216.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk216_component2 : compactSamplesD7Chunk216.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk216_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk216_component2_neg)

theorem compactSamplesD7Chunk216_component3_pos : compactSamplesD7Chunk216.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk216_component3_neg : compactSamplesD7Chunk216.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk216_component3 : compactSamplesD7Chunk216.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk216_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk216_component3_neg)

theorem compactSamplesD7Chunk216_checked : compactSamplesD7Chunk216.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk216_component0 compactSamplesD7Chunk216_component1 compactSamplesD7Chunk216_component2 compactSamplesD7Chunk216_component3

end Goldbach.DS6.Finite
