import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk281 : List (CompactSampleData 7) := [
  ⟨⟨![8412, 8532, 8592, 8712, 9862, 10285, 10405], 18⟩, ⟨⟨24830000000, 24890000000⟩, ⟨25768888888, 25853333242⟩, ⟨24833333330, 24720000000⟩, ⟨24800000000, 24063968382⟩⟩⟩]

theorem compactSamplesD7Chunk281_component0_pos : compactSamplesD7Chunk281.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk281_component0_neg : compactSamplesD7Chunk281.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk281_component0 : compactSamplesD7Chunk281.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk281_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk281_component0_neg)

theorem compactSamplesD7Chunk281_component1_pos : compactSamplesD7Chunk281.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk281_component1_neg : compactSamplesD7Chunk281.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk281_component1 : compactSamplesD7Chunk281.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk281_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk281_component1_neg)

theorem compactSamplesD7Chunk281_component2_pos : compactSamplesD7Chunk281.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk281_component2_neg : compactSamplesD7Chunk281.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk281_component2 : compactSamplesD7Chunk281.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk281_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk281_component2_neg)

theorem compactSamplesD7Chunk281_component3_pos : compactSamplesD7Chunk281.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk281_component3_neg : compactSamplesD7Chunk281.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk281_component3 : compactSamplesD7Chunk281.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk281_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk281_component3_neg)

theorem compactSamplesD7Chunk281_checked : compactSamplesD7Chunk281.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk281_component0 compactSamplesD7Chunk281_component1 compactSamplesD7Chunk281_component2 compactSamplesD7Chunk281_component3

def compactSamplesD7Chunk282 : List (CompactSampleData 7) := [
  ⟨⟨![6607, 6644, 6681, 6903, 6977, 7998, 8590], 14⟩, ⟨⟨24790000000, 24890000000⟩, ⟨25737777776, 25853333242⟩, ⟨24833333330, 24740000000⟩, ⟨24800000000, 24068928698⟩⟩⟩]

theorem compactSamplesD7Chunk282_component0_pos : compactSamplesD7Chunk282.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk282_component0_neg : compactSamplesD7Chunk282.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk282_component0 : compactSamplesD7Chunk282.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk282_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk282_component0_neg)

theorem compactSamplesD7Chunk282_component1_pos : compactSamplesD7Chunk282.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk282_component1_neg : compactSamplesD7Chunk282.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk282_component1 : compactSamplesD7Chunk282.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk282_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk282_component1_neg)

theorem compactSamplesD7Chunk282_component2_pos : compactSamplesD7Chunk282.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk282_component2_neg : compactSamplesD7Chunk282.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk282_component2 : compactSamplesD7Chunk282.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk282_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk282_component2_neg)

theorem compactSamplesD7Chunk282_component3_pos : compactSamplesD7Chunk282.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk282_component3_neg : compactSamplesD7Chunk282.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk282_component3 : compactSamplesD7Chunk282.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk282_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk282_component3_neg)

theorem compactSamplesD7Chunk282_checked : compactSamplesD7Chunk282.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk282_component0 compactSamplesD7Chunk282_component1 compactSamplesD7Chunk282_component2 compactSamplesD7Chunk282_component3

end Goldbach.DS6.Finite
