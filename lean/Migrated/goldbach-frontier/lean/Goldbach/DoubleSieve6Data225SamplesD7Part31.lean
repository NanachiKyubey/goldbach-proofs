import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk061 : List (CompactSampleData 7) := [
  ⟨⟨![23628, 23769, 24353, 25074, 25715, 26245, 27616], 49⟩, ⟨⟨34480000000, 34440000000⟩, ⟨35786666648, 36057777658⟩, ⟨34720000000, 34390000000⟩, ⟨34720000000, 33675555758⟩⟩⟩]

theorem compactSamplesD7Chunk061_component0_pos : compactSamplesD7Chunk061.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk061_component0_neg : compactSamplesD7Chunk061.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk061_component0 : compactSamplesD7Chunk061.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk061_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk061_component0_neg)

theorem compactSamplesD7Chunk061_component1_pos : compactSamplesD7Chunk061.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk061_component1_neg : compactSamplesD7Chunk061.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk061_component1 : compactSamplesD7Chunk061.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk061_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk061_component1_neg)

theorem compactSamplesD7Chunk061_component2_pos : compactSamplesD7Chunk061.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk061_component2_neg : compactSamplesD7Chunk061.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk061_component2 : compactSamplesD7Chunk061.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk061_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk061_component2_neg)

theorem compactSamplesD7Chunk061_component3_pos : compactSamplesD7Chunk061.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk061_component3_neg : compactSamplesD7Chunk061.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk061_component3 : compactSamplesD7Chunk061.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk061_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk061_component3_neg)

theorem compactSamplesD7Chunk061_checked : compactSamplesD7Chunk061.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk061_component0 compactSamplesD7Chunk061_component1 compactSamplesD7Chunk061_component2 compactSamplesD7Chunk061_component3

def compactSamplesD7Chunk062 : List (CompactSampleData 7) := [
  ⟨⟨![14307, 14438, 15060, 15230, 15908, 16157, 16900], 30⟩, ⟨⟨34520000000, 34440000000⟩, ⟨35826666648, 36057777658⟩, ⟨34720000000, 34360000000⟩, ⟨34720000000, 33671111314⟩⟩⟩]

theorem compactSamplesD7Chunk062_component0_pos : compactSamplesD7Chunk062.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk062_component0_neg : compactSamplesD7Chunk062.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk062_component0 : compactSamplesD7Chunk062.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk062_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk062_component0_neg)

theorem compactSamplesD7Chunk062_component1_pos : compactSamplesD7Chunk062.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk062_component1_neg : compactSamplesD7Chunk062.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk062_component1 : compactSamplesD7Chunk062.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk062_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk062_component1_neg)

theorem compactSamplesD7Chunk062_component2_pos : compactSamplesD7Chunk062.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk062_component2_neg : compactSamplesD7Chunk062.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk062_component2 : compactSamplesD7Chunk062.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk062_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk062_component2_neg)

theorem compactSamplesD7Chunk062_component3_pos : compactSamplesD7Chunk062.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk062_component3_neg : compactSamplesD7Chunk062.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk062_component3 : compactSamplesD7Chunk062.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk062_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk062_component3_neg)

theorem compactSamplesD7Chunk062_checked : compactSamplesD7Chunk062.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk062_component0 compactSamplesD7Chunk062_component1 compactSamplesD7Chunk062_component2 compactSamplesD7Chunk062_component3

end Goldbach.DS6.Finite
