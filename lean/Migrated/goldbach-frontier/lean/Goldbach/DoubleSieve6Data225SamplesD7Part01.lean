import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk001 : List (CompactSampleData 7) := [
  ⟨⟨![13540, 13716, 13804, 13980, 14024, 14046, 14090], 27⟩, ⟨⟨34040000000, 34440000000⟩, ⟨35346666648, 36057777658⟩, ⟨34720000000, 34720000000⟩, ⟨34720000000, 33724444642⟩⟩⟩]

theorem compactSamplesD7Chunk001_component0_pos : compactSamplesD7Chunk001.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk001_component0_neg : compactSamplesD7Chunk001.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk001_component0 : compactSamplesD7Chunk001.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk001_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk001_component0_neg)

theorem compactSamplesD7Chunk001_component1_pos : compactSamplesD7Chunk001.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk001_component1_neg : compactSamplesD7Chunk001.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk001_component1 : compactSamplesD7Chunk001.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk001_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk001_component1_neg)

theorem compactSamplesD7Chunk001_component2_pos : compactSamplesD7Chunk001.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk001_component2_neg : compactSamplesD7Chunk001.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk001_component2 : compactSamplesD7Chunk001.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk001_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk001_component2_neg)

theorem compactSamplesD7Chunk001_component3_pos : compactSamplesD7Chunk001.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk001_component3_neg : compactSamplesD7Chunk001.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk001_component3 : compactSamplesD7Chunk001.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk001_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk001_component3_neg)

theorem compactSamplesD7Chunk001_checked : compactSamplesD7Chunk001.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk001_component0 compactSamplesD7Chunk001_component1 compactSamplesD7Chunk001_component2 compactSamplesD7Chunk001_component3

def compactSamplesD7Chunk002 : List (CompactSampleData 7) := [
  ⟨⟨![12436, 12612, 12700, 12876, 13096, 13118, 13162], 25⟩, ⟨⟨34080000000, 34440000000⟩, ⟨35386666648, 36057777658⟩, ⟨34720000000, 34690000000⟩, ⟨34720000000, 33720000198⟩⟩⟩]

theorem compactSamplesD7Chunk002_component0_pos : compactSamplesD7Chunk002.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk002_component0_neg : compactSamplesD7Chunk002.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk002_component0 : compactSamplesD7Chunk002.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk002_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk002_component0_neg)

theorem compactSamplesD7Chunk002_component1_pos : compactSamplesD7Chunk002.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk002_component1_neg : compactSamplesD7Chunk002.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk002_component1 : compactSamplesD7Chunk002.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk002_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk002_component1_neg)

theorem compactSamplesD7Chunk002_component2_pos : compactSamplesD7Chunk002.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk002_component2_neg : compactSamplesD7Chunk002.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk002_component2 : compactSamplesD7Chunk002.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk002_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk002_component2_neg)

theorem compactSamplesD7Chunk002_component3_pos : compactSamplesD7Chunk002.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk002_component3_neg : compactSamplesD7Chunk002.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk002_component3 : compactSamplesD7Chunk002.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk002_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk002_component3_neg)

theorem compactSamplesD7Chunk002_checked : compactSamplesD7Chunk002.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk002_component0 compactSamplesD7Chunk002_component1 compactSamplesD7Chunk002_component2 compactSamplesD7Chunk002_component3

end Goldbach.DS6.Finite
