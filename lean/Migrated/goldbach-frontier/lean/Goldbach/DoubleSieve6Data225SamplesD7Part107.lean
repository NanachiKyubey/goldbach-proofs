import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk213 : List (CompactSampleData 7) := [
  ⟨⟨![11395, 11543, 11617, 11765, 12992, 13319, 13769], 24⟩, ⟨⟨29660000000, 29640000000⟩, ⟨30817777768, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28865317630⟩⟩⟩]

theorem compactSamplesD7Chunk213_component0_pos : compactSamplesD7Chunk213.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk213_component0_neg : compactSamplesD7Chunk213.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk213_component0 : compactSamplesD7Chunk213.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk213_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk213_component0_neg)

theorem compactSamplesD7Chunk213_component1_pos : compactSamplesD7Chunk213.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk213_component1_neg : compactSamplesD7Chunk213.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk213_component1 : compactSamplesD7Chunk213.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk213_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk213_component1_neg)

theorem compactSamplesD7Chunk213_component2_pos : compactSamplesD7Chunk213.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk213_component2_neg : compactSamplesD7Chunk213.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk213_component2 : compactSamplesD7Chunk213.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk213_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk213_component2_neg)

theorem compactSamplesD7Chunk213_component3_pos : compactSamplesD7Chunk213.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk213_component3_neg : compactSamplesD7Chunk213.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk213_component3 : compactSamplesD7Chunk213.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk213_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk213_component3_neg)

theorem compactSamplesD7Chunk213_checked : compactSamplesD7Chunk213.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk213_component0 compactSamplesD7Chunk213_component1 compactSamplesD7Chunk213_component2 compactSamplesD7Chunk213_component3

def compactSamplesD7Chunk214 : List (CompactSampleData 7) := [
  ⟨⟨![22028, 22153, 22366, 23263, 23646, 24844, 27300], 46⟩, ⟨⟨29620000000, 29640000000⟩, ⟨30813333320, 30955555450⟩, ⟨29760000000, 29620000000⟩, ⟨29760000000, 28868214458⟩⟩⟩]

theorem compactSamplesD7Chunk214_component0_pos : compactSamplesD7Chunk214.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk214_component0_neg : compactSamplesD7Chunk214.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk214_component0 : compactSamplesD7Chunk214.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk214_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk214_component0_neg)

theorem compactSamplesD7Chunk214_component1_pos : compactSamplesD7Chunk214.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk214_component1_neg : compactSamplesD7Chunk214.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk214_component1 : compactSamplesD7Chunk214.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk214_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk214_component1_neg)

theorem compactSamplesD7Chunk214_component2_pos : compactSamplesD7Chunk214.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk214_component2_neg : compactSamplesD7Chunk214.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk214_component2 : compactSamplesD7Chunk214.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk214_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk214_component2_neg)

theorem compactSamplesD7Chunk214_component3_pos : compactSamplesD7Chunk214.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk214_component3_neg : compactSamplesD7Chunk214.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk214_component3 : compactSamplesD7Chunk214.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk214_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk214_component3_neg)

theorem compactSamplesD7Chunk214_checked : compactSamplesD7Chunk214.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk214_component0 compactSamplesD7Chunk214_component1 compactSamplesD7Chunk214_component2 compactSamplesD7Chunk214_component3

end Goldbach.DS6.Finite
