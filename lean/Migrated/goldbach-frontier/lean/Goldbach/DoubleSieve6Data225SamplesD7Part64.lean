import Goldbach.DoubleSieve6Data225SampleSplit

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD7Chunk127 : List (CompactSampleData 7) := [
  ⟨⟨![7915, 8472, 8490, 8508, 9083, 9092, 9640], 17⟩, ⟨⟨29600000000, 29640000000⟩, ⟨30675555544, 30955555450⟩, ⟨29760000000, 29560000000⟩, ⟨29760000000, 28884127150⟩⟩⟩]

theorem compactSamplesD7Chunk127_component0_pos : compactSamplesD7Chunk127.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk127_component0_neg : compactSamplesD7Chunk127.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk127_component0 : compactSamplesD7Chunk127.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk127_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk127_component0_neg)

theorem compactSamplesD7Chunk127_component1_pos : compactSamplesD7Chunk127.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk127_component1_neg : compactSamplesD7Chunk127.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk127_component1 : compactSamplesD7Chunk127.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk127_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk127_component1_neg)

theorem compactSamplesD7Chunk127_component2_pos : compactSamplesD7Chunk127.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk127_component2_neg : compactSamplesD7Chunk127.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk127_component2 : compactSamplesD7Chunk127.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk127_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk127_component2_neg)

theorem compactSamplesD7Chunk127_component3_pos : compactSamplesD7Chunk127.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk127_component3_neg : compactSamplesD7Chunk127.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk127_component3 : compactSamplesD7Chunk127.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk127_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk127_component3_neg)

theorem compactSamplesD7Chunk127_checked : compactSamplesD7Chunk127.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk127_component0 compactSamplesD7Chunk127_component1 compactSamplesD7Chunk127_component2 compactSamplesD7Chunk127_component3

def compactSamplesD7Chunk128 : List (CompactSampleData 7) := [
  ⟨⟨![11716, 12184, 12718, 12770, 13183, 13215, 14214], 25⟩, ⟨⟨29560000000, 29640000000⟩, ⟨30653333320, 30955555450⟩, ⟨29760000000, 29600000000⟩, ⟨29760000000, 28888055722⟩⟩⟩]

theorem compactSamplesD7Chunk128_component0_pos : compactSamplesD7Chunk128.all (·.checkSplitLane 0 true) = true := by decide +kernel

theorem compactSamplesD7Chunk128_component0_neg : compactSamplesD7Chunk128.all (·.checkSplitLane 0 false) = true := by decide +kernel

theorem compactSamplesD7Chunk128_component0 : compactSamplesD7Chunk128.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk128_component0_pos) (compactLaneCheck_of_split compactSamplesD7Chunk128_component0_neg)

theorem compactSamplesD7Chunk128_component1_pos : compactSamplesD7Chunk128.all (·.checkSplitLane 1 true) = true := by decide +kernel

theorem compactSamplesD7Chunk128_component1_neg : compactSamplesD7Chunk128.all (·.checkSplitLane 1 false) = true := by decide +kernel

theorem compactSamplesD7Chunk128_component1 : compactSamplesD7Chunk128.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk128_component1_pos) (compactLaneCheck_of_split compactSamplesD7Chunk128_component1_neg)

theorem compactSamplesD7Chunk128_component2_pos : compactSamplesD7Chunk128.all (·.checkSplitLane 2 true) = true := by decide +kernel

theorem compactSamplesD7Chunk128_component2_neg : compactSamplesD7Chunk128.all (·.checkSplitLane 2 false) = true := by decide +kernel

theorem compactSamplesD7Chunk128_component2 : compactSamplesD7Chunk128.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk128_component2_pos) (compactLaneCheck_of_split compactSamplesD7Chunk128_component2_neg)

theorem compactSamplesD7Chunk128_component3_pos : compactSamplesD7Chunk128.all (·.checkSplitLane 3 true) = true := by decide +kernel

theorem compactSamplesD7Chunk128_component3_neg : compactSamplesD7Chunk128.all (·.checkSplitLane 3 false) = true := by decide +kernel

theorem compactSamplesD7Chunk128_component3 : compactSamplesD7Chunk128.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes (compactLaneCheck_of_split compactSamplesD7Chunk128_component3_pos) (compactLaneCheck_of_split compactSamplesD7Chunk128_component3_neg)

theorem compactSamplesD7Chunk128_checked : compactSamplesD7Chunk128.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD7Chunk128_component0 compactSamplesD7Chunk128_component1 compactSamplesD7Chunk128_component2 compactSamplesD7Chunk128_component3

end Goldbach.DS6.Finite
