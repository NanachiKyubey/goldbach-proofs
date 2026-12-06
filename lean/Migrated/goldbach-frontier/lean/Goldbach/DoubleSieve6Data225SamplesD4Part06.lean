import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD4Chunk021 : List (CompactSampleData 4) := [
  ⟨⟨![3136, 3312, 3800, 4152], 4⟩, ⟨⟨140000000, 140000000⟩, ⟨57777774, 53333336⟩, ⟨0, 0⟩, ⟨11111112, 7039682⟩⟩⟩,
  ⟨⟨![3544, 5326, 5716, 7014], 6⟩, ⟨⟨100000000, 100000000⟩, ⟨48888888, 48888890⟩, ⟨0, 0⟩, ⟨7404762, 2222222⟩⟩⟩,
  ⟨⟨![3544, 4388, 5716, 7952], 6⟩, ⟨⟨100000000, 100000000⟩, ⟨46666666, 48888890⟩, ⟨0, 0⟩, ⟨8515874, 4444444⟩⟩⟩,
  ⟨⟨![2375, 2449, 3786, 5790], 4⟩, ⟨⟨80000000, 80000000⟩, ⟨44444444, 48888890⟩, ⟨0, 0⟩, ⟨8142858, 0⟩⟩⟩]

theorem compactSamplesD4Chunk021_component0_pos : compactSamplesD4Chunk021.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk021_component0_neg : compactSamplesD4Chunk021.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk021_component0 : compactSamplesD4Chunk021.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk021_component0_pos compactSamplesD4Chunk021_component0_neg

theorem compactSamplesD4Chunk021_component1_pos : compactSamplesD4Chunk021.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk021_component1_neg : compactSamplesD4Chunk021.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk021_component1 : compactSamplesD4Chunk021.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk021_component1_pos compactSamplesD4Chunk021_component1_neg

theorem compactSamplesD4Chunk021_component2_pos : compactSamplesD4Chunk021.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk021_component2_neg : compactSamplesD4Chunk021.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk021_component2 : compactSamplesD4Chunk021.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk021_component2_pos compactSamplesD4Chunk021_component2_neg

theorem compactSamplesD4Chunk021_component3_pos : compactSamplesD4Chunk021.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk021_component3_neg : compactSamplesD4Chunk021.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk021_component3 : compactSamplesD4Chunk021.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk021_component3_pos compactSamplesD4Chunk021_component3_neg

theorem compactSamplesD4Chunk021_checked : compactSamplesD4Chunk021.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk021_component0 compactSamplesD4Chunk021_component1 compactSamplesD4Chunk021_component2 compactSamplesD4Chunk021_component3

def compactSamplesD4Chunk022 : List (CompactSampleData 4) := [
  ⟨⟨![4936, 6616, 8100, 9148], 8⟩, ⟨⟨120000000, 120000000⟩, ⟨51111110, 48888890⟩, ⟨0, 0⟩, ⟨7777778, 6666666⟩⟩⟩,
  ⟨⟨![5720, 6490, 9028, 11162], 9⟩, ⟨⟨120000000, 120000000⟩, ⟨48888888, 48888890⟩, ⟨0, 0⟩, ⟨8888890, 8888888⟩⟩⟩,
  ⟨⟨![2301, 2375, 3786, 5938], 4⟩, ⟨⟨80000000, 80000000⟩, ⟨44444444, 44444446⟩, ⟨0, 0⟩, ⟨3698414, 0⟩⟩⟩,
  ⟨⟨![2394, 2784, 4546, 4676], 4⟩, ⟨⟨120000000, 120000000⟩, ⟨44444444, 44444444⟩, ⟨0, 0⟩, ⟨8888888, 8888888⟩⟩⟩]

theorem compactSamplesD4Chunk022_component0_pos : compactSamplesD4Chunk022.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk022_component0_neg : compactSamplesD4Chunk022.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk022_component0 : compactSamplesD4Chunk022.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk022_component0_pos compactSamplesD4Chunk022_component0_neg

theorem compactSamplesD4Chunk022_component1_pos : compactSamplesD4Chunk022.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk022_component1_neg : compactSamplesD4Chunk022.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk022_component1 : compactSamplesD4Chunk022.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk022_component1_pos compactSamplesD4Chunk022_component1_neg

theorem compactSamplesD4Chunk022_component2_pos : compactSamplesD4Chunk022.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk022_component2_neg : compactSamplesD4Chunk022.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk022_component2 : compactSamplesD4Chunk022.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk022_component2_pos compactSamplesD4Chunk022_component2_neg

theorem compactSamplesD4Chunk022_component3_pos : compactSamplesD4Chunk022.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk022_component3_neg : compactSamplesD4Chunk022.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk022_component3 : compactSamplesD4Chunk022.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk022_component3_pos compactSamplesD4Chunk022_component3_neg

theorem compactSamplesD4Chunk022_checked : compactSamplesD4Chunk022.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk022_component0 compactSamplesD4Chunk022_component1 compactSamplesD4Chunk022_component2 compactSamplesD4Chunk022_component3

def compactSamplesD4Chunk023 : List (CompactSampleData 4) := [
  ⟨⟨![2394, 2524, 4546, 4936], 4⟩, ⟨⟨120000000, 120000000⟩, ⟨44444444, 44444444⟩, ⟨0, 0⟩, ⟨8888888, 8888888⟩⟩⟩,
  ⟨⟨![2338, 3823, 3897, 4342], 4⟩, ⟨⟨100000000, 100000000⟩, ⟨42222220, 48888892⟩, ⟨0, 0⟩, ⟨9253970, 2595238⟩⟩⟩,
  ⟨⟨![3544, 5716, 6017, 6323], 6⟩, ⟨⟨120000000, 120000000⟩, ⟨44444442, 48888892⟩, ⟨0, 0⟩, ⟨9626986, 5190476⟩⟩⟩,
  ⟨⟨![4926, 7822, 7924, 8128], 8⟩, ⟨⟨140000000, 140000000⟩, ⟨46666664, 48888892⟩, ⟨0, 0⟩, ⟨10000002, 7785714⟩⟩⟩]

theorem compactSamplesD4Chunk023_component0_pos : compactSamplesD4Chunk023.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk023_component0_neg : compactSamplesD4Chunk023.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk023_component0 : compactSamplesD4Chunk023.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk023_component0_pos compactSamplesD4Chunk023_component0_neg

theorem compactSamplesD4Chunk023_component1_pos : compactSamplesD4Chunk023.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk023_component1_neg : compactSamplesD4Chunk023.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk023_component1 : compactSamplesD4Chunk023.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk023_component1_pos compactSamplesD4Chunk023_component1_neg

theorem compactSamplesD4Chunk023_component2_pos : compactSamplesD4Chunk023.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk023_component2_neg : compactSamplesD4Chunk023.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk023_component2 : compactSamplesD4Chunk023.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk023_component2_pos compactSamplesD4Chunk023_component2_neg

theorem compactSamplesD4Chunk023_component3_pos : compactSamplesD4Chunk023.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk023_component3_neg : compactSamplesD4Chunk023.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk023_component3 : compactSamplesD4Chunk023.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk023_component3_pos compactSamplesD4Chunk023_component3_neg

theorem compactSamplesD4Chunk023_checked : compactSamplesD4Chunk023.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk023_component0 compactSamplesD4Chunk023_component1 compactSamplesD4Chunk023_component2 compactSamplesD4Chunk023_component3

def compactSamplesD4Chunk024 : List (CompactSampleData 4) := [
  ⟨⟨![2338, 3749, 3823, 4490], 4⟩, ⟨⟨100000000, 100000000⟩, ⟨39999998, 44444446⟩, ⟨0, 0⟩, ⟨10365080, 2595238⟩⟩⟩]

theorem compactSamplesD4Chunk024_component0_pos : compactSamplesD4Chunk024.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk024_component0_neg : compactSamplesD4Chunk024.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk024_component0 : compactSamplesD4Chunk024.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk024_component0_pos compactSamplesD4Chunk024_component0_neg

theorem compactSamplesD4Chunk024_component1_pos : compactSamplesD4Chunk024.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk024_component1_neg : compactSamplesD4Chunk024.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk024_component1 : compactSamplesD4Chunk024.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk024_component1_pos compactSamplesD4Chunk024_component1_neg

theorem compactSamplesD4Chunk024_component2_pos : compactSamplesD4Chunk024.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk024_component2_neg : compactSamplesD4Chunk024.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk024_component2 : compactSamplesD4Chunk024.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk024_component2_pos compactSamplesD4Chunk024_component2_neg

theorem compactSamplesD4Chunk024_component3_pos : compactSamplesD4Chunk024.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk024_component3_neg : compactSamplesD4Chunk024.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk024_component3 : compactSamplesD4Chunk024.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk024_component3_pos compactSamplesD4Chunk024_component3_neg

theorem compactSamplesD4Chunk024_checked : compactSamplesD4Chunk024.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk024_component0 compactSamplesD4Chunk024_component1 compactSamplesD4Chunk024_component2 compactSamplesD4Chunk024_component3

end Goldbach.DS6.Finite
