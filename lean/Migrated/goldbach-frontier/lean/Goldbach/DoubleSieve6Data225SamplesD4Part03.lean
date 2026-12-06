import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD4Chunk009 : List (CompactSampleData 4) := [
  ⟨⟨![2988, 4425, 5187, 9000], 6⟩, ⟨⟨550000000, 550000000⟩, ⟨555555554, 546666666⟩, ⟨480000000, 480000000⟩, ⟨484444444, 480000000⟩⟩⟩,
  ⟨⟨![4296, 5279, 6913, 12312], 8⟩, ⟨⟨530000000, 530000000⟩, ⟨551111112, 546666666⟩, ⟨480000000, 480000000⟩, ⟨480000000, 471111112⟩⟩⟩,
  ⟨⟨![2932, 3544, 4946, 10178], 6⟩, ⟨⟨530000000, 530000000⟩, ⟨551111112, 551111110⟩, ⟨480000000, 480000000⟩, ⟨480000000, 480000000⟩⟩⟩,
  ⟨⟨![5196, 6346, 7618, 16840], 10⟩, ⟨⟨530000000, 530000000⟩, ⟨551111112, 551111110⟩, ⟨480000000, 480000000⟩, ⟨480000000, 480000000⟩⟩⟩]

theorem compactSamplesD4Chunk009_component0_pos : compactSamplesD4Chunk009.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk009_component0_neg : compactSamplesD4Chunk009.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk009_component0 : compactSamplesD4Chunk009.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk009_component0_pos compactSamplesD4Chunk009_component0_neg

theorem compactSamplesD4Chunk009_component1_pos : compactSamplesD4Chunk009.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk009_component1_neg : compactSamplesD4Chunk009.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk009_component1 : compactSamplesD4Chunk009.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk009_component1_pos compactSamplesD4Chunk009_component1_neg

theorem compactSamplesD4Chunk009_component2_pos : compactSamplesD4Chunk009.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk009_component2_neg : compactSamplesD4Chunk009.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk009_component2 : compactSamplesD4Chunk009.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk009_component2_pos compactSamplesD4Chunk009_component2_neg

theorem compactSamplesD4Chunk009_component3_pos : compactSamplesD4Chunk009.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk009_component3_neg : compactSamplesD4Chunk009.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk009_component3 : compactSamplesD4Chunk009.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk009_component3_pos compactSamplesD4Chunk009_component3_neg

theorem compactSamplesD4Chunk009_checked : compactSamplesD4Chunk009.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk009_component0 compactSamplesD4Chunk009_component1 compactSamplesD4Chunk009_component2 compactSamplesD4Chunk009_component3

def compactSamplesD4Chunk010 : List (CompactSampleData 4) := [
  ⟨⟨![1916, 2410, 2470, 7604], 4⟩, ⟨⟨550000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨506666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩,
  ⟨⟨![3920, 4704, 5256, 14920], 8⟩, ⟨⟨550000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨506666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩,
  ⟨⟨![5242, 5975, 6277, 18506], 10⟩, ⟨⟨550000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨506666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩,
  ⟨⟨![2918, 3468, 3602, 11612], 6⟩, ⟨⟨530000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨486666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩]

theorem compactSamplesD4Chunk010_component0_pos : compactSamplesD4Chunk010.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk010_component0_neg : compactSamplesD4Chunk010.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk010_component0 : compactSamplesD4Chunk010.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk010_component0_pos compactSamplesD4Chunk010_component0_neg

theorem compactSamplesD4Chunk010_component1_pos : compactSamplesD4Chunk010.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk010_component1_neg : compactSamplesD4Chunk010.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk010_component1 : compactSamplesD4Chunk010.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk010_component1_pos compactSamplesD4Chunk010_component1_neg

theorem compactSamplesD4Chunk010_component2_pos : compactSamplesD4Chunk010.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk010_component2_neg : compactSamplesD4Chunk010.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk010_component2 : compactSamplesD4Chunk010.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk010_component2_pos compactSamplesD4Chunk010_component2_neg

theorem compactSamplesD4Chunk010_component3_pos : compactSamplesD4Chunk010.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk010_component3_neg : compactSamplesD4Chunk010.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk010_component3 : compactSamplesD4Chunk010.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk010_component3_pos compactSamplesD4Chunk010_component3_neg

theorem compactSamplesD4Chunk010_checked : compactSamplesD4Chunk010.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk010_component0 compactSamplesD4Chunk010_component1 compactSamplesD4Chunk010_component2 compactSamplesD4Chunk010_component3

def compactSamplesD4Chunk011 : List (CompactSampleData 4) := [
  ⟨⟨![2992, 3424, 3660, 11524], 6⟩, ⟨⟨530000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨486666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩,
  ⟨⟨![2152, 2278, 2292, 7678], 4⟩, ⟨⟨530000000, 550000000⟩, ⟨551111112, 551111110⟩, ⟨486666666, 480000000⟩, ⟨480000000, 473777778⟩⟩⟩,
  ⟨⟨![2162, 3610, 4263, 4365], 4⟩, ⟨⟨590000000, 590000000⟩, ⟨560000000, 551111112⟩, ⟨480000000, 480000000⟩, ⟨484444444, 480000000⟩⟩⟩,
  ⟨⟨![1930, 2412, 4268, 5790], 4⟩, ⟨⟨550000000, 550000000⟩, ⟨553333334, 546666666⟩, ⟨480000000, 480000000⟩, ⟨487777778, 486666670⟩⟩⟩]

theorem compactSamplesD4Chunk011_component0_pos : compactSamplesD4Chunk011.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk011_component0_neg : compactSamplesD4Chunk011.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk011_component0 : compactSamplesD4Chunk011.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk011_component0_pos compactSamplesD4Chunk011_component0_neg

theorem compactSamplesD4Chunk011_component1_pos : compactSamplesD4Chunk011.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk011_component1_neg : compactSamplesD4Chunk011.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk011_component1 : compactSamplesD4Chunk011.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk011_component1_pos compactSamplesD4Chunk011_component1_neg

theorem compactSamplesD4Chunk011_component2_pos : compactSamplesD4Chunk011.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk011_component2_neg : compactSamplesD4Chunk011.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk011_component2 : compactSamplesD4Chunk011.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk011_component2_pos compactSamplesD4Chunk011_component2_neg

theorem compactSamplesD4Chunk011_component3_pos : compactSamplesD4Chunk011.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk011_component3_neg : compactSamplesD4Chunk011.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk011_component3 : compactSamplesD4Chunk011.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk011_component3_pos compactSamplesD4Chunk011_component3_neg

theorem compactSamplesD4Chunk011_checked : compactSamplesD4Chunk011.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk011_component0 compactSamplesD4Chunk011_component1 compactSamplesD4Chunk011_component2 compactSamplesD4Chunk011_component3

def compactSamplesD4Chunk012 : List (CompactSampleData 4) := [
  ⟨⟨![2004, 2338, 4342, 5716], 4⟩, ⟨⟨580000000, 580000000⟩, ⟨553333334, 546666666⟩, ⟨480000000, 480000000⟩, ⟨487777778, 486666668⟩⟩⟩,
  ⟨⟨![4120, 6950, 7924, 9806], 8⟩, ⟨⟨550000000, 550000000⟩, ⟨551111110, 546666666⟩, ⟨480000000, 480000000⟩, ⟨486666666, 484444446⟩⟩⟩,
  ⟨⟨![5122, 7032, 9984, 13862], 10⟩, ⟨⟨550000000, 550000000⟩, ⟨553333334, 546666666⟩, ⟨480000000, 480000000⟩, ⟨487777778, 486666670⟩⟩⟩,
  ⟨⟨![3192, 4872, 6420, 7116], 6⟩, ⟨⟨580000000, 580000000⟩, ⟨551111110, 546666666⟩, ⟨480000000, 480000000⟩, ⟨486666666, 484444444⟩⟩⟩]

theorem compactSamplesD4Chunk012_component0_pos : compactSamplesD4Chunk012.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk012_component0_neg : compactSamplesD4Chunk012.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk012_component0 : compactSamplesD4Chunk012.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk012_component0_pos compactSamplesD4Chunk012_component0_neg

theorem compactSamplesD4Chunk012_component1_pos : compactSamplesD4Chunk012.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk012_component1_neg : compactSamplesD4Chunk012.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk012_component1 : compactSamplesD4Chunk012.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk012_component1_pos compactSamplesD4Chunk012_component1_neg

theorem compactSamplesD4Chunk012_component2_pos : compactSamplesD4Chunk012.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk012_component2_neg : compactSamplesD4Chunk012.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk012_component2 : compactSamplesD4Chunk012.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk012_component2_pos compactSamplesD4Chunk012_component2_neg

theorem compactSamplesD4Chunk012_component3_pos : compactSamplesD4Chunk012.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk012_component3_neg : compactSamplesD4Chunk012.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk012_component3 : compactSamplesD4Chunk012.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk012_component3_pos compactSamplesD4Chunk012_component3_neg

theorem compactSamplesD4Chunk012_checked : compactSamplesD4Chunk012.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk012_component0 compactSamplesD4Chunk012_component1 compactSamplesD4Chunk012_component2 compactSamplesD4Chunk012_component3

end Goldbach.DS6.Finite
