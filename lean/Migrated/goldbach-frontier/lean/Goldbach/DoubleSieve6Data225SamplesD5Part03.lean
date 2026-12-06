import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk009 : List (CompactSampleData 5) := [
  ⟨⟨![2718, 2774, 2816, 4598, 5094], 5⟩, ⟨⟨3380000000, 3360000000⟩, ⟨3573333332, 3555555546⟩, ⟨3360000000, 3350000000⟩, ⟨3362222222, 3327111128⟩⟩⟩,
  ⟨⟨![4360, 4416, 4500, 7016, 8508], 8⟩, ⟨⟨3370000000, 3390000000⟩, ⟨3568888888, 3559999990⟩, ⟨3360000000, 3350000000⟩, ⟨3362222222, 3340444460⟩⟩⟩,
  ⟨⟨![2774, 2802, 2816, 4612, 4996], 5⟩, ⟨⟨3390000000, 3300000000⟩, ⟨3582222220, 3546666658⟩, ⟨3360000000, 3360000000⟩, ⟨3362222222, 3300444464⟩⟩⟩]

theorem compactSamplesD5Chunk009_component0_pos : compactSamplesD5Chunk009.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk009_component0_neg : compactSamplesD5Chunk009.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk009_component0 : compactSamplesD5Chunk009.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk009_component0_pos compactSamplesD5Chunk009_component0_neg

theorem compactSamplesD5Chunk009_component1_pos : compactSamplesD5Chunk009.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk009_component1_neg : compactSamplesD5Chunk009.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk009_component1 : compactSamplesD5Chunk009.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk009_component1_pos compactSamplesD5Chunk009_component1_neg

theorem compactSamplesD5Chunk009_component2_pos : compactSamplesD5Chunk009.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk009_component2_neg : compactSamplesD5Chunk009.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk009_component2 : compactSamplesD5Chunk009.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk009_component2_pos compactSamplesD5Chunk009_component2_neg

theorem compactSamplesD5Chunk009_component3_pos : compactSamplesD5Chunk009.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk009_component3_neg : compactSamplesD5Chunk009.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk009_component3 : compactSamplesD5Chunk009.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk009_component3_pos compactSamplesD5Chunk009_component3_neg

theorem compactSamplesD5Chunk009_checked : compactSamplesD5Chunk009.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk009_component0 compactSamplesD5Chunk009_component1 compactSamplesD5Chunk009_component2 compactSamplesD5Chunk009_component3

def compactSamplesD5Chunk010 : List (CompactSampleData 5) := [
  ⟨⟨![2760, 2788, 2816, 4598, 5038], 5⟩, ⟨⟨3380000000, 3330000000⟩, ⟨3577777776, 3551111102⟩, ⟨3360000000, 3360000000⟩, ⟨3362222222, 3313777796⟩⟩⟩,
  ⟨⟨![2746, 2802, 2816, 4570, 5066], 5⟩, ⟨⟨3370000000, 3360000000⟩, ⟨3573333332, 3555555546⟩, ⟨3360000000, 3360000000⟩, ⟨3362222222, 3327111128⟩⟩⟩,
  ⟨⟨![4416, 4472, 4500, 6932, 8480], 8⟩, ⟨⟨3360000000, 3390000000⟩, ⟨3568888888, 3559999990⟩, ⟨3360000000, 3360000000⟩, ⟨3362222222, 3340444460⟩⟩⟩]

theorem compactSamplesD5Chunk010_component0_pos : compactSamplesD5Chunk010.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk010_component0_neg : compactSamplesD5Chunk010.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk010_component0 : compactSamplesD5Chunk010.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk010_component0_pos compactSamplesD5Chunk010_component0_neg

theorem compactSamplesD5Chunk010_component1_pos : compactSamplesD5Chunk010.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk010_component1_neg : compactSamplesD5Chunk010.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk010_component1 : compactSamplesD5Chunk010.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk010_component1_pos compactSamplesD5Chunk010_component1_neg

theorem compactSamplesD5Chunk010_component2_pos : compactSamplesD5Chunk010.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk010_component2_neg : compactSamplesD5Chunk010.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk010_component2 : compactSamplesD5Chunk010.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk010_component2_pos compactSamplesD5Chunk010_component2_neg

theorem compactSamplesD5Chunk010_component3_pos : compactSamplesD5Chunk010.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk010_component3_neg : compactSamplesD5Chunk010.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk010_component3 : compactSamplesD5Chunk010.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk010_component3_pos compactSamplesD5Chunk010_component3_neg

theorem compactSamplesD5Chunk010_checked : compactSamplesD5Chunk010.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk010_component0 compactSamplesD5Chunk010_component1 compactSamplesD5Chunk010_component2 compactSamplesD5Chunk010_component3

def compactSamplesD5Chunk011 : List (CompactSampleData 5) := [
  ⟨⟨![4681, 4727, 4750, 5140, 13102], 9⟩, ⟨⟨3540000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3270000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![4658, 4704, 4727, 5163, 13148], 9⟩, ⟨⟨3500000000, 3420000000⟩, ⟨3566666666, 3562222210⟩, ⟨3360000000, 3300000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![5117, 5237, 5446, 5743, 14457], 10⟩, ⟨⟨3520000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3290000000⟩, ⟨3364444444, 3330666688⟩⟩⟩]

theorem compactSamplesD5Chunk011_component0_pos : compactSamplesD5Chunk011.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk011_component0_neg : compactSamplesD5Chunk011.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk011_component0 : compactSamplesD5Chunk011.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk011_component0_pos compactSamplesD5Chunk011_component0_neg

theorem compactSamplesD5Chunk011_component1_pos : compactSamplesD5Chunk011.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk011_component1_neg : compactSamplesD5Chunk011.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk011_component1 : compactSamplesD5Chunk011.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk011_component1_pos compactSamplesD5Chunk011_component1_neg

theorem compactSamplesD5Chunk011_component2_pos : compactSamplesD5Chunk011.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk011_component2_neg : compactSamplesD5Chunk011.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk011_component2 : compactSamplesD5Chunk011.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk011_component2_pos compactSamplesD5Chunk011_component2_neg

theorem compactSamplesD5Chunk011_component3_pos : compactSamplesD5Chunk011.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk011_component3_neg : compactSamplesD5Chunk011.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk011_component3 : compactSamplesD5Chunk011.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk011_component3_pos compactSamplesD5Chunk011_component3_neg

theorem compactSamplesD5Chunk011_checked : compactSamplesD5Chunk011.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk011_component0 compactSamplesD5Chunk011_component1 compactSamplesD5Chunk011_component2 compactSamplesD5Chunk011_component3

def compactSamplesD5Chunk012 : List (CompactSampleData 5) := [
  ⟨⟨![5020, 5140, 5423, 5840, 14577], 10⟩, ⟨⟨3480000000, 3420000000⟩, ⟨3566666666, 3562222210⟩, ⟨3360000000, 3320000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![6031, 6415, 6564, 7023, 17167], 12⟩, ⟨⟨3500000000, 3420000000⟩, ⟨3571111110, 3562222210⟩, ⟨3360000000, 3310000000⟩, ⟨3364444444, 3330666688⟩⟩⟩,
  ⟨⟨![5860, 6281, 6504, 7194, 17361], 12⟩, ⟨⟨3460000000, 3420000000⟩, ⟨3566666666, 3562222210⟩, ⟨3360000000, 3340000000⟩, ⟨3364444444, 3330666688⟩⟩⟩]

theorem compactSamplesD5Chunk012_component0_pos : compactSamplesD5Chunk012.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk012_component0_neg : compactSamplesD5Chunk012.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk012_component0 : compactSamplesD5Chunk012.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk012_component0_pos compactSamplesD5Chunk012_component0_neg

theorem compactSamplesD5Chunk012_component1_pos : compactSamplesD5Chunk012.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk012_component1_neg : compactSamplesD5Chunk012.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk012_component1 : compactSamplesD5Chunk012.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk012_component1_pos compactSamplesD5Chunk012_component1_neg

theorem compactSamplesD5Chunk012_component2_pos : compactSamplesD5Chunk012.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk012_component2_neg : compactSamplesD5Chunk012.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk012_component2 : compactSamplesD5Chunk012.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk012_component2_pos compactSamplesD5Chunk012_component2_neg

theorem compactSamplesD5Chunk012_component3_pos : compactSamplesD5Chunk012.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk012_component3_neg : compactSamplesD5Chunk012.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk012_component3 : compactSamplesD5Chunk012.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk012_component3_pos compactSamplesD5Chunk012_component3_neg

theorem compactSamplesD5Chunk012_checked : compactSamplesD5Chunk012.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk012_component0 compactSamplesD5Chunk012_component1 compactSamplesD5Chunk012_component2 compactSamplesD5Chunk012_component3

end Goldbach.DS6.Finite
