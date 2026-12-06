import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk073 : List (CompactSampleData 5) := [
  ⟨⟨![7486, 7639, 7967, 11728, 11980], 13⟩, ⟨⟨240000000, 140000000⟩, ⟨128888896, 84444446⟩, ⟨0, 0⟩, ⟨7777778, 0⟩⟩⟩,
  ⟨⟨![9610, 10069, 11212, 12410, 14299], 16⟩, ⟨⟨180000000, 140000000⟩, ⟨122222228, 86666668⟩, ⟨0, 0⟩, ⟨8888888, 0⟩⟩⟩,
  ⟨⟨![2844, 2872, 3256, 4416, 4612], 5⟩, ⟨⟨220000000, 160000000⟩, ⟨124444450, 88888890⟩, ⟨0, 0⟩, ⟨12222222, 0⟩⟩⟩]

theorem compactSamplesD5Chunk073_component0_pos : compactSamplesD5Chunk073.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk073_component0_neg : compactSamplesD5Chunk073.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk073_component0 : compactSamplesD5Chunk073.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk073_component0_pos compactSamplesD5Chunk073_component0_neg

theorem compactSamplesD5Chunk073_component1_pos : compactSamplesD5Chunk073.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk073_component1_neg : compactSamplesD5Chunk073.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk073_component1 : compactSamplesD5Chunk073.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk073_component1_pos compactSamplesD5Chunk073_component1_neg

theorem compactSamplesD5Chunk073_component2_pos : compactSamplesD5Chunk073.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk073_component2_neg : compactSamplesD5Chunk073.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk073_component2 : compactSamplesD5Chunk073.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk073_component2_pos compactSamplesD5Chunk073_component2_neg

theorem compactSamplesD5Chunk073_component3_pos : compactSamplesD5Chunk073.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk073_component3_neg : compactSamplesD5Chunk073.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk073_component3 : compactSamplesD5Chunk073.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk073_component3_pos compactSamplesD5Chunk073_component3_neg

theorem compactSamplesD5Chunk073_checked : compactSamplesD5Chunk073.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk073_component0 compactSamplesD5Chunk073_component1 compactSamplesD5Chunk073_component2 compactSamplesD5Chunk073_component3

def compactSamplesD5Chunk074 : List (CompactSampleData 5) := [
  ⟨⟨![4020, 4136, 5488, 5720, 5836], 7⟩, ⟨⟨160000000, 160000000⟩, ⟨117777782, 91111112⟩, ⟨0, 0⟩, ⟨13333332, 0⟩⟩⟩,
  ⟨⟨![7496, 8059, 8208, 8506, 10931], 12⟩, ⟨⟨160000000, 160000000⟩, ⟨117777782, 91111112⟩, ⟨0, 0⟩, ⟨13333332, 0⟩⟩⟩,
  ⟨⟨![5900, 6012, 6068, 6180, 8240], 9⟩, ⟨⟨140000000, 180000000⟩, ⟨113333336, 95555556⟩, ⟨0, 0⟩, ⟨17777776, 0⟩⟩⟩]

theorem compactSamplesD5Chunk074_component0_pos : compactSamplesD5Chunk074.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk074_component0_neg : compactSamplesD5Chunk074.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk074_component0 : compactSamplesD5Chunk074.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk074_component0_pos compactSamplesD5Chunk074_component0_neg

theorem compactSamplesD5Chunk074_component1_pos : compactSamplesD5Chunk074.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk074_component1_neg : compactSamplesD5Chunk074.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk074_component1 : compactSamplesD5Chunk074.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk074_component1_pos compactSamplesD5Chunk074_component1_neg

theorem compactSamplesD5Chunk074_component2_pos : compactSamplesD5Chunk074.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk074_component2_neg : compactSamplesD5Chunk074.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk074_component2 : compactSamplesD5Chunk074.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk074_component2_pos compactSamplesD5Chunk074_component2_neg

theorem compactSamplesD5Chunk074_component3_pos : compactSamplesD5Chunk074.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk074_component3_neg : compactSamplesD5Chunk074.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk074_component3 : compactSamplesD5Chunk074.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk074_component3_pos compactSamplesD5Chunk074_component3_neg

theorem compactSamplesD5Chunk074_checked : compactSamplesD5Chunk074.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk074_component0 compactSamplesD5Chunk074_component1 compactSamplesD5Chunk074_component2 compactSamplesD5Chunk074_component3

def compactSamplesD5Chunk075 : List (CompactSampleData 5) := [
  ⟨⟨![4684, 4888, 4994, 6747, 7487], 8⟩, ⟨⟨200000000, 120000000⟩, ⟨111111114, 77777780⟩, ⟨0, 0⟩, ⟨5547622, 0⟩⟩⟩,
  ⟨⟨![8052, 8205, 8431, 12537, 13175], 14⟩, ⟨⟨240000000, 140000000⟩, ⟨115555558, 80000002⟩, ⟨0, 0⟩, ⟨7769844, 2222222⟩⟩⟩,
  ⟨⟨![6988, 7215, 8045, 9605, 11347], 12⟩, ⟨⟨180000000, 140000000⟩, ⟨108888892, 82222224⟩, ⟨0, 0⟩, ⟨5920638, 0⟩⟩⟩]

theorem compactSamplesD5Chunk075_component0_pos : compactSamplesD5Chunk075.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk075_component0_neg : compactSamplesD5Chunk075.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk075_component0 : compactSamplesD5Chunk075.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk075_component0_pos compactSamplesD5Chunk075_component0_neg

theorem compactSamplesD5Chunk075_component1_pos : compactSamplesD5Chunk075.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk075_component1_neg : compactSamplesD5Chunk075.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk075_component1 : compactSamplesD5Chunk075.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk075_component1_pos compactSamplesD5Chunk075_component1_neg

theorem compactSamplesD5Chunk075_component2_pos : compactSamplesD5Chunk075.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk075_component2_neg : compactSamplesD5Chunk075.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk075_component2 : compactSamplesD5Chunk075.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk075_component2_pos compactSamplesD5Chunk075_component2_neg

theorem compactSamplesD5Chunk075_component3_pos : compactSamplesD5Chunk075.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk075_component3_neg : compactSamplesD5Chunk075.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk075_component3 : compactSamplesD5Chunk075.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk075_component3_pos compactSamplesD5Chunk075_component3_neg

theorem compactSamplesD5Chunk075_checked : compactSamplesD5Chunk075.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk075_component0 compactSamplesD5Chunk075_component1 compactSamplesD5Chunk075_component2 compactSamplesD5Chunk075_component3

def compactSamplesD5Chunk076 : List (CompactSampleData 5) := [
  ⟨⟨![4576, 4655, 5039, 6895, 7635], 8⟩, ⟨⟨220000000, 160000000⟩, ⟨113333336, 84444446⟩, ⟨0, 0⟩, ⟨8142860, 2222222⟩⟩⟩,
  ⟨⟨![9460, 10292, 10710, 11783, 15355], 16⟩, ⟨⟨160000000, 160000000⟩, ⟨106666670, 86666668⟩, ⟨0, 0⟩, ⟨6293654, 0⟩⟩⟩,
  ⟨⟨![2864, 2966, 3068, 4177, 4925], 5⟩, ⟨⟨200000000, 180000000⟩, ⟨111111114, 88888890⟩, ⟨0, 0⟩, ⟨8515876, 2222222⟩⟩⟩]

theorem compactSamplesD5Chunk076_component0_pos : compactSamplesD5Chunk076.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk076_component0_neg : compactSamplesD5Chunk076.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk076_component0 : compactSamplesD5Chunk076.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk076_component0_pos compactSamplesD5Chunk076_component0_neg

theorem compactSamplesD5Chunk076_component1_pos : compactSamplesD5Chunk076.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk076_component1_neg : compactSamplesD5Chunk076.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk076_component1 : compactSamplesD5Chunk076.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk076_component1_pos compactSamplesD5Chunk076_component1_neg

theorem compactSamplesD5Chunk076_component2_pos : compactSamplesD5Chunk076.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk076_component2_neg : compactSamplesD5Chunk076.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk076_component2 : compactSamplesD5Chunk076.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk076_component2_pos compactSamplesD5Chunk076_component2_neg

theorem compactSamplesD5Chunk076_component3_pos : compactSamplesD5Chunk076.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk076_component3_neg : compactSamplesD5Chunk076.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk076_component3 : compactSamplesD5Chunk076.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk076_component3_pos compactSamplesD5Chunk076_component3_neg

theorem compactSamplesD5Chunk076_checked : compactSamplesD5Chunk076.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk076_component0 compactSamplesD5Chunk076_component1 compactSamplesD5Chunk076_component2 compactSamplesD5Chunk076_component3

end Goldbach.DS6.Finite
