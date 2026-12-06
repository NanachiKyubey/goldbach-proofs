import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk005 : List (CompactSampleData 5) := [
  ⟨⟨![3909, 4191, 4388, 4500, 11812], 8⟩, ⟨⟨4560000000, 4500000000⟩, ⟨4699999992, 4713333318⟩, ⟨4480000000, 4410000000⟩, ⟨4480000000, 4415111136⟩⟩⟩,
  ⟨⟨![4294, 4530, 4968, 5052, 13556], 9⟩, ⟨⟨4520000000, 4500000000⟩, ⟨4691111104, 4713333318⟩, ⟨4480000000, 4440000000⟩, ⟨4480000000, 4410666692⟩⟩⟩,
  ⟨⟨![5781, 6156, 6318, 6504, 18441], 12⟩, ⟨⟨4500000000, 4500000000⟩, ⟨4682222216, 4713333318⟩, ⟨4480000000, 4450000000⟩, ⟨4480000000, 4406222248⟩⟩⟩]

theorem compactSamplesD5Chunk005_component0_pos : compactSamplesD5Chunk005.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk005_component0_neg : compactSamplesD5Chunk005.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk005_component0 : compactSamplesD5Chunk005.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk005_component0_pos compactSamplesD5Chunk005_component0_neg

theorem compactSamplesD5Chunk005_component1_pos : compactSamplesD5Chunk005.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk005_component1_neg : compactSamplesD5Chunk005.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk005_component1 : compactSamplesD5Chunk005.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk005_component1_pos compactSamplesD5Chunk005_component1_neg

theorem compactSamplesD5Chunk005_component2_pos : compactSamplesD5Chunk005.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk005_component2_neg : compactSamplesD5Chunk005.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk005_component2 : compactSamplesD5Chunk005.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk005_component2_pos compactSamplesD5Chunk005_component2_neg

theorem compactSamplesD5Chunk005_component3_pos : compactSamplesD5Chunk005.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk005_component3_neg : compactSamplesD5Chunk005.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk005_component3 : compactSamplesD5Chunk005.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk005_component3_pos compactSamplesD5Chunk005_component3_neg

theorem compactSamplesD5Chunk005_checked : compactSamplesD5Chunk005.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk005_component0 compactSamplesD5Chunk005_component1 compactSamplesD5Chunk005_component2 compactSamplesD5Chunk005_component3

def compactSamplesD5Chunk006 : List (CompactSampleData 5) := [
  ⟨⟨![2362, 2732, 2760, 2802, 7344], 5⟩, ⟨⟨4580000000, 4500000000⟩, ⟨4708888880, 4713333318⟩, ⟨4480000000, 4400000000⟩, ⟨4480000000, 4419555580⟩⟩⟩,
  ⟨⟨![2348, 2718, 2746, 2816, 7372], 5⟩, ⟨⟨4540000000, 4500000000⟩, ⟨4699999992, 4713333318⟩, ⟨4480000000, 4430000000⟩, ⟨4480000000, 4415111136⟩⟩⟩,
  ⟨⟨![3262, 3864, 3892, 3906, 10276], 7⟩, ⟨⟨4560000000, 4500000000⟩, ⟨4708888880, 4713333318⟩, ⟨4480000000, 4420000000⟩, ⟨4480000000, 4419555580⟩⟩⟩]

theorem compactSamplesD5Chunk006_component0_pos : compactSamplesD5Chunk006.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk006_component0_neg : compactSamplesD5Chunk006.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk006_component0 : compactSamplesD5Chunk006.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk006_component0_pos compactSamplesD5Chunk006_component0_neg

theorem compactSamplesD5Chunk006_component1_pos : compactSamplesD5Chunk006.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk006_component1_neg : compactSamplesD5Chunk006.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk006_component1 : compactSamplesD5Chunk006.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk006_component1_pos compactSamplesD5Chunk006_component1_neg

theorem compactSamplesD5Chunk006_component2_pos : compactSamplesD5Chunk006.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk006_component2_neg : compactSamplesD5Chunk006.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk006_component2 : compactSamplesD5Chunk006.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk006_component2_pos compactSamplesD5Chunk006_component2_neg

theorem compactSamplesD5Chunk006_component3_pos : compactSamplesD5Chunk006.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk006_component3_neg : compactSamplesD5Chunk006.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk006_component3 : compactSamplesD5Chunk006.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk006_component3_pos compactSamplesD5Chunk006_component3_neg

theorem compactSamplesD5Chunk006_checked : compactSamplesD5Chunk006.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk006_component0 compactSamplesD5Chunk006_component1 compactSamplesD5Chunk006_component2 compactSamplesD5Chunk006_component3

def compactSamplesD5Chunk007 : List (CompactSampleData 5) := [
  ⟨⟨![6827, 7040, 7202, 7592, 21739], 14⟩, ⟨⟨4460000000, 4500000000⟩, ⟨4673333328, 4713333318⟩, ⟨4480000000, 4480000000⟩, ⟨4480000000, 4401777804⟩⟩⟩,
  ⟨⟨![5686, 5899, 6061, 6488, 19066], 12⟩, ⟨⟨4500000000, 4500000000⟩, ⟨4713333328, 4713333318⟩, ⟨4480000000, 4480000000⟩, ⟨4480000000, 4401777804⟩⟩⟩,
  ⟨⟨![4022, 4444, 4500, 7368, 8466], 8⟩, ⟨⟨3390000000, 3360000000⟩, ⟨3573333332, 3555555546⟩, ⟨3360000000, 3340000000⟩, ⟨3362222222, 3327111128⟩⟩⟩]

theorem compactSamplesD5Chunk007_component0_pos : compactSamplesD5Chunk007.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk007_component0_neg : compactSamplesD5Chunk007.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk007_component0 : compactSamplesD5Chunk007.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk007_component0_pos compactSamplesD5Chunk007_component0_neg

theorem compactSamplesD5Chunk007_component1_pos : compactSamplesD5Chunk007.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk007_component1_neg : compactSamplesD5Chunk007.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk007_component1 : compactSamplesD5Chunk007.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk007_component1_pos compactSamplesD5Chunk007_component1_neg

theorem compactSamplesD5Chunk007_component2_pos : compactSamplesD5Chunk007.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk007_component2_neg : compactSamplesD5Chunk007.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk007_component2 : compactSamplesD5Chunk007.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk007_component2_pos compactSamplesD5Chunk007_component2_neg

theorem compactSamplesD5Chunk007_component3_pos : compactSamplesD5Chunk007.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk007_component3_neg : compactSamplesD5Chunk007.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk007_component3 : compactSamplesD5Chunk007.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk007_component3_pos compactSamplesD5Chunk007_component3_neg

theorem compactSamplesD5Chunk007_checked : compactSamplesD5Chunk007.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk007_component0 compactSamplesD5Chunk007_component1 compactSamplesD5Chunk007_component2 compactSamplesD5Chunk007_component3

def compactSamplesD5Chunk008 : List (CompactSampleData 5) := [
  ⟨⟨![5177, 5339, 5488, 9118, 10878], 10⟩, ⟨⟨3390000000, 3390000000⟩, ⟨3568888888, 3559999990⟩, ⟨3360000000, 3330000000⟩, ⟨3362222222, 3340444460⟩⟩⟩,
  ⟨⟨![4648, 4968, 5052, 8032, 9700], 9⟩, ⟨⟨3380000000, 3390000000⟩, ⟨3568888888, 3559999990⟩, ⟨3360000000, 3340000000⟩, ⟨3362222222, 3340444460⟩⟩⟩,
  ⟨⟨![2732, 2760, 2816, 4626, 5066], 5⟩, ⟨⟨3390000000, 3330000000⟩, ⟨3577777776, 3551111102⟩, ⟨3360000000, 3350000000⟩, ⟨3362222222, 3313777796⟩⟩⟩]

theorem compactSamplesD5Chunk008_component0_pos : compactSamplesD5Chunk008.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk008_component0_neg : compactSamplesD5Chunk008.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk008_component0 : compactSamplesD5Chunk008.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk008_component0_pos compactSamplesD5Chunk008_component0_neg

theorem compactSamplesD5Chunk008_component1_pos : compactSamplesD5Chunk008.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk008_component1_neg : compactSamplesD5Chunk008.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk008_component1 : compactSamplesD5Chunk008.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk008_component1_pos compactSamplesD5Chunk008_component1_neg

theorem compactSamplesD5Chunk008_component2_pos : compactSamplesD5Chunk008.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk008_component2_neg : compactSamplesD5Chunk008.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk008_component2 : compactSamplesD5Chunk008.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk008_component2_pos compactSamplesD5Chunk008_component2_neg

theorem compactSamplesD5Chunk008_component3_pos : compactSamplesD5Chunk008.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk008_component3_neg : compactSamplesD5Chunk008.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk008_component3 : compactSamplesD5Chunk008.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk008_component3_pos compactSamplesD5Chunk008_component3_neg

theorem compactSamplesD5Chunk008_checked : compactSamplesD5Chunk008.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk008_component0 compactSamplesD5Chunk008_component1 compactSamplesD5Chunk008_component2 compactSamplesD5Chunk008_component3

end Goldbach.DS6.Finite
