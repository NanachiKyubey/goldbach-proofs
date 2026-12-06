import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk001 : List (CompactSampleData 5) := [
  ⟨⟨![5725, 5845, 5905, 6119, 16006], 11⟩, ⟨⟨4620000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4360000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![4593, 4787, 4968, 5052, 13000], 9⟩, ⟨⟨4600000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4380000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![4064, 4360, 4416, 4500, 11460], 8⟩, ⟨⟨4580000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4400000000⟩, ⟨4484444444, 4437333364⟩⟩⟩]

theorem compactSamplesD5Chunk001_component0_pos : compactSamplesD5Chunk001.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk001_component0_neg : compactSamplesD5Chunk001.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk001_component0 : compactSamplesD5Chunk001.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk001_component0_pos compactSamplesD5Chunk001_component0_neg

theorem compactSamplesD5Chunk001_component1_pos : compactSamplesD5Chunk001.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk001_component1_neg : compactSamplesD5Chunk001.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk001_component1 : compactSamplesD5Chunk001.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk001_component1_pos compactSamplesD5Chunk001_component1_neg

theorem compactSamplesD5Chunk001_component2_pos : compactSamplesD5Chunk001.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk001_component2_neg : compactSamplesD5Chunk001.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk001_component2 : compactSamplesD5Chunk001.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk001_component2_pos compactSamplesD5Chunk001_component2_neg

theorem compactSamplesD5Chunk001_component3_pos : compactSamplesD5Chunk001.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk001_component3_neg : compactSamplesD5Chunk001.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk001_component3 : compactSamplesD5Chunk001.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk001_component3_pos compactSamplesD5Chunk001_component3_neg

theorem compactSamplesD5Chunk001_checked : compactSamplesD5Chunk001.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk001_component0 compactSamplesD5Chunk001_component1 compactSamplesD5Chunk001_component2 compactSamplesD5Chunk001_component3

def compactSamplesD5Chunk002 : List (CompactSampleData 5) := [
  ⟨⟨![5428, 6086, 6142, 6170, 15774], 11⟩, ⟨⟨4560000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4420000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![2718, 2732, 2760, 2816, 6974], 5⟩, ⟨⟨4560000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4420000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![2718, 2760, 2788, 2816, 6918], 5⟩, ⟨⟨4540000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4440000000⟩, ⟨4484444444, 4437333364⟩⟩⟩]

theorem compactSamplesD5Chunk002_component0_pos : compactSamplesD5Chunk002.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk002_component0_neg : compactSamplesD5Chunk002.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk002_component0 : compactSamplesD5Chunk002.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk002_component0_pos compactSamplesD5Chunk002_component0_neg

theorem compactSamplesD5Chunk002_component1_pos : compactSamplesD5Chunk002.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk002_component1_neg : compactSamplesD5Chunk002.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk002_component1 : compactSamplesD5Chunk002.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk002_component1_pos compactSamplesD5Chunk002_component1_neg

theorem compactSamplesD5Chunk002_component2_pos : compactSamplesD5Chunk002.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk002_component2_neg : compactSamplesD5Chunk002.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk002_component2 : compactSamplesD5Chunk002.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk002_component2_pos compactSamplesD5Chunk002_component2_neg

theorem compactSamplesD5Chunk002_component3_pos : compactSamplesD5Chunk002.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk002_component3_neg : compactSamplesD5Chunk002.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk002_component3 : compactSamplesD5Chunk002.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk002_component3_pos compactSamplesD5Chunk002_component3_neg

theorem compactSamplesD5Chunk002_checked : compactSamplesD5Chunk002.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk002_component0 compactSamplesD5Chunk002_component1 compactSamplesD5Chunk002_component2 compactSamplesD5Chunk002_component3

def compactSamplesD5Chunk003 : List (CompactSampleData 5) := [
  ⟨⟨![2732, 2760, 2802, 2816, 6890], 5⟩, ⟨⟨4520000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4460000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![2760, 2788, 2802, 2816, 6834], 5⟩, ⟨⟨4500000000, 4500000000⟩, ⟨4726666664, 4717777762⟩, ⟨4480000000, 4480000000⟩, ⟨4484444444, 4437333364⟩⟩⟩,
  ⟨⟨![7175, 7383, 7487, 7673, 20682], 14⟩, ⟨⟨4620000000, 4500000000⟩, ⟨4708888880, 4713333318⟩, ⟨4480000000, 4360000000⟩, ⟨4480000000, 4419555580⟩⟩⟩]

theorem compactSamplesD5Chunk003_component0_pos : compactSamplesD5Chunk003.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk003_component0_neg : compactSamplesD5Chunk003.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk003_component0 : compactSamplesD5Chunk003.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk003_component0_pos compactSamplesD5Chunk003_component0_neg

theorem compactSamplesD5Chunk003_component1_pos : compactSamplesD5Chunk003.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk003_component1_neg : compactSamplesD5Chunk003.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk003_component1 : compactSamplesD5Chunk003.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk003_component1_pos compactSamplesD5Chunk003_component1_neg

theorem compactSamplesD5Chunk003_component2_pos : compactSamplesD5Chunk003.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk003_component2_neg : compactSamplesD5Chunk003.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk003_component2 : compactSamplesD5Chunk003.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk003_component2_pos compactSamplesD5Chunk003_component2_neg

theorem compactSamplesD5Chunk003_component3_pos : compactSamplesD5Chunk003.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk003_component3_neg : compactSamplesD5Chunk003.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk003_component3 : compactSamplesD5Chunk003.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk003_component3_pos compactSamplesD5Chunk003_component3_neg

theorem compactSamplesD5Chunk003_checked : compactSamplesD5Chunk003.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk003_component0 compactSamplesD5Chunk003_component1 compactSamplesD5Chunk003_component2 compactSamplesD5Chunk003_component3

def compactSamplesD5Chunk004 : List (CompactSampleData 5) := [
  ⟨⟨![6581, 6789, 6893, 7200, 19337], 13⟩, ⟨⟨4580000000, 4500000000⟩, ⟨4699999992, 4713333318⟩, ⟨4480000000, 4390000000⟩, ⟨4480000000, 4415111136⟩⟩⟩,
  ⟨⟨![4934, 5096, 5339, 5488, 15143], 10⟩, ⟨⟨4540000000, 4500000000⟩, ⟨4691111104, 4713333318⟩, ⟨4480000000, 4420000000⟩, ⟨4480000000, 4410666692⟩⟩⟩,
  ⟨⟨![3937, 4219, 4416, 4472, 11756], 8⟩, ⟨⟨4600000000, 4500000000⟩, ⟨4708888880, 4713333318⟩, ⟨4480000000, 4380000000⟩, ⟨4480000000, 4419555580⟩⟩⟩]

theorem compactSamplesD5Chunk004_component0_pos : compactSamplesD5Chunk004.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk004_component0_neg : compactSamplesD5Chunk004.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk004_component0 : compactSamplesD5Chunk004.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk004_component0_pos compactSamplesD5Chunk004_component0_neg

theorem compactSamplesD5Chunk004_component1_pos : compactSamplesD5Chunk004.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk004_component1_neg : compactSamplesD5Chunk004.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk004_component1 : compactSamplesD5Chunk004.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk004_component1_pos compactSamplesD5Chunk004_component1_neg

theorem compactSamplesD5Chunk004_component2_pos : compactSamplesD5Chunk004.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk004_component2_neg : compactSamplesD5Chunk004.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk004_component2 : compactSamplesD5Chunk004.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk004_component2_pos compactSamplesD5Chunk004_component2_neg

theorem compactSamplesD5Chunk004_component3_pos : compactSamplesD5Chunk004.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk004_component3_neg : compactSamplesD5Chunk004.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk004_component3 : compactSamplesD5Chunk004.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk004_component3_pos compactSamplesD5Chunk004_component3_neg

theorem compactSamplesD5Chunk004_checked : compactSamplesD5Chunk004.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk004_component0 compactSamplesD5Chunk004_component1 compactSamplesD5Chunk004_component2 compactSamplesD5Chunk004_component3

end Goldbach.DS6.Finite
