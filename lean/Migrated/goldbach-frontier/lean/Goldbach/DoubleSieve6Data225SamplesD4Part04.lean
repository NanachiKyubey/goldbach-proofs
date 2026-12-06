import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD4Chunk013 : List (CompactSampleData 4) := [
  ⟨⟨![4268, 5094, 8554, 10884], 8⟩, ⟨⟨580000000, 580000000⟩, ⟨553333334, 546666666⟩, ⟨480000000, 480000000⟩, ⟨487777778, 486666668⟩⟩⟩,
  ⟨⟨![2932, 3544, 6096, 9028], 6⟩, ⟨⟨550000000, 550000000⟩, ⟨548888888, 542222222⟩, ⟨480000000, 480000000⟩, ⟨483333334, 482222224⟩⟩⟩,
  ⟨⟨![2004, 2338, 3860, 6198], 4⟩, ⟨⟨530000000, 530000000⟩, ⟨542222222, 542222222⟩, ⟨480000000, 480000000⟩, ⟨482960318, 473333336⟩⟩⟩,
  ⟨⟨![3600, 4360, 6848, 10392], 7⟩, ⟨⟨550000000, 550000000⟩, ⟨548888888, 542222222⟩, ⟨480000000, 480000000⟩, ⟨483333334, 482222224⟩⟩⟩]

theorem compactSamplesD4Chunk013_component0_pos : compactSamplesD4Chunk013.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk013_component0_neg : compactSamplesD4Chunk013.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk013_component0 : compactSamplesD4Chunk013.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk013_component0_pos compactSamplesD4Chunk013_component0_neg

theorem compactSamplesD4Chunk013_component1_pos : compactSamplesD4Chunk013.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk013_component1_neg : compactSamplesD4Chunk013.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk013_component1 : compactSamplesD4Chunk013.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk013_component1_pos compactSamplesD4Chunk013_component1_neg

theorem compactSamplesD4Chunk013_component2_pos : compactSamplesD4Chunk013.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk013_component2_neg : compactSamplesD4Chunk013.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk013_component2 : compactSamplesD4Chunk013.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk013_component2_pos compactSamplesD4Chunk013_component2_neg

theorem compactSamplesD4Chunk013_component3_pos : compactSamplesD4Chunk013.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk013_component3_neg : compactSamplesD4Chunk013.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk013_component3 : compactSamplesD4Chunk013.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk013_component3_pos compactSamplesD4Chunk013_component3_neg

theorem compactSamplesD4Chunk013_checked : compactSamplesD4Chunk013.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk013_component0 compactSamplesD4Chunk013_component1 compactSamplesD4Chunk013_component2 compactSamplesD4Chunk013_component3

def compactSamplesD4Chunk014 : List (CompactSampleData 4) := [
  ⟨⟨![3238, 3544, 5716, 9102], 6⟩, ⟨⟨530000000, 530000000⟩, ⟨542222222, 542222222⟩, ⟨480000000, 480000000⟩, ⟨482960318, 473333336⟩⟩⟩,
  ⟨⟨![1930, 2338, 3786, 6346], 4⟩, ⟨⟨530000000, 530000000⟩, ⟨542222222, 542222222⟩, ⟨480000000, 480000000⟩, ⟨482960318, 473333336⟩⟩⟩,
  ⟨⟨![2932, 3544, 7409, 7715], 6⟩, ⟨⟨570000000, 570000000⟩, ⟨542222220, 542222220⟩, ⟨480000000, 480000000⟩, ⟨488888888, 488888888⟩⟩⟩,
  ⟨⟨![2932, 3544, 6940, 8184], 6⟩, ⟨⟨570000000, 570000000⟩, ⟨546666666, 542222220⟩, ⟨480000000, 480000000⟩, ⟨488888888, 488888890⟩⟩⟩]

theorem compactSamplesD4Chunk014_component0_pos : compactSamplesD4Chunk014.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk014_component0_neg : compactSamplesD4Chunk014.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk014_component0 : compactSamplesD4Chunk014.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk014_component0_pos compactSamplesD4Chunk014_component0_neg

theorem compactSamplesD4Chunk014_component1_pos : compactSamplesD4Chunk014.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk014_component1_neg : compactSamplesD4Chunk014.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk014_component1 : compactSamplesD4Chunk014.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk014_component1_pos compactSamplesD4Chunk014_component1_neg

theorem compactSamplesD4Chunk014_component2_pos : compactSamplesD4Chunk014.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk014_component2_neg : compactSamplesD4Chunk014.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk014_component2 : compactSamplesD4Chunk014.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk014_component2_pos compactSamplesD4Chunk014_component2_neg

theorem compactSamplesD4Chunk014_component3_pos : compactSamplesD4Chunk014.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk014_component3_neg : compactSamplesD4Chunk014.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk014_component3 : compactSamplesD4Chunk014.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk014_component3_pos compactSamplesD4Chunk014_component3_neg

theorem compactSamplesD4Chunk014_checked : compactSamplesD4Chunk014.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk014_component0 compactSamplesD4Chunk014_component1 compactSamplesD4Chunk014_component2 compactSamplesD4Chunk014_component3

def compactSamplesD4Chunk015 : List (CompactSampleData 4) := [
  ⟨⟨![4630, 6124, 10540, 11106], 9⟩, ⟨⟨570000000, 570000000⟩, ⟨542222220, 542222220⟩, ⟨480000000, 480000000⟩, ⟨488888888, 488888888⟩⟩⟩,
  ⟨⟨![4166, 4936, 9148, 10550], 8⟩, ⟨⟨570000000, 570000000⟩, ⟨546666666, 542222220⟩, ⟨480000000, 480000000⟩, ⟨488888888, 488888890⟩⟩⟩,
  ⟨⟨![2872, 6096, 6272, 6360], 6⟩, ⟨⟨530000000, 530000000⟩, ⟨546666668, 546666668⟩, ⟨480000000, 480000000⟩, ⟨486666666, 486666672⟩⟩⟩,
  ⟨⟨![3178, 5855, 6105, 6462], 6⟩, ⟨⟨560000000, 560000000⟩, ⟨546666668, 546666668⟩, ⟨480000000, 480000000⟩, ⟨486666666, 484817464⟩⟩⟩]

theorem compactSamplesD4Chunk015_component0_pos : compactSamplesD4Chunk015.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk015_component0_neg : compactSamplesD4Chunk015.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk015_component0 : compactSamplesD4Chunk015.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk015_component0_pos compactSamplesD4Chunk015_component0_neg

theorem compactSamplesD4Chunk015_component1_pos : compactSamplesD4Chunk015.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk015_component1_neg : compactSamplesD4Chunk015.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk015_component1 : compactSamplesD4Chunk015.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk015_component1_pos compactSamplesD4Chunk015_component1_neg

theorem compactSamplesD4Chunk015_component2_pos : compactSamplesD4Chunk015.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk015_component2_neg : compactSamplesD4Chunk015.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk015_component2 : compactSamplesD4Chunk015.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk015_component2_pos compactSamplesD4Chunk015_component2_neg

theorem compactSamplesD4Chunk015_component3_pos : compactSamplesD4Chunk015.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk015_component3_neg : compactSamplesD4Chunk015.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk015_component3 : compactSamplesD4Chunk015.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk015_component3_pos compactSamplesD4Chunk015_component3_neg

theorem compactSamplesD4Chunk015_checked : compactSamplesD4Chunk015.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk015_component0 compactSamplesD4Chunk015_component1 compactSamplesD4Chunk015_component2 compactSamplesD4Chunk015_component3

def compactSamplesD4Chunk016 : List (CompactSampleData 4) := [
  ⟨⟨![3280, 5804, 6193, 6323], 6⟩, ⟨⟨590000000, 590000000⟩, ⟨546666668, 546666668⟩, ⟨480000000, 480000000⟩, ⟨486666666, 482968256⟩⟩⟩,
  ⟨⟨![3382, 6054, 6068, 6096], 6⟩, ⟨⟨620000000, 620000000⟩, ⟨546666668, 546666668⟩, ⟨480000000, 480000000⟩, ⟨486666666, 481119048⟩⟩⟩,
  ⟨⟨![3090, 5693, 5943, 6874], 6⟩, ⟨⟨550000000, 550000000⟩, ⟨542222222, 542222222⟩, ⟨480000000, 480000000⟩, ⟨488888888, 487039686⟩⟩⟩,
  ⟨⟨![3460, 3600, 3656, 3684], 4⟩, ⟨⟨140000000, 140000000⟩, ⟨66666662, 62222224⟩, ⟨0, 0⟩, ⟨26666664, 0⟩⟩⟩]

theorem compactSamplesD4Chunk016_component0_pos : compactSamplesD4Chunk016.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk016_component0_neg : compactSamplesD4Chunk016.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk016_component0 : compactSamplesD4Chunk016.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk016_component0_pos compactSamplesD4Chunk016_component0_neg

theorem compactSamplesD4Chunk016_component1_pos : compactSamplesD4Chunk016.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk016_component1_neg : compactSamplesD4Chunk016.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk016_component1 : compactSamplesD4Chunk016.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk016_component1_pos compactSamplesD4Chunk016_component1_neg

theorem compactSamplesD4Chunk016_component2_pos : compactSamplesD4Chunk016.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk016_component2_neg : compactSamplesD4Chunk016.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk016_component2 : compactSamplesD4Chunk016.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk016_component2_pos compactSamplesD4Chunk016_component2_neg

theorem compactSamplesD4Chunk016_component3_pos : compactSamplesD4Chunk016.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk016_component3_neg : compactSamplesD4Chunk016.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk016_component3 : compactSamplesD4Chunk016.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk016_component3_pos compactSamplesD4Chunk016_component3_neg

theorem compactSamplesD4Chunk016_checked : compactSamplesD4Chunk016.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk016_component0 compactSamplesD4Chunk016_component1 compactSamplesD4Chunk016_component2 compactSamplesD4Chunk016_component3

end Goldbach.DS6.Finite
