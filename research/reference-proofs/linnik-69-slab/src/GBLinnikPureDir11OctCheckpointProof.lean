import GBLinnikPureDir11OctCheckpoint
import GBLinnikGateFreeRoundedPrefix
import GBLinnikPureDir7WideChecks

namespace GBLinnikPureDir7.Wide11Oct
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def d : ℕ := 2^60

def checkpointRows : List (List ℕ) := List.replicate checkpointDepth W3 ++ [W2,W1]
theorem checkpoint_ok : GBLinnikGateFree.roundSchedule 11 d checkpointRows = checkpoint := by
  decide +kernel
#print axioms checkpoint_ok

theorem checkpoint_done :
    GBLinnikPureDir7.Wide.natCmp muDen (muNum*d)
      ((List.replicate (n0-checkpointDepth) W3).foldr (GBLinnikGateFree.roundList d) checkpoint) V = true := by
  decide +kernel
#print axioms checkpoint_done
end GBLinnikPureDir7.Wide11Oct
