import GBLinnikGateFreePrefixJoin
import GBLinnikPureDir11OctCheckpointProof
import GBLinnikPureDir7WideChecks
import GBLinnikPureDir11OctData
import GBLinnikGateFreeRoundedPrefix

namespace GBLinnikPureDir7.Wide11Oct
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open GBLinnikGateFree

def prefixRows : List (List ℕ) := List.replicate (n0-checkpointDepth) W3 ++ checkpointRows
theorem shapePrefix : prefixRows = List.replicate n0 W3 ++ [W2,W1] := by
  unfold prefixRows checkpointRows
  have h : checkpointDepth≤n0 := by decide +kernel
  rw [←List.append_assoc,←List.replicate_add,Nat.sub_add_cancel h]

theorem lenW1 : W1.length = 4096 := by decide +kernel
theorem lenW2 : W2.length = 4096 := by simp only [W2,List.length_map,lenW1]
theorem lenW3 : W3.length = 4096 := by simp only [W3,List.length_map,lenW1]
theorem lenV : V.length = 4096 := by decide +kernel

theorem hPrefix : GBLinnikPureDir7.Wide.natCmp muDen (muNum*d) (GBLinnikGateFree.roundSchedule 11 d prefixRows) V = true :=
  GBLinnikGateFree.checked_prefix_join (B:=11) (d:=d)
    (a:=List.replicate (n0-checkpointDepth) W3) (z:=checkpointRows)
    (rows:=prefixRows) (u:=checkpoint) (v:=V) (l:=muDen) (m:=muNum*d)
    rfl checkpoint_ok checkpoint_done
#print axioms hPrefix

theorem hEig : GBLinnikPureDir7.Wide.natCmp lambdaDen (lambdaNum*d) (GBLinnikGateFree.listStep W3 V) V = true := by
  decide +kernel

theorem hOuter :
    (GBLinnikGateFree.listStep W1 (GBLinnikGateFree.listStep W2 V)).sum ≤ Qv * d^2 * 4096 := by
  decide +kernel

theorem hCoeff : muNum*Qv ≤ muDen*beta := by decide +kernel

theorem hMAll : ((List.range 54).zipWith (fun k m =>
    decide (beta * lambdaNum^(58+k) ≤ m * lambdaDen^(58+k))) M).all id = true := by
  decide +kernel

end GBLinnikPureDir7.Wide11Oct
#print axioms GBLinnikPureDir7.Wide11Oct.hPrefix
#print axioms GBLinnikPureDir7.Wide11Oct.hEig
#print axioms GBLinnikPureDir7.Wide11Oct.hOuter
#print axioms GBLinnikPureDir7.Wide11Oct.hMAll
