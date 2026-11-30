import GBLinnikPureDir7WideChecks
import GBLinnikPureDir12WideData
import GBLinnikGateFreeRawGeneral

namespace GBLinnikPureDir7.Wide12
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open GBLinnikGateFree

def d : ℕ := 2^60
def prefixRows : List (List ℕ) := List.replicate n0 W3 ++ [W2,W1]

theorem lenW1 : W1.length = 1024 := by decide +kernel
theorem lenW2 : W2.length = 1024 := by decide +kernel
theorem lenW3 : W3.length = 1024 := by decide +kernel
theorem lenV : V.length = 1024 := by decide +kernel

theorem hPrefix : GBLinnikPureDir7.Wide.natCmp muDen (muNum*d^(n0+2)) (GBLinnikGateFree.listSchedule 9 prefixRows) V = true := by
  decide +kernel

theorem hEig : GBLinnikPureDir7.Wide.natCmp lambdaDen (lambdaNum*d) (GBLinnikGateFree.listStep W3 V) V = true := by
  decide +kernel

theorem hOuter :
    (GBLinnikGateFree.listStep W1 (GBLinnikGateFree.listStep W2 V)).sum ≤ Qv * d^2 * 1024 := by
  decide +kernel

theorem hCoeff : muNum*Qv ≤ muDen*beta := by decide +kernel

theorem hMAll : ((List.range 54).zipWith (fun k m =>
    decide (beta * lambdaNum^(42+k) ≤ m * lambdaDen^(42+k))) M).all id = true := by
  decide +kernel

end GBLinnikPureDir7.Wide12
#print axioms GBLinnikPureDir7.Wide12.hPrefix
#print axioms GBLinnikPureDir7.Wide12.hEig
#print axioms GBLinnikPureDir7.Wide12.hOuter
#print axioms GBLinnikPureDir7.Wide12.hMAll
