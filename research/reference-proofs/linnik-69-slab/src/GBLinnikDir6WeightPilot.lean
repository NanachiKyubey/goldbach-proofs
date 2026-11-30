import GBLinnikDir6SharedBaseData
import GBLinnikGateFreeWeightLinkGeneral

namespace GBLinnikDir6
open GBLinnikPureDir7
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def firstIndices : List ℕ := [0,1,2,13,420,421,422,423,1023,1024,2047,2048,3071,3072,4094,4095]

theorem base_sample :
    (firstIndices.all (fun j => decide (FP.fixedGridTransferWeight (4/5) (3/5) (1/60) 4096 j
      ≤ sharedBase.getD j 0)))=true := by decide +kernel

end GBLinnikDir6
#print axioms GBLinnikDir6.base_sample
