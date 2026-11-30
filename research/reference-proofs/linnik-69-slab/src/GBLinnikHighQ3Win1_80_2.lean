import GBLinnikHighQ3S1_80
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_80_2Caps : List Nat := [593335999273299231842373331,1247971765543707817934053946,2624876891623581423466753959,5520942644276182995690929028,11612283896078378629902884959,24424302241783863405109113269]
theorem win1_80_2 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_80 2) win1_80_2Caps=true := by decide +kernel

end GBLinnikHighQ3
