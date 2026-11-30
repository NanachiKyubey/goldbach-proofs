import GBLinnikHighQ3S1_112
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_112_8Caps : List Nat := [1105911361212967821631259753618585405516,2326095139389439152264316294809178888144]
theorem win1_112_8 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_112 8) win1_112_8Caps=true := by decide +kernel

end GBLinnikHighQ3
