import GBLinnikHighQ3S1_112
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_112_12Caps : List Nat := [21644583877554229215883281669947854914166,45525696035099977985341286292981443851516]
theorem win1_112_12 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_112 12) win1_112_12Caps=true := by decide +kernel

end GBLinnikHighQ3
