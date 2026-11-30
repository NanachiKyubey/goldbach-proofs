import GBLinnikHighQ3S1_80
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_80_8Caps : List Nat := [51372037984360505816990160525,108051681767566691276845029289,227266995608048025279422590067,478014766245992499173630589152]
theorem win1_80_8 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_80 8) win1_80_8Caps=true := by decide +kernel

end GBLinnikHighQ3
