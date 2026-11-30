import GBLinnikHighQ3S1_96
import GBLinnikHighQ3W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_96_8Caps : List Nat := [7537266600661327913793322554442262,15853312934158081130019655534981056,33344657510771957964324279420687891,70134638263445286996231247295565775]
theorem win1_96_8 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_96 8) win1_96_8Caps=true := by decide +kernel

end GBLinnikHighQ3
