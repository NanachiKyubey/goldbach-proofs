import GBLinnikHighQ4WideS1_80
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_80_4caps : List Nat := [618987018301869452550000131,1279439604581265719246302491,2644588860807677134411344836,5466340247240460330037703101]
theorem Win1_80_4 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_80 4) Win1_80_4caps = true := by decide +kernel
end GBLinnikHighQ4
