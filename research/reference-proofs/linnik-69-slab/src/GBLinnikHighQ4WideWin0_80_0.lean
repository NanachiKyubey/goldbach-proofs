import GBLinnikHighQ4WideS0_80
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_80_0caps : List Nat := [3228982503119693,3228982503119693,3228982503119693,4968464805274113]
theorem Win0_80_0 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_80 0) Win0_80_0caps = true := by decide +kernel
end GBLinnikHighQ4
