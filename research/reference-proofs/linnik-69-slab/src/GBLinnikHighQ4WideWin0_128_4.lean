import GBLinnikHighQ4WideS0_128
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_128_4caps : List Nat := [7360301457132723780679272,11325365496937452988234495,17426447062233544698105872,26814239014185701975527127]
theorem Win0_128_4 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_128 4) Win0_128_4caps = true := by decide +kernel
end GBLinnikHighQ4
