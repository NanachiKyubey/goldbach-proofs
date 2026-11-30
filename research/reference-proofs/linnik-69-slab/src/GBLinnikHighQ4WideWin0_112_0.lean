import GBLinnikHighQ4WideS0_112
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_112_0caps : List Nat := [1329729152116397019169,2046066782350159718897,3148302253584880877590,4844322376937474811848]
theorem Win0_112_0 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_112 0) Win0_112_0caps = true := by decide +kernel
end GBLinnikHighQ4
