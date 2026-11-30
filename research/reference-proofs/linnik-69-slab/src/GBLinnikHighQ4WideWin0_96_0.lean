import GBLinnikHighQ4WideS0_96
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_96_0caps : List Nat := [1346658683612472022,2072116288003181959,3188384695159657040,4905997351392580062]
theorem Win0_96_0 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_96 0) Win0_96_0caps = true := by decide +kernel
end GBLinnikHighQ4
