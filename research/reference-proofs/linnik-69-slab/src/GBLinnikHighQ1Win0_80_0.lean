import GBLinnikHighQ1PilotS80
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def win0_80_0caps : List Nat := [17242521519889901,17242521519889901,17242521519889901,27087082018444941,42552362045593613,66847493151498618,105013850201695539,164971164833759897]
theorem win0_80_0 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) u80 0) win0_80_0caps=true := by decide +kernel

end GBLinnikHighQ1
