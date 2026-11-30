import GBLinnikHighQ4WideS1_80
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_80_0caps : List Nat := [144878997446600297042201504,144878997446600297042201504,144878997446600297042201504,299463171946446156762025377]
theorem Win1_80_0 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_80 0) Win1_80_0caps = true := by decide +kernel
end GBLinnikHighQ4
