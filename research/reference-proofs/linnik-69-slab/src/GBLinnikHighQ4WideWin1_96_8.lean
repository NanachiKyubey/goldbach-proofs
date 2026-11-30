import GBLinnikHighQ4WideS1_96
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_96_8caps : List Nat := [1254489077472503331699466055248784,2593027310266424733623674478630930,5359785013226253823183437530621144,11078672388616027608067287136371670]
theorem Win1_96_8 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_96 8) Win1_96_8caps = true := by decide +kernel
end GBLinnikHighQ4
