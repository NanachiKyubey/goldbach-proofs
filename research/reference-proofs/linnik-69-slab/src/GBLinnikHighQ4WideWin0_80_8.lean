import GBLinnikHighQ4WideS0_80
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_80_8caps : List Nat := [42855339538337591,65941906700705777,101465421829901908,156125784661934992]
theorem Win0_80_8 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_80 8) Win0_80_8caps = true := by decide +kernel
end GBLinnikHighQ4
