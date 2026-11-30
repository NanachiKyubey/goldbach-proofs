import GBLinnikHighQ4WideS0_112
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_112_4caps : List Nat := [7454004553050640446702,11469547161411496299140,17648300500986266079876,27155606636644268524428]
theorem Win0_112_4 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_112 4) Win0_112_4caps = true := by decide +kernel
end GBLinnikHighQ4
