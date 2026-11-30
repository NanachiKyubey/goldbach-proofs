import GBLinnikHighQ4WideS0_80
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_80_12caps : List Nat := [240232193537882274,369647508382002196,568780060273138952,875187176941085214]
theorem Win0_80_12 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_80 12) Win0_80_12caps = true := by decide +kernel
end GBLinnikHighQ4
