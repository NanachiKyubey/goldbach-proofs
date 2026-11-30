import GBLinnikHighQ4WideS0_112
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_112_8caps : List Nat := [41784588422092483138699,64294340948834202518115,98930309928528317731760,152225002833986747920584]
theorem Win0_112_8 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_112 8) Win0_112_8caps = true := by decide +kernel
end GBLinnikHighQ4
