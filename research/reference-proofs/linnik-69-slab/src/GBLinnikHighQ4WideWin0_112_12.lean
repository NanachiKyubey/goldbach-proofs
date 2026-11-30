import GBLinnikHighQ4WideS0_112
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_112_12caps : List Nat := [234230050709145196658154,360411993336247955837356,554569341815495158724705,853321090367098875575654]
theorem Win0_112_12 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_112 12) Win0_112_12caps = true := by decide +kernel
end GBLinnikHighQ4
