import GBLinnikHighQ4WideS1_80
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_80_12caps : List Nat := [206248527673149660200914814510,426314415624126113538875552462,881189432772047763992379013441,1821413874802811942326827198569]
theorem Win1_80_12 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_80 12) Win1_80_12caps = true := by decide +kernel
end GBLinnikHighQ4
