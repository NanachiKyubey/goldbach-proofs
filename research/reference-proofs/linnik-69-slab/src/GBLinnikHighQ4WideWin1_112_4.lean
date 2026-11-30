import GBLinnikHighQ4WideS1_112
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_112_4caps : List Nat := [7630513382645483090404688195700349373,15772288736648250618247254950549415483,32601361080879080379520376679879837165,67387104492138919889389110589241349768]
theorem Win1_112_4 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_112 4) Win1_112_4caps = true := by decide +kernel
end GBLinnikHighQ4
