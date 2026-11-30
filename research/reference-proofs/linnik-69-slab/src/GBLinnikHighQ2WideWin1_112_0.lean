import GBLinnikHighQ2WideS1_112
namespace GBLinnikHighQ2
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_112_0caps : List Nat := [365226994540406489841439705190913034]
theorem Win1_112_0 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_112 0) Win1_112_0caps = true := by decide +kernel
end GBLinnikHighQ2
