import GBLinnikHighQ2WideS1_104
namespace GBLinnikHighQ2
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_104_0caps : List Nat := [1101100569056708097757178995454103,2274672245034443764585619439684437,4699056995769803829289050828870821,9707393594574087190479349169608700]
theorem Win1_104_0 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_104 0) Win1_104_0caps = true := by decide +kernel
end GBLinnikHighQ2
