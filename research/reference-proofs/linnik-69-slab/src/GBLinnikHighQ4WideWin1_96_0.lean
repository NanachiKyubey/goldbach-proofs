import GBLinnikHighQ4WideS1_96
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_96_0caps : List Nat := [3764853666025634460701880158757,7781935892838307823359348910714,16085230451510742972404544146855,33248113914823622010253945622322]
theorem Win1_96_0 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_96 0) Win1_96_0caps = true := by decide +kernel
end GBLinnikHighQ4
