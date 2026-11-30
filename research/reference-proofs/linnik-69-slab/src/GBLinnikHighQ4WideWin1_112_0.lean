import GBLinnikHighQ4WideS1_112
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_112_0caps : List Nat := [418013655989257707527217506105771088,864034743004196622237777886601916004,1785961120806296618902510541993420683,3691584821764278562691380006818823808]
theorem Win1_112_0 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_112 0) Win1_112_0caps = true := by decide +kernel
end GBLinnikHighQ4
