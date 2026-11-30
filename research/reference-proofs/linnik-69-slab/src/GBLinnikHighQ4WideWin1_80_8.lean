import GBLinnikHighQ4WideS1_80
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win1_80_8caps : List Nat := [11298876849241614813835864473,23354684522670187176619066959,48273951246488458513016846417,99781906836279554605426406030]
theorem Win1_80_8 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    (pairedBody (w3 W1) wide1_80 8) Win1_80_8caps = true := by decide +kernel
end GBLinnikHighQ4
