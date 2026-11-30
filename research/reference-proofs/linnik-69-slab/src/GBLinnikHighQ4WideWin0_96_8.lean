import GBLinnikHighQ4WideS0_96
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_96_8caps : List Nat := [42316555400724276737,65112881302593303115,100189802454166770023,154162991213316664500]
theorem Win0_96_8 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_96 8) Win0_96_8caps = true := by decide +kernel
end GBLinnikHighQ4
