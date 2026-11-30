import GBLinnikHighQ1PilotS96
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def win0_96_8caps : List Nat := [356576943843501625006,560163429828241613661,879986982805877165292,1382412793532774171847,2171697051945721563578,3411620695533807359485,5359474879332129339465,8419450344805342709665]
theorem win0_96_8 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) u96 8) win0_96_8caps=true := by decide +kernel

end GBLinnikHighQ1
