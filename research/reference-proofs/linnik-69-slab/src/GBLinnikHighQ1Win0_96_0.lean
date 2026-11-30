import GBLinnikHighQ1PilotS96
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def win0_96_0caps : List Nat := [9613053387645670846,15101595622131802920,23723803663343817365,37268834130222935643,58547356996937629785,91974785449005368151,144487499006944391196,226982181388394474152]
theorem win0_96_0 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) u96 0) win0_96_0caps=true := by decide +kernel

end GBLinnikHighQ1
