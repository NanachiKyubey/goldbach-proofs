import GBLinnikHighQ1S1_104
namespace GBLinnikHighQ1
open GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def win1_96_8caps : List Nat := [27740327557005470034841922020790,55341456965134410669096264830815,110405220892349101792523604984767]
theorem win1_96_8 : pairedCheck 11 W1 (w2 W1) (w3 W1)
    v1_104 win1_96_8caps=true := by decide +kernel

end GBLinnikHighQ1
