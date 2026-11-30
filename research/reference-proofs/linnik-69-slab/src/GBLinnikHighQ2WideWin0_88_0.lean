import GBLinnikHighQ2WideS0_88
namespace GBLinnikHighQ2
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_88_0caps : List Nat := [184750551672590226,289102836128449546,452396217156088636,707922281146554334,1107776638356973299,1733479964706062232,2712598107081207337,4244749692290046632]
theorem Win0_88_0 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_88 0) Win0_88_0caps = true := by decide +kernel
end GBLinnikHighQ2
