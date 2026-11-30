import GBLinnikHighQ3S0_96
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_96_8Caps : List Nat := [108261220700321052371,168111084373283778511,261047646049910785689,405362169095337519228,629457845364814322618,977439955815893060932,1517796430372182777605,2356877267374921784457]
theorem win0_96_8 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_96 8) win0_96_8Caps=true := by decide +kernel

end GBLinnikHighQ3
