import GBLinnikHighQ4WideS0_128
namespace GBLinnikHighQ4
open GBLinnikDir6
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def Win0_128_0caps : List Nat := [1313013244353273585917911,2020345898248628873330135,3108725345159683694298535,4783425098654977951303392]
theorem Win0_128_0 : pairedCheck 11 W0 (w2 W0) (w3 W0)
    (pairedBody (w3 W0) wide0_128 0) Win0_128_0caps = true := by decide +kernel
end GBLinnikHighQ4
