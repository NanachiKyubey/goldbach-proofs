import GBLinnikHighQ3S0_80
import GBLinnikHighQ3W0Data
import GBLinnikPairKernel
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win0_80_8Caps : List Nat := [94732380955826969,147103100315629091,228425826215648112,354706043421286443,550797520136866078,855293888948903735,1328124431972059065,2062349030772913612]
theorem win0_80_8 :
    check 11 W0 (w2 W0) (w3 W0) (body (w3 W0) v0_80 8) win0_80_8Caps=true := by decide +kernel

end GBLinnikHighQ3
