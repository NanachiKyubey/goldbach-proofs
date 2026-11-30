import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w11_exact : w11 = wideHalf 8 (24/25) := by
  decide +kernel
#print axioms w11_exact
end GBLinnikShortQ0Input
