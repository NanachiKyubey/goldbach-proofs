import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w10_exact : w10 = wideHalf 8 (12/25) := by
  decide +kernel
#print axioms w10_exact
end GBLinnikShortQ0Input
