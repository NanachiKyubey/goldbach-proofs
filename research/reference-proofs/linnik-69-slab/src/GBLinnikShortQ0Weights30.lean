import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w30_exact : w30 = wideHalf 8 (18/25) := by
  decide +kernel
#print axioms w30_exact
end GBLinnikShortQ0Input
