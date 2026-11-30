import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w00_exact : w00 = wideHalf 8 (133/300) := by
  decide +kernel
#print axioms w00_exact
end GBLinnikShortQ0Input
