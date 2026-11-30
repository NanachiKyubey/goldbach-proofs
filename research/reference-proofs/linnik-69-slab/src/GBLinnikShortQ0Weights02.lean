import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w02_exact : w02 = wideHalf 8 (133/100) := by
  decide +kernel
#print axioms w02_exact
end GBLinnikShortQ0Input
