import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w20_exact : w20 = wideHalf 8 (53/100) := by
  decide +kernel
#print axioms w20_exact
end GBLinnikShortQ0Input
