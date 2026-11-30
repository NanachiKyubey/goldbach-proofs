import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w32_exact : w32 = wideHalf 8 (54/25) := by
  decide +kernel
#print axioms w32_exact
end GBLinnikShortQ0Input
