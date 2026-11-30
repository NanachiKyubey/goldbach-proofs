import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w12_exact : w12 = wideHalf 8 (36/25) := by
  decide +kernel
#print axioms w12_exact
end GBLinnikShortQ0Input
