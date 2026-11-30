import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w22_exact : w22 = wideHalf 8 (159/100) := by
  decide +kernel
#print axioms w22_exact
end GBLinnikShortQ0Input
