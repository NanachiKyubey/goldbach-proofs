import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w21_exact : w21 = wideHalf 8 (53/50) := by
  decide +kernel
#print axioms w21_exact
end GBLinnikShortQ0Input
