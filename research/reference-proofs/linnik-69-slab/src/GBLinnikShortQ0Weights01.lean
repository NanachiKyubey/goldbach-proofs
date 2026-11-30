import GBLinnikShortQ0Input
import GBLinnikGatedAxisWideHalf
namespace GBLinnikShortQ0Input
open GBLinnikGatedAxisWide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem w01_exact : w01 = wideHalf 8 (133/150) := by
  decide +kernel
#print axioms w01_exact
end GBLinnikShortQ0Input
