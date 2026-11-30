import GBLinnikHighQ2Octant
import GBLinnikHighQ2W0Data
namespace GBLinnikHighQ2
open GBLinnikHighQ2Actual GBLinnikGateFree.Octant GBLinnikGateFree

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem octW0_2 : octCheck (11/30) W0 2=true := by decide +kernel
end GBLinnikHighQ2
