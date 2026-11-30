import GBLinnikGateFreeOctantCache4096
namespace GBLinnikGateFree.Octant
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cacheBlock01 : cacheBlock4096 1 = true := by decide +kernel
end GBLinnikGateFree.Octant
