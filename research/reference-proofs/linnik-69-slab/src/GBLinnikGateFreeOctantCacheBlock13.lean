import GBLinnikGateFreeOctantCache4096
namespace GBLinnikGateFree.Octant
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cacheBlock13 : cacheBlock4096 13 = true := by decide +kernel
end GBLinnikGateFree.Octant
