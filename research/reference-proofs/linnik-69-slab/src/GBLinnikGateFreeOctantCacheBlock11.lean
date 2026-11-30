import GBLinnikGateFreeOctantCache4096
namespace GBLinnikGateFree.Octant
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cacheBlock11 : cacheBlock4096 11 = true := by decide +kernel
end GBLinnikGateFree.Octant
