import GBLinnikGateFreeOctantTree4096
namespace GBLinnikGateFree.Octant
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem treeBlock10 : treeBlock4096 10 = true := by decide +kernel
end GBLinnikGateFree.Octant
