import GBLinnikGateFreeOctantTree4096
namespace GBLinnikGateFree.Octant
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem treeBlock04 : treeBlock4096 4 = true := by decide +kernel
end GBLinnikGateFree.Octant
