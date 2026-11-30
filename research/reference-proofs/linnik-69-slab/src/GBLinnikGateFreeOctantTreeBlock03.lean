import GBLinnikGateFreeOctantTree4096
namespace GBLinnikGateFree.Octant
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem treeBlock03 : treeBlock4096 3 = true := by decide +kernel
end GBLinnikGateFree.Octant
