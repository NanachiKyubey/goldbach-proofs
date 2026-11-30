import GBLinnikShortQ5WeightsCommon
import GBLinnikShortQ5W2Data
namespace GBLinnikShortQ5Weights
open GBLinnikShortQ5Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem w2p4_checked : (List.range' 1024 256).map (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 256 T) = w2p4 := by decide +kernel
end GBLinnikShortQ5Weights
