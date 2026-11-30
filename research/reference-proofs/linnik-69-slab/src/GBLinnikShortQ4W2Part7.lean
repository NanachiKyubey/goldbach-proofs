import GBLinnikShortQ4WeightsCommon
import GBLinnikShortQ4W2Data
namespace GBLinnikShortQ4Weights
open GBLinnikShortQ4Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem w2p7_checked : (List.range' 1792 256).map (octantWeightUsing a b (tiltOf (2:Fin 3)/3) 256 T) = w2p7 := by decide +kernel
end GBLinnikShortQ4Weights
