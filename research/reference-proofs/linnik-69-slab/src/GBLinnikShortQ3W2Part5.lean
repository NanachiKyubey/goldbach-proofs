import GBLinnikShortQ3WeightsCommon
import GBLinnikShortQ3W2Data
namespace GBLinnikShortQ3Weights
open GBLinnikShortQ3Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem w2p5_checked : (List.range' 1280 256).map (octantWeightUsing a b (tiltOf (2:Fin 3)/3) 256 T) = w2p5 := by decide +kernel
end GBLinnikShortQ3Weights
