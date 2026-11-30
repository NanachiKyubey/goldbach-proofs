import GBLinnikShortQ4WeightsCommon
import GBLinnikShortQ4W0Data
namespace GBLinnikShortQ4Weights
open GBLinnikShortQ4Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem w0p6_checked : (List.range' 1536 256).map (octantWeightUsing a b (tiltOf (0:Fin 3)/3) 256 T) = w0p6 := by decide +kernel
end GBLinnikShortQ4Weights
