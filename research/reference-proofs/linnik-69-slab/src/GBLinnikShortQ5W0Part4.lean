import GBLinnikShortQ5WeightsCommon
import GBLinnikShortQ5W0Data
namespace GBLinnikShortQ5Weights
open GBLinnikShortQ5Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem w0p4_checked : (List.range' 1024 256).map (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 256 T) = w0p4 := by decide +kernel
end GBLinnikShortQ5Weights
