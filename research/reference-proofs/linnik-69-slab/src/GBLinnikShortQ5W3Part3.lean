import GBLinnikShortQ5WeightsCommon
import GBLinnikShortQ5W3Data
namespace GBLinnikShortQ5Weights
open GBLinnikShortQ5Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem w3p3_checked : (List.range' 768 256).map (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 256 T) = w3p3 := by decide +kernel
end GBLinnikShortQ5Weights
